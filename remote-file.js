'use strict'
// Classic, single-use worker. Its only input is the URL already normalized
// and confirmed in the page. No document, report or account data is sent in.
const fileLimit=25*1024*1024
class ImportFailure extends Error {}

async function read(url,limit){
 if(url.origin===self.location.origin)throw Error()
 const options={method:'GET',mode:'cors',credentials:'omit',redirect:'error',referrerPolicy:'no-referrer',cache:'no-store'}
 if(typeof AbortSignal!=='undefined'&&AbortSignal.timeout)options.signal=AbortSignal.timeout(14500)
 const res=await fetch(url.href,options)
 const mime=res.headers.get('content-type')||''
 if(!res.ok||res.redirected||!res.body||/html/i.test(mime)||Number(res.headers.get('content-length'))>limit){
  await res.body?.cancel().catch(()=>{})
  if(res.status===403||res.status===429)throw new ImportFailure('rate')
  if(!res.ok||res.redirected||!res.body)throw Error()
  throw new ImportFailure(/html/i.test(mime)?'html':'limit')
 }
 // Count actual bytes, even with compression, chunked bodies or a false size.
 const reader=res.body.getReader()
 const chunks=[]
 let total=0
 try{
  while(true){
   const {value,done}=await reader.read()
   if(done)break
   total+=value.byteLength
   if(total>limit){await reader.cancel().catch(()=>{});throw new ImportFailure('limit')}
   if(value.byteLength)chunks.push(value)
  }
 }finally{reader.releaseLock()}
 if(!total)throw Error()
 const result=new Uint8Array(total)
 let offset=0
 for(const chunk of chunks){result.set(chunk,offset);offset+=chunk.byteLength}
 return {result,mime}
}

async function file(url){
 const {result,mime}=await read(url,fileLimit)
 const pdf=String.fromCharCode(...result.subarray(0,5))==='%PDF-'
 if(!pdf&&(url.hostname==='arxiv.org'||url.hostname==='openreview.net'||/\.pdf$/i.test(url.pathname)||/application\/pdf/i.test(mime)))throw new ImportFailure('pdf')
 return {bytes:result.buffer,pdf}
}

function weight(path){
 const parts=path.split('/'),name=parts.pop()
 const priority=/^readme(\.|$)/i.test(name)?0:
  /^(?:requirements|environment|pyproject|package|reproduce|install)\./i.test(name)?1:
  /^(?:train|main|analysis|eval|run|test|model|paper|results|data|manuscript)[._-]/i.test(name)?2:
  /\.(?:csv|tsv)$/i.test(name)?3:4
 return priority+parts.length*.35
}
function eligible(item,dir){
 if(item?.type!=='blob'||!['100644','100755'].includes(item.mode)||
    !Number.isSafeInteger(item.size)||item.size<=0||item.size>=350000)return false
 const p=item.path
 // No hidden paths, traversal, URL syntax, symlinks, dependencies or binaries.
 return typeof p==='string'&&p.length<300&&p.startsWith(dir)&&
  !/[\p{C}\\?#@%]|(?:^|\/)(?:\.|\/|vendor\/|venv\/|node_modules\/|dist\/|build\/)|(?:\.min\.js|lock\.json)$/iu.test(p)&&
  /\.(?:md|rst|txt|py|ipynb|jl|r|rmd|m|sh|js|ts|json|yaml|yml|toml|cpp|lean|tsv|csv|tex)$/i.test(p)
}
const decode=bytes=>new TextDecoder('utf-8',{fatal:true}).decode(bytes)
async function repository(root,ref,dir){
 const api=new URL('https://api.github.com/repos/'+root+'/git/trees/'+ref+'?recursive=1')
 let tree
 try{tree=JSON.parse(decode((await read(api,7_000_000)).result))}
 catch(error){if(error instanceof ImportFailure&&error.message==='limit')throw new ImportFailure('repo');throw error}
 if(!Array.isArray(tree?.tree)||typeof tree.sha!=='string'||!/^[a-f0-9]{40,64}$/i.test(tree.sha))throw new ImportFailure('repo')
 const candidates=tree.tree.filter(item=>eligible(item,dir)).sort((a,b)=>weight(a.path)-weight(b.path))
 const selected=new Map()
 let budget=1_500_000
 for(const item of candidates){
  if(selected.has(item.path)||item.size>budget)continue
  selected.set(item.path,item)
  budget-=item.size
  if(selected.size===12)break
 }
 // The API cannot choose another destination. Rebuild every URL from the
 // confirmed root/ref and individually encoded, in-scope path components.
 const files=[],chosen=[...selected.values()]
 for(let i=0;i<chosen.length;i+=6){
  const batch=await Promise.all(chosen.slice(i,i+6).map(async item=>{
   try{
    const path=item.path.split('/').map(encodeURIComponent).join('/')
    const raw=new URL('https://raw.githubusercontent.com/'+root+'/'+ref+'/'+path)
    const {result}=await read(raw,item.size)
    return {name:root+'/'+item.path,text:decode(result)}
   }catch{return null}
  }))
  files.push(...batch.filter(Boolean))
 }
 if(!files.length)throw new ImportFailure('repo')
 const note='GitHub · '+root+' @ '+ref+' · 目录树 '+tree.sha.slice(0,12)+'。在 '+candidates.length+
  ' 个符合条件的文本文件中取回 '+files.length+' 个，优先说明、依赖和分析入口。'+(tree.truncated?'目录树有截断。':'')+'未核查整个仓库。'
 return {files,note}
}
function github(url){
 const [owner,repo,kind,ref,...path]=url.pathname.slice(1).replace(/\/$/,'').split('/')
 const slug=repo?.replace(/\.git$/i,'')
 if(!/^[a-z0-9-]{1,80}$/i.test(owner)||!slug||!/^[-\w.]{1,110}$/.test(slug)||/^\.\.?$/.test(slug)||
    (kind&&(!ref||!/^[-\w.]+$/.test(ref)))||url.pathname.includes('//'))throw Error()
 const root=owner+'/'+slug
 if(!kind)return repository(root,'HEAD','')
 if(kind==='tree')return repository(root,ref,path.length?decodeURIComponent(path.join('/'))+'/':'')
 if(!['blob','raw'].includes(kind)||!path.length)throw Error()
 return file(new URL('https://raw.githubusercontent.com/'+root+'/'+ref+'/'+path.join('/')))
}

self.onmessage=async event=>{
 self.onmessage=null
 try{
  if(typeof event.data!=='string'||event.data.length>2200)throw Error()
  const url=new URL(event.data)
  const review=url.hostname==='openreview.net'&&url.pathname==='/pdf'&&/^\?id=[-\w]{1,100}$/.test(url.search)
  if(url.href!==event.data||url.protocol!=='https:'||url.username||url.password||url.port||
     url.hash||url.origin===self.location.origin||(url.search&&!review))throw Error()
  const data=await (['github.com','www.github.com'].includes(url.hostname)?github(url):file(url))
  self.postMessage(data,data.bytes?[data.bytes]:[])
 }catch(error){
  self.postMessage(error instanceof ImportFailure?{error:error.message}:null)
 }finally{self.close()}
}

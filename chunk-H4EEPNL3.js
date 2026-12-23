import{a as S}from"./chunk-O75NACTB.js";function m(t){if(!t)throw Error("Invalid finite mechanism certificate input")}function E(t){return m(t===0||t===1||t===-1),t===-1?"(-1)":""+t}function R(t,l){let n=l.witnesses;if(m(Array.isArray(n)),!n.length)return"";m(Array.isArray(t.nodes)&&Array.isArray(t.observations)&&t.observations.length<=32);let c=t.nodes,o=c.length;m(o>=2&&o<=5&&new Set(c).size===o&&t.observations.length>0&&n.length<=2);let r=c.map((e,s)=>s),b=r.flatMap(e=>r.slice(0,e).map(s=>[s,e])),w=r.map(e=>"  x"+e+" : Int").join(`
`),u=r.map(e=>"  x"+e+" : Option Int").join(`
`),y=b.map(([e,s])=>"  w"+e+"_"+s+" : Int").join(`
`),g="\u27E8"+r.map(()=>0).join(", ")+"\u27E9",f=r.map(e=>{let s=r.slice(0,e).map(p=>"m.w"+p+"_"+e+" * old.x"+p),i=s.length?"(clip ("+s.join(" + ")+"))":"0";return"u.x"+e+".getD "+i}),d=n.map(e=>{m((e.lag===1||e.lag===2)&&t.lags.includes(e.lag));let s=Array(b.length).fill(0);for(let i of e.edges){let p=b.findIndex(([a,v])=>c[a]===i.from&&c[v]===i.to);m(p>=0&&s[p]===0&&(i.weight===1||i.weight===-1)),s[p]=i.weight}return[String(e.lag),...s.map(E)].join(", ")}),h=d.map((e,s)=>"def m"+s+" : Model := \u27E8"+e+"\u27E9"),O=[],k=[];function I(e,s){let i=e.time===0?12:e.time;m(Number.isSafeInteger(i)&&i>=1&&i<=12),m(Object.keys(e.fix).length>0&&Object.keys(e.fix).length<o),m(Object.keys(e.fix).every(a=>c.includes(a)&&(e.fix[a]===-1||e.fix[a]===1)));let p=c.map(a=>Object.hasOwn(e.fix,a)?"some "+E(e.fix[a]):"none");return O.push("def "+s+" : Force := \u27E8"+p.join(", ")+"\u27E9"),a=>"(response m"+a+" "+s+" "+i+")"}function A(e,s,i){m(i.length===o);let p=0;for(let a of r){let v=Object.hasOwn(e.fix,c[a]),x=i[a];if(x===null){m(v);continue}m(!v),k.push(s+".x"+a+" = "+E(x)),p++}m(p>0)}let N=t.observations.slice(0,8);if(N.forEach((e,s)=>{let i=I(e,"obs"+s);n.forEach((p,a)=>A(e,i(a),e.values))}),n.length===2){m(d[0]!==d[1]),k.push("m0 \u2260 m1");let e=l.designs[0];if(e){let s=t.designs.find(x=>x.id===e.id);m(s&&e.predictions.length===2);let i=I(s,"probe");e.predictions.forEach((x,M)=>A(s,i(M),x));let[p,a]=e.predictions,v=r.find(x=>p[x]!==a[x]);v!==void 0&&k.push(i(0)+".x"+v+" \u2260 "+i(1)+".x"+v)}}return`import Init
namespace PaperLeanMechanism
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

-- Ordered nodes are numbered from zero. wI_J maps node I to J.
-- This certificate covers ${n.length} provided witness(es), the first ${N.length}
-- of ${t.observations.length} observations and only the listed response coordinates.
-- It makes no assertion of uniqueness, coverage or real-world validity.
structure Model where
  lag : Nat
${y}
  deriving DecidableEq

structure State where
${w}

structure Force where
${u}

def clip (x : Int) : Int := max (-1) (min 1 x)
def step (m : Model) (u : Force) (old : State) : State :=
  \u27E8${f.join(`,
   `)}\u27E9

-- Pre-intervention state zero. A forced component starts at time zero.
-- The shared positive lag makes states constant throughout each lag block.
def blocks (m : Model) (u : Force) : Nat \u2192 State
  | 0 => step m u ${g}
  | k + 1 => step m u (blocks m u k)
def response (m : Model) (u : Force) (time : Nat) :=
  blocks m u (time / m.lag)

${h.join(`
`)}
${O.join(`
`)}

theorem result :
  ${k.join(` \u2227
  `)} := by decide +kernel
#print axioms result
end PaperLeanMechanism
`}var P=JSON.stringify({schema:"paperlean/mechanism/1",nodes:["A","B","C"],lags:[1,2],observations:[{id:"s1",fix:{A:1},time:0,values:[null,1,1]}],designs:[{id:"b1",fix:{B:1},time:0},{id:"a1",fix:{A:1},time:1},{id:"a2",fix:{A:1},time:2}],holdout:[],source:{kind:"synthetic",label:"Three-node illustrative input",sha256:""},assumptions:[{id:"order",status:"assumed",evidence:"Illustrative ordering A, B, C"}]},null,2);async function _(t){let l=await S(2,t),n=JSON.parse(t);return l.proof=R(n,l),l.proofRows=l.proof?Math.min(8,n.observations.length):0,l}function j(t,l,n,c){let o=[],r=l.edges.at(-1),b=(u,y)=>o[u]?.[t.indexOf(y)]??0,w=n.time||12;for(let u=0;u<=w;u++){let y=t.map(g=>{if(Object.hasOwn(n.fix,g))return n.fix[g];let f=0;for(let d of l.edges)if(d.to===g){let h=c==="relay"&&d===r?o[u-1]?.[t.length]??0:b(u-l.lag,d.from);f+=d.weight*h*(c==="double"?2:1)}return Math.sign(f)});c==="relay"&&r&&y.push(b(u-1,r.from)),o.push(y)}return o.map(u=>u.slice(0,t.length))}async function W(t){let l=await S(2,t),n=JSON.parse(t),c=[];if(n.observations.length>1)for(let g of n.observations.slice(0,8)){let f={...n,observations:n.observations.filter(h=>h!==g),designs:[],holdout:[],source:{kind:"synthetic",label:"diagnostic subset",sha256:""}},{compatible:d}=await S(2,JSON.stringify(f));if(d<l.compatible)throw Error("Subset monotonicity violation");c.push({id:g.id,compatible:d})}let o=l.witnesses[0],r=o?.edges.at(-1),b=!!r,w=o?.lag===2&&r?{from:r.from,to:r.to}:null,u=[...n.observations,...n.designs,...n.holdout],y=0;if(o)for(let g of u){let f=j(n.nodes,o,g,"base"),d=n.observations.find(h=>h===g);if(d&&d.values.some((h,O)=>h!==null&&h!==f.at(-1)[O]))throw Error("Replay mismatch");if(b&&JSON.stringify(j(n.nodes,o,g,"double"))!==JSON.stringify(f))throw Error("Scale witness mismatch");if(w&&JSON.stringify(j(n.nodes,o,g,"relay"))!==JSON.stringify(f))throw Error("Relay witness mismatch");y+=f.length*n.nodes.length}return{omit:c,lag:l.perLag,scaled:b,relay:w,conditions:u.length,visibleSamples:y,setHash:l.setHash,claim:o?"First compatible witness only. Integer saturation makes a positive doubling of all weights invisible. A two-step edge can factor through an unmeasured one-step copy. Only reported applicable transformations were replayed. No empirical evidence added.":"Empty fitted set. No alternative constructed."}}export{P as a,_ as b,W as c};

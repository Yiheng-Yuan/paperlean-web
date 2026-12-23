import{a as q}from"./chunk-O75NACTB.js";function p(r,a){if(!r)throw Error(a)}function R(r){p(typeof r=="string"&&new TextEncoder().encode(r).length<=32768,"Expected at most 32 KiB JSON");let a=JSON.parse(r),t=[];for(let u of r.matchAll(/"(?:[^"\\]|\\.)*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|[{}]/g)){let o=u[0];if(o==="{")t.push(new Set);else if(o==="}")t.pop();else if(o.startsWith('"')){let l=u.index+o.length;for(;/\s/.test(r[l]||"");)l++;if(r[l]!==":")continue;let c=JSON.parse(o),i=t.at(-1);p(!i.has(c)&&c!=="__proto__","Duplicate or unsafe JSON key"),i.add(c)}else p(/^-?\d+$/.test(o)&&Number.isSafeInteger(Number(o)),"Only integer JSON literals are allowed")}return a}function E(r){return r===null||typeof r!="object"?JSON.stringify(r):Array.isArray(r)?"["+r.map(E).join(",")+"]":"{"+Object.keys(r).sort().map(a=>JSON.stringify(a)+":"+E(r[a])).join(",")+"}"}async function O(r){let a=await crypto.subtle.digest("SHA-256",new TextEncoder().encode(r));return Array.from(new Uint8Array(a),t=>t.toString(16).padStart(2,"0")).join("")}function I(r,a){p(r!==null&&typeof r=="object"&&!Array.isArray(r)&&Object.keys(r).sort().join(" ")===a&&a.split(" ").every(t=>Object.hasOwn(r,t)),"Expected exactly "+a)}function A(r){p(typeof r=="number"&&Number.isInteger(r)&&Math.abs(r)<=1e4,"Integer outside \xB110000")}function N(r,a,t,u=!1){let o=0,l=!1;function c(i,f,n){if(p(++o<=127&&n<=16,"Expression limit exceeded"),!f&&!Array.isArray(i)){typeof i=="string"?(p(a.has(i),"Unknown or forbidden reference"),l||=i==="out"):A(i);return}p(Array.isArray(i)&&typeof i[0]=="string","Expected expression");let d=i[0];if(f){p(i.length===3&&["and","or","le","lt","eq"].includes(d),"Invalid predicate");let g=d==="and"||d==="or";c(i[1],g,n+1),c(i[2],g,n+1)}else p(["abs","add","sub","div","min","max"].includes(d)&&i.length===(d==="abs"?2:3),"Invalid integer expression"),d==="div"&&p(typeof i[2]=="number"&&i[2]>0,"Expected positive constant divisor"),c(i[1],!1,n+1),d!=="abs"&&c(i[2],!1,n+1)}c(r,t,1),u&&p(l,"Each goal must reference out")}function H(r){let a=R(r);I(a,"program spec");let{spec:t,program:u}=a;I(t,"assume goals schema vars"),p(t.schema==="paperlean/program/1"&&Array.isArray(t.vars)&&t.vars.length>=1&&t.vars.length<=6,"Expected program/1 with 1\u20136 variables");let o=new Set,l=new Set,c=new Set(["out","constructor","prototype","__proto__"]);function i(n){p(typeof n=="string"&&/^[a-zA-Z][a-zA-Z0-9_]{0,23}$/.test(n)&&!c.has(n),"Invalid or duplicate identifier"),c.add(n)}let f=1;for(let n of t.vars)I(n,"hi id lo role"),i(n.id),A(n.lo),A(n.hi),p(n.lo<=n.hi&&(f*=n.hi-n.lo+1)<=1e6,"Invalid or excessive domain"),o.add(n.id),n.role==="input"?l.add(n.id):p(n.role==="latent","Invalid variable role");p(l.size>0,"An observed input is required"),N(u,l,!1),N(t.assume,o,!0),o.add("out"),p(Array.isArray(t.goals)&&t.goals.length>=1&&t.goals.length<=8,"Expected 1\u20138 goals");for(let n of t.goals)I(n,"assert id"),i(n.id),N(n.assert,o,!0,!0);return{spec:t,program:u,total:f}}function h(r){if(!r)throw Error("Invalid program or proof witness")}function x(r){return h(Number.isSafeInteger(r)),BigInt(r)}function S(r){return"("+r.toString()+" : Int)"}function k(r,a){if(typeof r=="number")return x(r);if(typeof r=="string")return x(a[r]);let t=k(r[1],a);if(r[0]==="abs")return t<0n?-t:t;let u=k(r[2],a);switch(r[0]){case"add":return t+u;case"sub":return t-u;case"min":return t<u?t:u;case"max":return t>u?t:u;case"div":return t/u-(t%u<0n?1n:0n);default:throw Error("Unknown expression")}}function J(r,a,t,u){let{vars:o,goals:l}=r;h(o.length>0&&l.length>0);let c=new Map(o.map((e,s)=>[e.id,s]));h(c.size===o.length&&!c.has("out"));let i=o.map((e,s)=>"x"+s),f=o.flatMap((e,s)=>e.role==="input"?[s]:[]);h(f.length);let n=i.join(" "),d=e=>"\u27E8"+f.map(s=>e[s]).join(", ")+"\u27E9",g=l.map((e,s)=>"goal"+s),w=e=>{let s=c.get(e);return h(s!==void 0),s};function _(e){if(typeof e=="string"){let b=w(e);return h(f.includes(b)),"(.ref .arg"+b+")"}if(typeof e=="number")return"(.literal "+S(x(e))+")";let s=_(e[1]);if(e[0]==="abs")return"(.magnitude "+s+")";if(e[0]==="div")return h(x(e[2])>0n),"(.quotient "+s+" "+(e[2]-1)+")";let m=_(e[2]);switch(e[0]){case"min":return"(.low "+s+" "+m+")";case"max":return"(.high "+s+" "+m+")";case"add":return"(.plus "+s+" "+m+")";case"sub":return"(.minus "+s+" "+m+")";default:throw Error("Unknown expression")}}function v(e,s){if(typeof e=="string"){if(e==="out")return h(s==="goal"),"z";let y=i[w(e)];return s==="program"?"i."+y:y}if(typeof e=="number")return S(x(e));let m=v(e[1],s);if(e[0]==="abs")return"(mag "+m+")";let b=v(e[2],s);switch(e[0]){case"add":return"("+m+" + "+b+")";case"sub":return"("+m+" - "+b+")";case"min":return"(min "+m+" "+b+")";case"max":return"(max "+m+" "+b+")";case"div":return h(x(e[2])>0n),"("+m+" / "+b+")";default:throw Error("Unknown expression")}}function $(e,s){if(e[0]==="and"||e[0]==="or")return"("+$(e[1],s)+(e[0]==="and"?" \u2227 ":" \u2228 ")+$(e[2],s)+")";h(e[0]==="lt"||e[0]==="le"||e[0]==="eq");let m=e[0]==="lt"?" < ":e[0]==="le"?" \u2264 ":" = ";return"("+v(e[1],s)+m+v(e[2],s)+")"}let M=$(r.assume,"assume"),z=_(a);function T(e){let s=o.map(({id:P})=>S(x(e[P]))),m=S(k(a,e)),b="(run "+d(s)+" source)",y=s.join(" ");return{actual:y,run:b,statement:"admissible "+y+" \u2227 "+b+" = "+m}}let L=T(t),j;if(u){let e=l.findIndex(V=>V.id===u.id);h(e>=0),u.out!==void 0&&h(x(u.out)===k(a,u.values));let{actual:s,run:m,statement:b}=T(u.values),y=b+" \u2227 \xAC "+g[e]+" "+s+" "+m,P=".2".repeat(e)+(e===l.length-1?"":".1");j=`theorem result : (${y}) \u2227 \xAC verified := by
  have bad : ${y} := by decide +kernel
  refine \u27E8bad, ?_\u27E9
  intro valid
  have allGoals := valid ${s} bad.1
  exact bad.2.2 allGoals${P}`}else j=`theorem result : verified := by
  intro ${n} h
  rw [translation]
  simp only [admissible, required, ${g.join(", ")}, program, mag, true_and, and_true, true_or, or_true] at h \u22A2
  all_goals omega`;return`import Init
namespace PaperLeanProgram
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

-- The input type and reference constructors exclude all latent variables.
structure Input where
${f.map(e=>"  "+i[e]+" : Int").join(`
`)}
inductive Name where
${f.map(e=>"  | arg"+e).join(`
`)}
def lookup (i : Input) : Name \u2192 Int
${f.map(e=>"  | .arg"+e+" => i."+i[e]).join(`
`)}

-- Every quotient has positive divisor d + 1. Int division rounds down.
inductive Term where
  | literal (n : Int)
  | ref (k : Name)
  | plus (a b : Term)
  | minus (a b : Term)
  | low (a b : Term)
  | high (a b : Term)
  | magnitude (a : Term)
  | quotient (a : Term) (d : Nat)
def run (i : Input) : Term \u2192 Int
  | .literal n => n
  | .ref k => lookup i k
  | .plus a b => run i a + run i b
  | .minus a b => run i a - run i b
  | .low a b => min (run i a) (run i b)
  | .high a b => max (run i a) (run i b)
  | .magnitude a => max (run i a) (-(run i a))
  | .quotient a d => run i a / ((d : Int) + 1)
def mag (a : Int) : Int := max a (-a)
def source : Term := ${z}
def program (i : Input) : Int := ${v(a,"program")}
theorem translation (i : Input) : run i source = program i := by rfl

-- No enumeration bounds are assumptions in this universal statement.
abbrev admissible (${n} : Int) : Prop := ${M}
${l.map((e,s)=>"abbrev "+g[s]+" ("+n+" z : Int) : Prop := "+$(e.assert,"goal")).join(`
`)}
abbrev required (${n} z : Int) : Prop :=
  ${g.map(e=>e+" "+n+" z").join(` \u2227
  `)}
def verified : Prop := \u2200 (${n} : Int), admissible ${n} \u2192 required ${n} (run ${d(i)} source)
theorem nonempty : ${L.statement} := by decide +kernel
${j}
#print axioms translation
#print axioms nonempty
#print axioms result
end PaperLeanProgram
`}function U(r,a,t,u){let o=r.vars.map(n=>n.id);function l(n){if(typeof n=="number")return"("+n+")";if(typeof n=="string")return n==="out"?"out":"v"+o.indexOf(n);let d=l(n[1]);if(n[0]==="abs")return"Math.abs("+d+")";let g=l(n[2]);if(n[0]==="min"||n[0]==="max")return"Math."+n[0]+"("+d+","+g+")";if(n[0]==="div")return"Math.floor("+d+"/"+g+")";let w={and:"&&",or:"||",le:"<=",lt:"<",eq:"===",add:"+",sub:"-"}[n[0]];return"("+d+w+g+")"}let c=r.vars.map(({lo:n,hi:d},g)=>"for(let v"+g+"="+n+";v"+g+"<="+d+";v"+g+"++){").join(`
`),i=o.map((n,d)=>JSON.stringify(n)+":v"+d).join(","),f=r.goals.map(({assert:n},d)=>" if(!("+l(n)+"))fail("+d+")").join(`
`);return`// Paper-Lean 2.1 | finite counterexample search | Node.js 22+
import {createHash} from 'node:crypto'
const policyHash='${t}',programHash='${u}'
const hash=createHash('sha256')
const goals=${JSON.stringify(r.goals.map(({id:n})=>({id:n,failed:0})))}
let total=0,eligible=0,failed=0,first=null
${c}
 total++
 if(!(${l(r.assume)}))continue
 eligible++
 const out=${l(a)}
 hash.update([${o.map((n,d)=>"v"+d).join(",")},out].join(',')+'\\n')
 let bad=false
 const fail=i=>{
  bad=true
  goals[i].failed++
  if(!first)first={id:goals[i].id,values:{${i}},out}
 }
${f}
 if(bad)failed++
${"}".repeat(o.length)}
if(!eligible)throw Error('No admissible inputs')
console.log(JSON.stringify({policyHash,programHash,summary:{total,eligible,failed,goals,first},digest:hash.digest('hex')}))
if(failed)process.exitCode=3
`}async function C(r){let{spec:a,program:t,total:u}=H(r),o=await O(E(a)),l=await O(E(t)),{summary:c,example:i}=await q(1,r);if(c.total!==u)throw Error("Domain disagreement");let f=J(a,t,i,c.first??void 0),n=U(a,t,o,l);return{policyHash:o,programHash:l,summary:c,submission:{schema:"paperlean/submission/1",policyHash:o,program:t},lean:f,search:n,verdict:c.first?"counterexample":"no_counterexample_in_box",proofTarget:c.first?"refutation":"unbounded",proofStatus:"source_only"}}export{C as a};

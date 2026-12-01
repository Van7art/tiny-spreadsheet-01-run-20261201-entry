import fs from'node:fs';
const J=c=>({e:c}),V=J('#VALUE!'),Y=J('#DIV/0!'),N=J('#NUM!'),A=J('#N/A'),C=J('#CIRC!'),E=J('#NAME?'),R=J('#REF!');
const e=v=>v&&v.e,k=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const NR=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const TN=v=>typeof v=='number'?v:v==null?0:e(v)?v:typeof v=='boolean'?v?1:0:(m=>m?m[2]?+m[1]/100:+m[1]:V)(NR.exec(v));
const TT=v=>typeof v=='string'?v:v==null?'':e(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':''+Number(v.toPrecision(15));
const TB=v=>typeof v=='boolean'?v:e(v)?v:v==null?!1:typeof v=='number'?v!=0:(u=>u=='TRUE'?!0:u=='FALSE'?!1:V)(v.toUpperCase());
const Z=v=>typeof v=='number'?0:typeof v=='string'?'':!1;
const OR=(a,b)=>{if(a==null)a=Z(b);else if(b==null)b=Z(a);const x=k(a),y=k(b);if(x!=y)return x<y?-1:1;if(x==1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0};
const EP=Date.UTC(1899,11,30)/864e5;
const TK=/\s*(?:(\d+(?:\.\d+)?)|("[^"]*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),:]))/g;
const at=s=>(s=s.replaceAll('$',''),[s.charCodeAt(0)-64,+s.slice(1)]);
function ps(s){const T=[...s.matchAll(TK)];const G=[];let i=0;
const io=v=>T[i]?.[5]==v;
const bin=(n,o)=>()=>{let a=n();while(T[i]&&o.includes(T[i][5]))a=['b',T[i++][5],a,n()];return a};
function pr(){const t=T[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1)];
if(t[3]){const p=t[3].split(':'),a=at(p[0]),b=at(p[1]||p[0]);for(let r=a[1];r<=b[1];r++)for(let c=a[0];c<=b[0];c++)G.push(r*32+c);return[p[1]?'g':'r',a[0],a[1],b[0],b[1]]}
if(t[4]){const w=t[4].toUpperCase();if(!io('('))return w=='TRUE'?['l',!0]:w=='FALSE'?['l',!1]:['e'];i++;const a=[];if(!io(')')){a.push(cmp());while(io(',')){i++;a.push(cmp())}}if(!io(')'))throw new Error(')');i++;return['f',w,a]}
const x=cmp();if(!io(')'))throw new Error(')');i++;return x}
const un=()=>io('-')||io('+')?['n',T[i++][5],un()]:pr();
const pc=()=>{let a=un();for(;io('%');i++)a=['p',a];return a};
const cmp=bin(bin(bin(bin(bin(pc,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return{ast:cmp(),refs:G}}
function fc(ids,dp){const c={};for(const s of ids){const n={},q=[s];n[s]=1;let h=!1;while(q.length&&!h){const v=q.pop();for(const w of dp[v]){if(w==s){h=!0;break}if(!n[w]){n[w]=1;q.push(w)}}}if(h)c[s]=1}return c}
function sv(x){const vl={},f=[],fs={};
for(const n of x.split('\n')){if(!n)continue;const[r,c]=n.split('\t'),y=+r.slice(1)*32+r.charCodeAt(0)-64;
if(c[0]=='='){f.push([r,y,c.slice(1)]);fs[y]=1}else vl[y]=c[0]=="'"?c.slice(1):c=='TRUE'?!0:c=='FALSE'?!1:/^-?\d+(\.\d+)?$/.test(c)?+c:c}
const ids=f.map(g=>g[1]);
const dp={},am={};for(const[r,y,s]of f){const p=ps(s);am[y]=p.ast;dp[y]=p.refs.filter(h=>fs[h])}
const cy=fc(ids,dp);for(const g in cy)vl[g]=C;
const cv=g=>vl[g]??null;
const RT=n=>n[0]=='g'||n[0]=='r'?n.slice(1):null;
const CL=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(cv(r*32+c));return o};
const W=a=>TN(ev(a));
function bo(o,a,b){if(e(a))return a;if(e(b))return b;
if(o=='&')return TT(a)+TT(b);
if('=<>'.includes(o[0])){const x=OR(a,b);return o=='='?x==0:o=='<>'?x!=0:o=='<'?x<0:o=='>'?x>0:o=='<='?x<=0:x>=0}
const x=TN(a);if(e(x))return x;const y=TN(b);if(e(y))return y;
if(o=='^'){if(x==0&&y==0)return N;if(x==0&&y<0)return Y;const p=x**y;return p!=p?N:p}
return{'+':x+y,'-':x-y,'*':x*y,'/':y==0?Y:x/y}[o]}
const lk=(v,l,t)=>{let f=-1;for(let j=0;j<l.length;j++){const x=l[j];if(x==null||e(x)||k(x)!=k(v))continue;const o=OR(x,v);if(t==0){if(o==0)return j}else if(t==1?o<=0:o>=0)f=j;else break}return f};
function ns(a){const o=[];for(const n of a){const q=RT(n);if(q){for(const v of CL(q)){if(e(v))return v;if(typeof v=='number')o.push(v)}}else{const v=TN(ev(n));if(e(v))return v;o.push(v)}}return o}
function sd(a,left){const t=TT(ev(a[0]));if(e(t))return t;let n=1;if(a.length==2){n=W(a[1]);if(e(n))return n}if(n<0)return V;return left?t.slice(0,n):n==0?'':t.slice(-n)}
function pt(a,j){let n=TN(ev(a[0]));if(e(n))return n;const d=new Date((n+EP)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][j]}
const VT=a=>{const v=ev(a[0]);if(e(v))return v;if(v==null)return A;const q=RT(a[1]);if(!q)return V;return[v,q]};
const SM=(a,n)=>{const x=ns(a);if(e(x))return x;if(n==2)return x.length?Math.min(...x):0;if(n==3)return x.length?Math.max(...x):0;let s=0;for(const v of x)s+=v;return n==0?s:x.length?s/x.length:Y};
const H={
SUM:a=>SM(a,0),AVERAGE:a=>SM(a,1),MIN:a=>SM(a,2),MAX:a=>SM(a,3),
COUNT:a=>{let n=0;for(const z of a){const q=RT(z);if(q){for(const v of CL(q))if(typeof v=='number')n++}else{const v=ev(z);if(typeof v=='number'||typeof v=='boolean')n++;else if(typeof v=='string'&&!e(TN(v)))n++}}return n},
IF:a=>{const c=TB(ev(a[0]));if(e(c))return c;return c?ev(a[1]):a[2]?ev(a[2]):!1},
VLOOKUP:a=>{const z=VT(a);if(e(z))return z;const v=z[0],g=z[1];const col=W(a[2]);if(e(col))return col;const ap=a.length==4?TB(ev(a[3])):!0;if(e(ap))return ap;if(col<1)return V;if(col>g[2]-g[0]+1)return R;const kk=lk(v,CL([g[0],g[1],g[0],g[3]]),ap?1:0);if(kk<0)return A;return cv((g[1]+kk)*32+g[0]+col-1)},
INDEX:a=>{const g=RT(a[0]);if(!g)return V;let row=W(a[1]);if(e(row))return row;let col=1;if(a.length==3){col=W(a[2]);if(e(col))return col}else if(g[1]==g[3]&&g[2]>g[0]){col=row;row=1}if(row<1||col<1)return V;if(row>g[3]-g[1]+1||col>g[2]-g[0]+1)return R;return cv((g[1]+row-1)*32+g[0]+col-1)},
MATCH:a=>{const z=VT(a);if(e(z))return z;const v=z[0],g=z[1];let t=1;if(a.length==3){t=W(a[2]);if(e(t))return t;t=Math.sign(t)}if(g[1]!=g[3]&&g[0]!=g[2])return A;const kk=lk(v,CL(g),t);return kk<0?A:kk+1},
CONCAT:a=>{let s='';for(const z of a){const q=RT(z),vs=q?CL(q):[ev(z)];for(const v of vs){const t=TT(v);if(e(t))return t;s+=t}}return s},
LEFT:a=>sd(a,!0),
RIGHT:a=>sd(a,!1),
LEN:a=>{const t=TT(ev(a[0]));return e(t)?t:t.length},
DATE:a=>{const p=[];for(const z of a){const x=W(z);if(e(x))return x;p.push(x)}const[y,m,d]=p;if(y<1900||y>9999)return N;return Date.UTC(y,m-1,d)/864e5-EP},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2)};
const EV={l:n=>n[1],r:n=>cv(n[2]*32+n[1]),g:()=>V,e:()=>E,n:n=>{const v=ev(n[2]);if(n[1]=='+')return v;const x=TN(v);return e(x)?x:x==0?0:-x},p:n=>{const x=TN(ev(n[1]));return e(x)?x:x/100},f:n=>{const h=H[n[1]];return h?h(n[2]):E},b:n=>bo(n[1],ev(n[2]),ev(n[3]))};
const ev=n=>EV[n[0]](n);
const ig={},dd={};
for(const g of ids){if(cy[g])continue;const ds=dp[g].filter(h=>!cy[h]);ig[g]=ds.length;for(const h of ds)(dd[h]||(dd[h]=[])).push(g)}
const qu=ids.filter(g=>!cy[g]&&!ig[g]);
while(qu.length){const g=qu.pop();let v=ev(am[g]);vl[g]=v==null?0:v;for(const h of dd[g]||[]){const n=ig[h]-1;ig[h]=n;if(!n)qu.push(h)}}
const fm=v=>e(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):v==null?'0':''+v;
return f.map(([r,g])=>r+'\t'+fm(vl[g])+'\n').join('')}
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
for(const id of fs.readdirSync(I).sort()){const o=sv(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8'));fs.mkdirSync(O+'/'+id,{recursive:!0});fs.writeFileSync(O+'/'+id+'/values.txt',o)}

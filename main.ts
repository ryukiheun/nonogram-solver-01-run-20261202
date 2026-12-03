import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
import{pathToFileURL}from'node:url';
export function parse(t){let L=t.replace(/\r/g,'').split('\n'),[W,H]=L[0].trim().split(/\s+/).map(Number),c=s=>!s||!s.trim()||s.trim()==='0'?[]:s.trim().split(/\s+/).map(Number).filter(x=>x>0);W=Math.min(200,Math.max(1,W|0||1));H=Math.min(200,Math.max(1,H|0||1));let rows=L.slice(1,1+H).map(c),cols=L.slice(1+H,1+H+W).map(c);while(rows.length<H)rows.push([]);while(cols.length<W)cols.push([]);return{W,H,rows,cols}}
const sF=new Uint8Array(65536),sB=new Uint8Array(65536),sP=new Int32Array(512),sPf=new Uint8Array(512),sPe=new Uint8Array(512);
function makeClue(clues,n){let m=clues.length,lo=new Int32Array(m+1),hi=new Int32Array(m+1),a=0;for(let j=0;j<m;j++){lo[j]=a;a+=clues[j]+1}lo[m]=a-1;let r=0;for(let j=m-1;j>=0;j--){r+=clues[j]+(j<m-1?1:0);hi[j]=n-r}hi[m]=n;return{clues,m,lo,hi}}
function lineSolve(v,n,ln,oi,ov){let{clues,m,lo,hi}=ln,S=m+1;for(let i=0;i<n;i++)sP[i+1]=sP[i]+(v[i]<0?1:0);sF.fill(0,0,(n+1)*S);sB.fill(0,0,(n+1)*S);sPf.fill(0,0,n);sPe.fill(0,0,n);sF[0]=1;
for(let j=0;j<=m;j++)for(let i=j?lo[j]:0;i<=hi[j];i++){if(!sF[i*S+j])continue;if(i<n&&v[i]!==1)sF[(i+1)*S+j]=1;if(j<m){let L=clues[j];if(i+L<=n&&sP[i+L]===sP[i]&&(i+L===n||v[i+L]!==1))sF[(i+L+(i+L<n?1:0))*S+j+1]=1}}
if(!sF[n*S+m])return-1;sB[n*S+m]=1;
for(let j=m;j>=0;j--)for(let i=hi[j];i>=(j?lo[j]:0);i--){if(!(i===n&&j===m)){let x=0;if(i<n&&v[i]!==1&&sB[(i+1)*S+j])x=1;if(!x&&j<m){let L=clues[j];if(i+L<=n&&sP[i+L]===sP[i]&&(i+L===n||v[i+L]!==1)&&sB[(i+L+(i+L<n?1:0))*S+j+1])x=1}sB[i*S+j]=x}
if(!sF[i*S+j])continue;if(i<n&&v[i]!==1&&sB[(i+1)*S+j])sPe[i]=1;if(j<m){let L=clues[j];if(i+L<=n&&sP[i+L]===sP[i]&&(i+L===n||v[i+L]!==1)&&sB[(i+L+(i+L<n?1:0))*S+j+1]){for(let t=i;t<i+L;t++)sPf[t]=1;if(i+L<n)sPe[i+L]=1}}}
let c=0;for(let i=0;i<n;i++)if(!v[i]){if(!sPf[i]){oi[c]=i;ov[c++]=-1}else if(!sPe[i]){oi[c]=i;ov[c++]=1}}return c}
const pQ=[],pInq=new Uint8Array(512),pT=[],pV=new Int8Array(512),pOi=new Int32Array(512),pOv=new Int8Array(512);
export function propagate(p,g,seeds){let{W,H}=p;if(!p.rowClues){p.rowClues=p.rows.map(c=>makeClue(c,W));p.colClues=p.cols.map(c=>makeClue(c,H))}
pQ.length=0;pT.length=0;pInq.fill(0);let push=id=>{if(!pInq[id]){pQ.push(id);pInq[id]=1;pT.push(id)}};
if(seeds)for(let s of seeds)push(s);else for(let i=0;i<H+W;i++)push(i);
let fixed=0,ok=1;
while(pQ.length){let id=pQ.pop();pInq[id]=0;let isR=id<H,n=isR?W:H;for(let t=0;t<n;t++)pV[t]=isR?g[id*W+t]:g[t*W+id-H];
let c=lineSolve(pV,n,isR?p.rowClues[id]:p.colClues[id-H],pOi,pOv);if(c<0){ok=0;break}
for(let k=0;k<c;k++){let t=pOi[k],idx=isR?id*W+t:t*W+id-H;if(g[idx]&&g[idx]!==pOv[k]){ok=0;break}if(!g[idx]){g[idx]=pOv[k];fixed++;push(isR?H+t:t)}}if(!ok)break}
for(let id of pT)pInq[id]=0;return ok?fixed:-1}
function makeLine(clues){let m=clues.length,ready=[],sep=[],fill=[],inside=[],s=0;
for(let j=0;j<=m;j++){ready.push(s);sep.push(j?s-1:-1);if(j<m)fill.push(s);s++;if(j<m){for(let k=1;k<clues[j];k++){fill.push(s);inside.push(s);s++}s++}}
return{m,S:s,ready,sep,fill,inside}}
const bF=new Float64Array(262144),bB=new Float64Array(262144);
function linePost(lo,n,ln,out){let{S,ready,sep,fill,inside,m}=ln;bF.fill(0,0,(n+1)*S);bF[0]=1;
for(let i=0;i<n;i++){let p1=1/(1+Math.exp(-lo[i])),p0=1-p1,base=i*S,nb=(i+1)*S,sum=0;
for(let j=0;j<=m;j++){let r=ready[j],v=bF[base+r];if(sep[j]>=0)v+=bF[base+sep[j]];bF[nb+r]=p0*v;sum+=bF[nb+r]}
for(let st of fill){bF[nb+st+1]=p1*bF[base+st];sum+=bF[nb+st+1]}
if(sum>0)for(let st=0;st<S;st++)bF[nb+st]/=sum}
bB.fill(0,0,(n+1)*S);bB[n*S+ready[m]]=1;if(m>0)bB[n*S+sep[m]]=1;
for(let i=n-1;i>=0;i--){let p1=1/(1+Math.exp(-lo[i])),p0=1-p1,base=i*S,nb=(i+1)*S,mx=0;
for(let j=0;j<=m;j++){let r=ready[j],v=p0*bB[nb+r];if(j<m)v+=p1*bB[nb+r+1];bB[base+r]=v;if(v>mx)mx=v;
if(sep[j]>=0){let sv=p0*bB[nb+r];bB[base+sep[j]]=sv;if(sv>mx)mx=sv}}
for(let st of inside){let v=p1*bB[nb+st+1];bB[base+st]=v;if(v>mx)mx=v}
if(mx>0)for(let st=0;st<S;st++)bB[base+st]/=mx}
for(let i=0;i<n;i++){let p1=1/(1+Math.exp(-lo[i])),p0=1-p1,base=i*S,nb=(i+1)*S,w0=0,w1=0;
for(let j=0;j<=m;j++){let r=ready[j];w0+=bF[base+r]*p0*bB[nb+r];if(sep[j]>=0)w0+=bF[base+sep[j]]*p0*bB[nb+r]}
for(let st of fill)w1+=bF[base+st]*p1*bB[nb+st+1];
out[i]=Math.log((w1+1e-300)/(w0+1e-300))}}
function makeRng(seed){let a=seed>>>0;return()=>{a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
export function bpRun(p,fixed,iters,state,opt={}){let{W,H}=p,alpha=opt.alpha??.5,gamma=opt.gamma??0;
let R=state?state.R:new Float64Array(W*H),C=state?state.C:new Float64Array(W*H),field=state?.field||new Float64Array(W*H);
if(!state&&opt.noise){let rnd=makeRng(opt.seed||1);for(let i=0;i<W*H;i++){R[i]=(rnd()*2-1)*opt.noise;C[i]=(rnd()*2-1)*opt.noise}}
let rowLines=p.rowLines||(p.rowLines=p.rows.map(makeLine)),colLines=p.colLines||(p.colLines=p.cols.map(makeLine));
let lo=new Float64Array(Math.max(W,H)),post=new Float64Array(Math.max(W,H)),clamp=v=>v>30?30:v<-30?-30:v;
for(let it=0;it<iters;it++){
for(let y=0;y<H;y++){for(let x=0;x<W;x++){let i=y*W+x;lo[x]=fixed[i]?fixed[i]*30:C[i]+field[i]}linePost(lo,W,rowLines[y],post);
for(let x=0;x<W;x++){let i=y*W+x;R[i]=(1-alpha)*R[i]+alpha*clamp(post[x]-lo[x])}}
for(let x=0;x<W;x++){for(let y=0;y<H;y++){let i=y*W+x;lo[y]=fixed[i]?fixed[i]*30:R[i]+field[i]}linePost(lo,H,colLines[x],post);
for(let y=0;y<H;y++){let i=y*W+x;C[i]=(1-alpha)*C[i]+alpha*clamp(post[y]-lo[y])}}
if(gamma)for(let i=0;i<W*H;i++)if(!fixed[i])field[i]+=gamma*Math.tanh((R[i]+C[i]+field[i])/2)}
let L=new Float64Array(W*H);for(let i=0;i<W*H;i++)L[i]=fixed[i]?fixed[i]*60:R[i]+C[i]+field[i];
return{L,state:{R,C,field}}}
export function dfsSolve(p,g0,L,cap){let nodes=0;
function dfs(g,seeds,d=0){if(++nodes>cap||d>800)return'cap';if(propagate(p,g,seeds)<0)return null;
let best=-1,bs=-1;for(let i=0;i<g.length;i++)if(!g[i]){let a=L?Math.abs(L[i]):0;if(a>bs){bs=a;best=i}}
if(best<0)return g;let first=L&&L[best]<0?-1:1;
for(let v of[first,-first]){let c=Int8Array.from(g);c[best]=v;let r=dfs(c,[(best/p.W)|0,p.H+best%p.W],d+1);if(r==='cap')return'cap';if(r)return r}
return null}
let r=dfs(Int8Array.from(g0),null);return{nodes,solved:!!r&&r!=='cap',grid:r&&r!=='cap'?r:null}}
function badCount(p,g){let bad=0,clueOf=cells=>{let o=[],r=0;for(let v of cells){if(v>0)r++;else if(r){o.push(r);r=0}}if(r)o.push(r);return o};
for(let y=0;y<p.H;y++){let row=[];for(let x=0;x<p.W;x++)row.push(g[y*p.W+x]);if(JSON.stringify(clueOf(row))!==JSON.stringify(p.rows[y]))bad++}
for(let x=0;x<p.W;x++){let col=[];for(let y=0;y<p.H;y++)col.push(g[y*p.W+x]);if(JSON.stringify(clueOf(col))!==JSON.stringify(p.cols[x]))bad++}
return bad}
export function rrrRun(p,opt={}){let{W,H,rows,cols}=p;
let rowLines=p.rowLines||(p.rowLines=rows.map(makeLine)),colLines=p.colLines||(p.colLines=cols.map(makeLine));
let iters=opt.iters??250,beta=opt.beta??1,tau0=opt.tau0??1,tau1=opt.tau1??.15,rand=makeRng(opt.seed??1);
let x=new Float64Array(W*H),y=new Float64Array(W*H),z=new Float64Array(W*H);
for(let i=0;i<x.length;i++)x[i]=.5+(rand()-.5)*(opt.noise??.01);
let u=new Float64Array(Math.max(W,H)),o=new Float64Array(Math.max(W,H)),lo=new Float64Array(Math.max(W,H)),post=new Float64Array(Math.max(W,H));
let softProj=(n,ln,tau)=>{for(let i=0;i<n;i++)lo[i]=(2*u[i]-1)/tau;linePost(lo,n,ln,post);for(let i=0;i<n;i++)o[i]=1/(1+Math.exp(-post[i]))};
let bestBad=1e9,bestG=null;
for(let it=0;it<iters;it++){let tau=tau0*Math.pow(tau1/tau0,it/iters);
for(let cx=0;cx<W;cx++){for(let yy=0;yy<H;yy++)u[yy]=x[yy*W+cx];softProj(H,colLines[cx],tau);for(let yy=0;yy<H;yy++)y[yy*W+cx]=o[yy]}
for(let ry=0;ry<H;ry++){for(let xx=0;xx<W;xx++)u[xx]=2*y[ry*W+xx]-x[ry*W+xx];softProj(W,rowLines[ry],tau);for(let xx=0;xx<W;xx++)z[ry*W+xx]=o[xx]}
for(let i=0;i<x.length;i++)x[i]+=beta*(z[i]-y[i]);
if(it%5===4){let g=new Int8Array(W*H);for(let i=0;i<x.length;i++)g[i]=z[i]>.5?1:-1;let bad=badCount(p,g);
if(bad<bestBad){bestBad=bad;bestG=g}if(!bad)break}}
let L=new Float64Array(W*H);for(let i=0;i<x.length;i++){let v=Math.max(.001,Math.min(.999,(y[i]+z[i])/2));L[i]=Math.log(v/(1-v))*4}
return{L,bestG,bestBad}}
export function probeDfs(p,g0,L,probeCap,candLimit){let probes=0,order=[...g0.keys()].sort((a,b)=>(L?Math.abs(L[b])-Math.abs(L[a]):0));
function dfs(g,seeds,d=0){if(d>800)return'cap';if(propagate(p,g,seeds)<0)return null;
for(;;){let unk=0;for(let v of g)if(!v)unk++;if(!unk)return g;if(++probes>probeCap)return'cap';
let cands=[];for(let i of order){if(!g[i])cands.push(i);if(cands.length>=candLimit)break}
let best=null,forced=null,dead=false;
for(let idx of cands){let gains=[0,0],grids=[null,null];
[1,-1].forEach((v,k)=>{let c=Int8Array.from(g);c[idx]=v;let f=propagate(p,c,[(idx/p.W)|0,p.H+idx%p.W]);grids[k]=f>=0?c:null;gains[k]=f>=0?f+1:1e9});
if(!grids[0]&&!grids[1]){dead=true;break}
if(!grids[0]||!grids[1]){forced=grids[0]||grids[1];break}
let score=Math.min(gains[0],gains[1])*1024+gains[0]+gains[1];if(!best||score>best.score)best={idx,score}}
if(dead)return null;if(forced){g=forced;continue}
let idx=best.idx,first=L&&L[idx]<0?-1:1;
for(let v of[first,-first]){let c=Int8Array.from(g);c[idx]=v;let r=dfs(c,[(idx/p.W)|0,p.H+idx%p.W],d+1);if(r==='cap')return'cap';if(r)return r}
return null}}
let r=dfs(Int8Array.from(g0),null);return{probes,solved:!!r&&r!=='cap',grid:r&&r!=='cap'?r:null}}
export function solveSet(jobs,budget){let state=jobs.map(({p})=>{let g=new Int8Array(p.W*p.H);propagate(p,g,null);
let unk=0;for(let v of g)if(!v)unk++;return{p,g,unk,solved:null,L:null,bestG:null,bestBad:1e9}});
let spend=u=>{budget-=u};
let area=s=>s.p.W*s.p.H/4500;
for(let s of state){try{if(s.unk===0){s.solved=s.g;continue}
if(s.unk<=60){let r=dfsSolve(s.p,s.g,null,20000);spend(r.nodes*.05*area(s));if(r.solved)s.solved=r.grid;continue}
let{L}=bpRun(s.p,s.g,80,null,{alpha:.9});s.L=L;spend(80*area(s));
let r=dfsSolve(s.p,s.g,L,2500);spend(r.nodes*.05*area(s));if(r.solved)s.solved=r.grid}catch{}}
let bpA=(opt,iters,cap)=>s=>{let{L}=bpRun(s.p,s.g,iters,null,opt);s.L=L;spend(iters*area(s));let r=dfsSolve(s.p,s.g,L,cap);spend(r.nodes*.05*area(s));return r};
let rrrA=opt=>s=>{let r=rrrRun(s.p,opt);s.L=r.L;spend((opt.iters??250)*area(s));
if(r.bestBad<s.bestBad){s.bestBad=r.bestBad;s.bestG=r.bestG}
if(r.bestBad===0)return{solved:true,grid:r.bestG};
let d=dfsSolve(s.p,s.g,r.L,2500);spend(d.nodes*.05*area(s));return d};
let probeA=(cap,cand)=>s=>{if(!s.L){let{L}=bpRun(s.p,s.g,80,null,{alpha:.9});s.L=L;spend(80*area(s))}let r=probeDfs(s.p,s.g,s.L,cap,cand);spend(r.probes*.7*area(s));return r};
let attempts=[bpA({alpha:.9,noise:3,seed:33},80,2500),bpA({alpha:.9,noise:5,seed:44},80,2500),
rrrA({beta:1,tau1:.15,seed:9,noise:.2}),bpA({alpha:.9,noise:2,seed:22},80,2500),
bpA({alpha:.75},120,6000),probeA(600,20),rrrA({beta:.7,tau1:.2,seed:3,noise:.05}),
bpA({alpha:.9,noise:4,seed:55},80,4000),bpA({alpha:.85,noise:3,seed:66},100,4000),
rrrA({beta:1,tau1:.2,seed:17,noise:.3}),probeA(1500,12),bpA({alpha:.9,noise:6,seed:77},80,6000),
rrrA({beta:.85,tau1:.12,seed:23,noise:.1,iters:350}),bpA({alpha:.95,noise:3,seed:88},80,6000),probeA(3000,20)];
for(let attempt of attempts)for(let s of state){if(s.solved||budget<=0)continue;try{let r=attempt(s);if(r.solved)s.solved=r.grid}catch{}}
return state.map(s=>{if(s.solved)return s.solved;if(s.bestG)return s.bestG;
let out=Int8Array.from(s.g);for(let i=0;i<out.length;i++)if(!out[i])out[i]=s.L&&s.L[i]>0?1:-1;return out})}
export function solvePuzzle(p){return solveSet([{p}],4000)[0]}
function main(){let I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',jobs=[],ids=[];
try{ids=readdirSync(I).sort()}catch{}
let write=(id,p,grid)=>{try{let rows=[];
for(let y=0;y<p.H;y++){let row='';for(let x=0;x<p.W;x++)row+=grid&&grid[y*p.W+x]>0?'#':'.';rows.push(row)}
mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),rows.join('\n')+'\n')}catch{}};
for(let id of ids){try{let p=parse(readFileSync(join(I,id,'puzzle.txt'),'utf8'));jobs.push({id,p});write(id,p,null)}
catch{try{let[W,H]=readFileSync(join(I,id,'puzzle.txt'),'utf8').trim().split(/\s+/).map(Number);
if(W>0&&H>0&&W<=200&&H<=200)write(id,{W:W|0,H:H|0},null)}catch{}}}
jobs.sort((a,b)=>a.p.W*a.p.H-b.p.W*b.p.H);
let grids;try{grids=solveSet(jobs,4000)}catch{grids=jobs.map(({p})=>new Int8Array(p.W*p.H).fill(-1))}
jobs.forEach(({id,p},ji)=>write(id,p,grids[ji]))}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)main();

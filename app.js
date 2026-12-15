const GROUPS=HIKE.list.map(id=>({id,...HIKE.groups[id]})),G=HIKE.dem;
let cur=0,all=false,D=GROUPS[0].days;
const HALF=3100,CX=70,CY=110,NG=207;
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)];
const hm=m=>{m=Math.round(m);return String(Math.floor(m/60)).padStart(2,'0')+':'+String(m%60).padStart(2,'0')};
const dur=m=>{m=Math.round(m);return (m>=60?Math.floor(m/60)+' 小時 ':'')+(m%60)+' 分'};
const DN=['第一天 12/12（六）','第二天 12/13（日）'],COL=['#e85a1e','#0b8fc4'];
let day=0,T=D[0].t0,step=50,exag=2,showTags=true,playing=false,yaw=.55,pitch=.55,zoom=1;
let camMode='follow',grow=1,growT0=-1,anim=!matchMedia('(prefers-reduced-motion: reduce)').matches,speed=1,now=0,heading=0;
const target=[0,.1,0],pan=[0,0];let camDist=13;

/* ---- terrain ---- */
const cr=(a,b,c,d,t)=>b+.5*t*(c-a+t*(2*a-5*b+4*c-d+t*(3*(b-c)+d-a)));
const at=(i,j)=>G[Math.max(0,Math.min(NG-1,j))][Math.max(0,Math.min(NG-1,i))];
const M=200,H=[];
for(let j=0;j<=M;j++){H[j]=[];for(let i=0;i<=M;i++){const x=i*(NG-1)/M,y=j*(NG-1)/M,a=Math.floor(x),b=Math.floor(y),u=x-a,v=y-b;
 H[j][i]=cr(...[-1,0,1,2].map(k=>cr(at(a-1,b+k),at(a,b+k),at(a+1,b+k),at(a+2,b+k),u)),v)+.01}}
function hAt(x,y){const i=Math.max(0,Math.min(M-1e-6,(x-CX+HALF)/(2*HALF)*M)),j=Math.max(0,Math.min(M-1e-6,(y-CY+HALF)/(2*HALF)*M)),a=i|0,b=j|0,u=i-a,v=j-b;
 return H[b][a]*(1-u)*(1-v)+H[b][a+1]*u*(1-v)+H[b+1][a]*(1-u)*v+H[b+1][a+1]*u*v}
let LO=1e9,HI=-1e9;H.forEach(r=>r.forEach(h=>{LO=Math.min(LO,h);HI=Math.max(HI,h)}));
const BASE=Math.floor(LO/100)*100;
const W=(x,y,z)=>[(x-CX)/1000,(z-BASE)/1000*exag,-(y-CY)/1000];
const node=(i,j)=>[CX-HALF+2*HALF*i/M,CY-HALF+2*HALF*j/M,H[j][i]];
function clip(poly,L,keepAbove){const out=[];for(let i=0;i<poly.length;i++){const a=poly[i],b=poly[(i+1)%poly.length],ia=keepAbove?a[2]>=L:a[2]<L,ib=keepAbove?b[2]>=L:b[2]<L;
 if(ia)out.push(a);if(ia!==ib){const t=(L-a[2])/(b[2]-a[2]);out.push([a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,L])}}return out}
function tint(h){const t=Math.max(0,Math.min(1,(h-BASE)/(HI-BASE))),S=[[.33,.52,.31],[.46,.64,.33],[.66,.72,.38],[.80,.68,.44],[.94,.91,.78]],k=Math.min(3.999,t*4),i=k|0,f=k-i;return S[i].map((c,n)=>c+(S[i+1][n]-c)*f)}
function buildTerrain(){
 const v=[];
 const put=(p,n,c)=>v.push(...p,...n,...c);
 const tri=(a,b,c,n,col)=>{put(a,n,col);put(b,n,col);put(c,n,col)};
 const wall=(p,q,top,bot,n,col)=>{const a=W(p[0],p[1],top),b=W(q[0],q[1],top),c=W(p[0],p[1],bot),d=W(q[0],q[1],bot),rock=[col[0]*.45+.34,col[1]*.35+.24,col[2]*.3+.16],dk=rock.map(x=>x*.72),md=rock;
  put(a,n,md);put(b,n,md);put(c,n,dk);put(b,n,md);put(d,n,dk);put(c,n,dk)};
 for(let j=0;j<M;j++)for(let i=0;i<M;i++){
  for(const t of[[node(i,j),node(i+1,j),node(i+1,j+1)],[node(i,j),node(i+1,j+1),node(i,j+1)]]){
   const mn=Math.min(t[0][2],t[1][2],t[2][2]),mx=Math.max(t[0][2],t[1][2],t[2][2]);
   for(let L=Math.floor(mn/step)*step;L<=mx;L+=step){
    const col=tint(L),band=clip(clip(t,L,true),L+step,false),lv=Math.max(BASE,L);
    for(let k=2;k<band.length;k++)tri(W(band[0][0],band[0][1],lv),W(band[k-1][0],band[k-1][1],lv),W(band[k][0],band[k][1],lv),[0,1,0],col);
    if(L>mn&&L>BASE){const cut=clip(t,L,true).filter(p=>Math.abs(p[2]-L)<1e-6);
     if(cut.length>1){const[p,q]=cut,low=t.reduce((a,b)=>a[2]<b[2]?a:b);let nx=q[1]-p[1],ny=p[0]-q[0];if(nx*(low[0]-p[0])+ny*(low[1]-p[1])<0){nx=-nx;ny=-ny}const l=Math.hypot(nx,ny)||1;
      wall(p,q,L,L-step,[nx/l,0,-ny/l],col)}}
   }
  }
 }
 /* outer skirt and base plate */
 const bot=BASE-160,sc=[.55,.41,.28];
 for(let i=0;i<M;i++)for(const[a,b,n]of[[node(i,0),node(i+1,0),[0,0,1]],[node(i,M),node(i+1,M),[0,0,-1]],[node(0,i),node(0,i+1),[-1,0,0]],[node(M,i),node(M,i+1),[1,0,0]]]){
  const ta=Math.max(BASE,Math.floor(a[2]/step)*step),tb=Math.max(BASE,Math.floor(b[2]/step)*step),top=Math.min(ta,tb);
  wall(a,b,top,BASE,n,tint(BASE+(top-BASE)/2));wall(a,b,BASE,bot,n,sc)}
 return new Float32Array(v);
}

/* ---- route ---- */
const routeY=p=>Math.max(p[2],Math.floor(hAt(p[0],p[1])/step)*step)+14;
function buildRoute(days){
 const v=[];days.forEach((d,n)=>{for(let i=1;i<d.pts.length;i++){const a=d.pts[i-1],b=d.pts[i],A=W(a[0],a[1],routeY(a)),B=W(b[0],b[1],routeY(b));
  for(const[e,s]of[[0,-1],[0,1],[1,-1],[1,-1],[0,1],[1,1]])v.push(...A,...B,e,s,e?b[3]:a[3],n)}});
 return new Float32Array(v);
}
const posAt=(n,t)=>posIn(D,n,t);
function posIn(days,n,t){const P=days[n].pts;if(t<=P[0][3])return{p:P[0],km:0,state:'尚未出發',i:0};const last=P[P.length-1];if(t>=last[3])return{p:last,km:last[5]/1000,state:'當日結束',i:P.length-1};
 let i=1;while(P[i][3]<t)i++;const a=P[i-1],b=P[i],f=(t-a[3])/Math.max(1,b[3]-a[3]);const p=a.map((x,k)=>x+(b[k]-x)*f);return{p,km:p[5]/1000,state:'行進中',i}}
function climb(P,i0,i1){let ref=P[i0][2],u=0,d=0;for(let i=i0+1;i<=i1;i++){const z=P[i][2];if(z-ref>8){u+=z-ref;ref=z}else if(ref-z>8){d+=ref-z;ref=z}}return[Math.round(u),Math.round(d)]}

/* ---- sky by time of day (approx. sunrise 06:30, sunset 17:05) ---- */
const KEY=[[300,'#4a6580','#90a8a8',[.46,.56,.70],[0,0,0],1,'清晨・天未亮'],[370,'#7f8fb0','#f2b99a',[.55,.55,.64],[.35,.22,.16],.5,'天將亮'],[400,'#93b7cf','#ffd6a0',[.62,.60,.62],[.70,.52,.34],.12,'日出'],
 [480,'#8cc7e6','#e3f1e0',[.62,.66,.68],[.52,.50,.42],0,'上午'],[720,'#7dbfe8','#e8f4e2',[.66,.69,.70],[.50,.49,.43],0,'白天'],[930,'#8ebfdc','#f3ecd2',[.64,.63,.64],[.55,.47,.33],0,'下午'],
 [1005,'#93a8cc','#ffc184',[.60,.54,.56],[.68,.42,.24],.08,'黃昏'],[1045,'#6c79a6','#d99a9c',[.55,.55,.68],[.28,.17,.18],.55,'日落後'],[1100,'#46627f','#8aa3a6',[.46,.57,.72],[0,0,0],1,'夜間'],[1320,'#3d5874','#7f9a9e',[.44,.55,.70],[0,0,0],1,'夜間']];
const rgb=h=>[1,3,5].map(i=>parseInt(h.substr(i,2),16)/255);
function skyAt(t){let i=1;while(i<KEY.length-1&&KEY[i][0]<t)i++;const a=KEY[i-1],b=KEY[i],f=Math.max(0,Math.min(1,(t-a[0])/(b[0]-a[0]))),mix=(x,y)=>x.map((v,k)=>v+(y[k]-v)*f);
 const az=Math.PI*Math.max(0,Math.min(1,(t-390)/(1025-390)));
 return{c1:mix(rgb(a[1]),rgb(b[1])),c2:mix(rgb(a[2]),rgb(b[2])),amb:mix(a[3],b[3]),sun:mix(a[4],b[4]),night:a[5]+(b[5]-a[5])*f,orb:[.16+.68*Math.max(0,Math.min(1,t>=390&&t<=1035?(t-390)/645:t<390?(t-300)/90*.3:(t-1035)/285)),.70+.2*Math.sin(t>=390&&t<=1035?az:1.2)],moon:t<390||t>1035?1:0,label:(f<.5?a:b)[6],dir:[Math.cos(az),.35+.75*Math.sin(az),.45]}}

/* ---- WebGL ---- */
const cv=$('#gl'),gl=cv.getContext('webgl2',{antialias:true,alpha:false});
function prog(vs,fs){const p=gl.createProgram();for(const[t,s]of[[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){const o=gl.createShader(t);gl.shaderSource(o,'#version 300 es\nprecision highp float;\n'+s);gl.compileShader(o);if(!gl.getShaderParameter(o,gl.COMPILE_STATUS))console.error(gl.getShaderInfoLog(o));gl.attachShader(p,o)}gl.linkProgram(p);return p}
function vao(data,p,spec){const a=gl.createVertexArray();gl.bindVertexArray(a);const b=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,b);gl.bufferData(gl.ARRAY_BUFFER,data,gl.STATIC_DRAW);
 const stride=spec.reduce((s,x)=>s+x[1],0)*4;let off=0;for(const[n,k]of spec){const l=gl.getAttribLocation(p,n);gl.enableVertexAttribArray(l);gl.vertexAttribPointer(l,k,gl.FLOAT,false,stride,off);off+=k*4}gl.bindVertexArray(null);return{a,b,n:data.length/(stride/4)}}
let terr,routes=[],quad,plateQ,pT,pR,pS,pP,tex,native=null,dirty=true;
const U=(p,n)=>gl.getUniformLocation(p,n);
const RISE=`vec3 rise(vec3 p){p.y=min(p.y,grow);return p;}`;
let pTr,cone,trees,pC,cloudQ;
function initGL(){
 pS=prog(`in vec2 q;out vec2 t;void main(){t=q*.5+.5;gl_Position=vec4(q,.999,1);}`,
  `in vec2 t;uniform vec3 c1,c2,amb;uniform float night,time,asp,moon,yaw;uniform vec2 orb;out vec4 o;
  float h(float x){return fract(sin(x*127.1)*43758.5453);}float nz(float x){float i=floor(x),f=fract(x);return mix(h(i),h(i+1.),f*f*(3.-2.*f));}
  void main(){vec3 c=mix(c2,c1,smoothstep(.2,1.,t.y));vec2 d=(t-orb)*vec2(asp,1.);float r=length(d);
   if(moon>.5){float m=smoothstep(.034,.030,r)*smoothstep(.024,.032,length(d-vec2(.014,.008)));c=mix(c,vec3(1.,.97,.85),m);c+=vec3(.12,.13,.12)*exp(-r*r*220.);
     vec2 g=floor(gl_FragCoord.xy/3.);float s=fract(sin(dot(g,vec2(12.9898,78.233)))*43758.5453);c+=step(.997,s)*smoothstep(.5,.9,t.y)*(.45+.35*sin(time*2.+s*900.));}
   else{c=mix(c,vec3(1.,.95,.72),smoothstep(.045,.040,r));c+=vec3(.30,.24,.10)*exp(-r*r*60.);}
   for(int k=0;k<3;k++){float f=float(k),x=t.x*asp*(3.+f*1.6)+yaw*(.5+f*.5)+f*17.;float ridge=.66-f*.105+(nz(x)*.11+nz(x*2.7)*.04);
     vec3 green=mix(vec3(.55,.70,.66),vec3(.30,.48,.32),f/2.)*min(vec3(1),amb+.34);c=mix(c,mix(green,c2,.45-f*.16),smoothstep(ridge+.002,ridge-.002,t.y));}
   c=mix(c,c2,smoothstep(.34,.0,t.y)*.75);o=vec4(c,1);}`);
 pT=prog(`in vec3 p,n,c;uniform mat4 m;uniform float grow;out vec3 P,N,C;${RISE}void main(){P=rise(p);N=n;C=c;gl_Position=m*vec4(P,1);}`,
  `in vec3 P,N,C;uniform vec3 amb,sun,dir,lamp;uniform float night,time;out vec4 o;
  float h(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}float nz(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(h(i),h(i+vec2(1,0)),f.x),mix(h(i+vec2(0,1)),h(i+1.),f.x),f.y);}
  void main(){vec3 col=C;float top=step(.9,N.y);
   col*=mix(.90+.10*step(.5,fract(P.y*38.))+.05*nz(P.xz*60.),.94+.12*nz(P.xz*28.),top);
   float shade=smoothstep(.45,.75,nz(P.xz*.9+vec2(time*.09,time*.04))*.7+nz(P.xz*2.3+vec2(time*.12,0))*.3);
    if(top<.5){float band=fract(P.y*7.+nz(P.xz*3.)*.35);col*=.86+.22*step(.5,band)+.12*step(.82,band);}
  vec3 l=amb+sun*max(0.,dot(normalize(N),normalize(dir)))*(1.-shade*.6);vec3 d=lamp-P;float r=length(d);
   l+=night*vec3(1.2,.82,.40)*exp(-r*r*6.)*(.6+.4*max(0.,dot(N,d/max(r,.001))));o=vec4(col*l,1);}`);
 pTr=prog(`in vec3 p,n;in vec4 at;in float hue;uniform mat4 m;uniform float grow,time;out vec3 N;out float H,Y;
  void main(){vec3 q=p*at.w;q.x+=sin(time*1.7+at.x*9.+at.z*7.)*p.y*at.w*.09;vec3 w=q+at.xyz;if(at.y>grow-.01)w=vec3(0,-9,0);N=n;H=hue;Y=p.y;gl_Position=m*vec4(w,1);}`,
  `in vec3 N;in float H,Y;uniform vec3 amb,sun,dir;out vec4 o;void main(){vec3 c=mix(vec3(.12,.34,.20),vec3(.30,.52,.22),H)*(.8+.35*Y);if(Y<0.)c=vec3(.36,.24,.15);
  o=vec4(c*(amb+sun*max(0.,dot(normalize(N),normalize(dir)))),1);}`);
 pR=prog(`in vec3 a,b;in float e,s,tm,dy;uniform mat4 m;uniform vec2 view;uniform float wd,day,now,grow,mono,off;out float T,DY,S;${RISE}
  void main(){vec4 A=m*vec4(rise(a),1),B=m*vec4(rise(b),1);vec2 d=normalize((B.xy/B.w-A.xy/A.w)*view+1e-5);vec2 n=vec2(-d.y,d.x);vec4 p=e<.5?A:B;
  float k=mono<.5&&dy<day-.5?.55:(tm<=now?1.:.5);p.xy+=((n*s+d*(e*2.-1.)*.6)*wd*k+n*off)/view*p.w;p.z-=.004*p.w;T=tm;DY=dy;S=s;gl_Position=(mono>.5?abs(dy-day)>.5:dy>day+.5)?vec4(2,2,2,1):p;}`,
  `in float T,DY,S;uniform float day,now,ghost,time,mono;uniform vec3 mc;out vec4 o;
  void main(){vec3 col=DY<.5?vec3(1.,.40,.16):vec3(.0,.62,.86);bool done=DY<day-.5||(abs(DY-day)<.5&&T<=now);float al=1.;if(mono>.5){col=mc;done=T<=now;}
  if(!done){col=vec3(1.,.99,.93);al=.8;}else if(DY<day-.5){al=.6;}
  else{col=mix(col,vec3(1.,.93,.45),pow(.5+.5*sin(T*.16-time*5.),10.));if(abs(S)>.62)col=vec3(1);}
  o=vec4(col,al*ghost);}`);
 pP=prog(`in vec3 p;in vec2 uv;uniform mat4 m;out vec2 t;void main(){t=uv;gl_Position=m*vec4(p,1);}`,
  `in vec2 t;uniform sampler2D s;uniform vec3 amb;out vec4 o;void main(){vec3 c=texture(s,t).rgb;o=vec4(c*min(vec3(1),amb+.4),1);}`);
 pC=prog(`in vec2 q;uniform mat4 m;uniform vec3 pos;uniform vec2 view,sz;out vec2 t;void main(){t=q;vec4 c=m*vec4(pos,1);c.xy+=q*sz/view*2.;gl_Position=c;}`,
  `in vec2 t;uniform vec3 col;uniform float al,seed;out vec4 o;void main(){float a=0.;for(int i=0;i<6;i++){float f=float(i);vec2 c=vec2(-.62+f*.25,.18*sin(f*2.3+seed)-.05);float r=.30+.12*sin(f*4.1+seed*3.);a=max(a,smoothstep(r,r*.35,length((t-c)*vec2(1.,1.7))));}o=vec4(col,a*al);}`);
 quad=vao(new Float32Array([-1,-1,1,-1,-1,1,-1,1,1,-1,1,1]),pS,[['q',2]]);
 cloudQ=vao(new Float32Array([-1,-1,1,-1,-1,1,-1,1,1,-1,1,1]),pC,[['q',2]]);
 /* one low-poly pine: trunk + two cones */
 const v=[],N=6,cn=(y0,y1,rad)=>{for(let i=0;i<N;i++){const a=i/N*6.283,b=(i+1)/N*6.283,mid=(a+b)/2,ny=rad/(y1-y0),l=Math.hypot(1,ny);const n=[Math.cos(mid)/l,ny/l,Math.sin(mid)/l];
   v.push(Math.cos(a)*rad,y0,Math.sin(a)*rad,...n, 0,y1,0,...n, Math.cos(b)*rad,y0,Math.sin(b)*rad,...n)}};
 cn(.22,.78,.36);cn(.52,1.08,.27);for(const[x0,z0,x1,z1,nx,nz]of[[-.06,.06,.06,.06,0,1],[.06,-.06,-.06,-.06,0,-1],[.06,.06,.06,-.06,1,0],[-.06,-.06,-.06,.06,-1,0]]){const n=[nx,0,nz];
   v.push(x0,-.02,z0,...n,x1,-.02,z1,...n,x0,.24,z0,...n,x1,-.02,z1,...n,x1,.24,z1,...n,x0,.24,z0,...n)}
 cone=new Float32Array(v);
 tex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,tex);gl.texStorage2D(gl.TEXTURE_2D,1,gl.RGBA8,1024,128);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
}
function buildTrees(){
 let seed=7;const rnd=()=>(seed=(seed*16807)%2147483647)/2147483647,pts=GROUPS.flatMap(g=>g.days.flatMap(d=>d.pts)),out=[];
 const count=innerWidth>900?3400:1700;
 while(out.length<count*5){const x=CX-HALF+rnd()*2*HALF,y=CY-HALF+rnd()*2*HALF,h=hAt(x,y),sz=rnd();
  if(h>1330&&rnd()<.6)continue;if(Math.abs(x-CX)>HALF-60||Math.abs(y-CY)>HALF-60)continue;if(pts.some(p=>Math.abs(p[0]-x)<55&&Math.abs(p[1]-y)<55))continue;
  out.push(...W(x,y,Math.max(BASE,Math.floor(h/step)*step)),.045+sz*.055,rnd())}
 const a=gl.createVertexArray();gl.bindVertexArray(a);const b=gl.createBuffer(),ib=gl.createBuffer();
 const attr=(buf,data,list,stride,div)=>{gl.bindBuffer(gl.ARRAY_BUFFER,buf);gl.bufferData(gl.ARRAY_BUFFER,data,gl.STATIC_DRAW);for(const[n,k,off]of list){const l=gl.getAttribLocation(pTr,n);gl.enableVertexAttribArray(l);gl.vertexAttribPointer(l,k,gl.FLOAT,false,stride,off);gl.vertexAttribDivisor(l,div)}};
 attr(b,cone,[['p',3,0],['n',3,12]],24,0);attr(ib,new Float32Array(out),[['at',4,0],['hue',1,16]],20,1);gl.bindVertexArray(null);
 return{a,b,ib,n:cone.length/6,count:out.length/5};
}
function rebuild(){
 for(const o of[terr,...routes,plateQ,trees])if(o){gl.deleteBuffer(o.b);if(o.ib)gl.deleteBuffer(o.ib);gl.deleteVertexArray(o.a)}
 terr=vao(buildTerrain(),pT,[['p',3],['n',3],['c',3]]);
 routes=GROUPS.map(g=>vao(buildRoute(g.days),pR,[['a',3],['b',3],['e',1],['s',1],['tm',1],['dy',1]]));
 trees=buildTrees();
 const z=HALF/1000+.004,y0=-160/1000*exag,w=HALF/1000*.92,h=Math.min(-y0*.46,w/8),ym=y0/2,q=(x,y,u,v)=>[x,y,z,u,v];
 plateQ=vao(new Float32Array([q(-w/2,ym+h,0,0),q(-w/2,ym-h,0,1),q(w/2,ym+h,1,0),q(w/2,ym+h,1,0),q(-w/2,ym-h,0,1),q(w/2,ym-h,1,1)].flat()),pP,[['p',3],['uv',2]]);
}
/* the nameplate on the model base is real HTML drawn with HTML-in-Canvas */
const plate=document.createElement('div');plate.id='plate';
function plateText(){plate.innerHTML=`<b>小腳丫中13・結訓挑戰・露門山</b><span>等高線 ${step} m・北↑</span>`}
function initPlate(){
 plateText();cv.setAttribute('content','drawable');
 if(cv.content==='drawable'&&gl.texElementSubImage2D){native=true;plate.setAttribute('drawable','');cv.appendChild(plate);
  cv.addEventListener('paint',()=>{try{gl.bindTexture(gl.TEXTURE_2D,tex);gl.texElementSubImage2D(gl.TEXTURE_2D,0,0,0,plate,{width:1024,height:128});dirty=true}catch(e){native=false;drawPlate()}});cv.requestPaint()}
 else{cv.removeAttribute('content');drawPlate()}
 $('#mode').textContent=native?'底座銘牌：HTML-in-Canvas 原生':'底座銘牌：相容模式';
}
function drawPlate(){const c=document.createElement('canvas');c.width=1024;c.height=128;const x=c.getContext('2d');x.fillStyle='#f4efd9';x.fillRect(0,0,1024,128);x.textBaseline='middle';
 x.fillStyle='#2f5d3a';x.font='800 46px sans-serif';x.fillText('小腳丫中13・結訓挑戰・露門山',30,66,640);x.textAlign='right';x.fillStyle='#6d7f68';x.font='28px sans-serif';x.fillText(`等高線 ${step} m・北↑`,994,66);
 gl.bindTexture(gl.TEXTURE_2D,tex);gl.texSubImage2D(gl.TEXTURE_2D,0,0,0,gl.RGBA,gl.UNSIGNED_BYTE,c);dirty=true}

/* camera */
let MVP,vw=1,vh=1;
function camera(){
 const wide=innerWidth>900,r=cv.getBoundingClientRect();vw=r.width;vh=r.height;
 const asp=vw/vh,fov=.62,f=1/Math.tan(fov/2),fit=Math.min(1,(vw-(wide?260:0))/vh*(wide?.82:1.02));
 const intro=1-Math.min(1,grow/topY());
 const dist=((wide?13.4:11.6)/Math.max(.45,fit))/zoom/(camMode==='follow'?2.7:1)*(1+intro*.55);
 camDist=dist;const ya=yaw-intro*1.4,pi=pitch+intro*.45,cy=Math.cos(ya),sy=Math.sin(ya),cp=Math.cos(pi),sp=Math.sin(pi);
 const R=[[cy,0,sy],[sp*sy,cp,-sp*cy],[-cp*sy,sp,cp*cy]],tr=R.map((row,i)=>-(row[0]*target[0]+row[1]*target[1]+row[2]*target[2])-(i===2?dist:0));
 const sx=wide?-200/vw:0,shy=wide?.05:0,rows=R.map((row,i)=>[...row,tr[i]]),n=.3,fa=80,A=(fa+n)/(n-fa),B=2*fa*n/(n-fa);
 const P=[rows[0].map((v,k)=>f/asp*v-sx*rows[2][k]),rows[1].map((v,k)=>f*v-shy*rows[2][k]),rows[2].map((v,k)=>A*v+(k===3?B:0)),rows[2].map(v=>-v)];
 MVP=new Float32Array(16);for(let i=0;i<4;i++)for(let k=0;k<4;k++)MVP[k*4+i]=P[i][k];
}
const topY=()=>(HI-BASE)/1000*exag+.05;
const project=p=>{const m=MVP,w=m[3]*p[0]+m[7]*p[1]+m[11]*p[2]+m[15];return[(( m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12])/w*.5+.5)*vw,(.5-(m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13])/w*.5)*vh,w]};
const CLOUDS=[[-2.6,1.02,-1.2,150,1],[1.4,1.1,-2.4,190,2],[-.4,1.2,1.9,120,3],[2.6,.95,.7,140,4],[-1.8,1.15,2.6,100,5],[.6,1.3,-.6,110,6]];
const U3=(p,o)=>{for(const k in o){const l=U(p,k),v=o[k];if(k==='m')gl.uniformMatrix4fv(l,false,v);else if(typeof v==='number')gl.uniform1f(l,v);else if(v.length===2)gl.uniform2fv(l,v);else gl.uniform3fv(l,v)}};
function draw(){
 const d=Math.min(innerWidth>900?1.75:1.5,devicePixelRatio||1),r=cv.getBoundingClientRect();
 if(cv.width!==Math.round(r.width*d)||cv.height!==Math.round(r.height*d)){cv.width=Math.round(r.width*d);cv.height=Math.round(r.height*d);fx.width=cv.width;fx.height=cv.height}
 camera();const s=skyAt(T),pos=focus(),lamp=W(pos.p[0],pos.p[1],routeY(pos.p)+40),time=anim?now:0;
 gl.viewport(0,0,cv.width,cv.height);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.disable(gl.DEPTH_TEST);gl.disable(gl.BLEND);
 gl.useProgram(pS);U3(pS,{c1:s.c1,c2:s.c2,amb:s.amb,night:s.night,time,asp:vw/vh,moon:s.moon,yaw:yaw*1.2,orb:[s.orb[0]*(innerWidth>900?.78:1),s.orb[1]]});gl.bindVertexArray(quad.a);gl.drawArrays(gl.TRIANGLES,0,6);
 gl.enable(gl.DEPTH_TEST);gl.useProgram(pT);U3(pT,{m:MVP,grow,amb:s.amb,sun:s.sun,dir:s.dir,lamp,night:s.night,time});gl.bindVertexArray(terr.a);gl.drawArrays(gl.TRIANGLES,0,terr.n);
 gl.useProgram(pTr);U3(pTr,{m:MVP,grow:grow>=topY()?99:grow,time,amb:s.amb,sun:s.sun,dir:s.dir});gl.bindVertexArray(trees.a);gl.drawArraysInstanced(gl.TRIANGLES,0,trees.n,trees.count);
 gl.useProgram(pP);U3(pP,{m:MVP,amb:s.amb});gl.bindTexture(gl.TEXTURE_2D,tex);gl.bindVertexArray(plateQ.a);gl.drawArrays(gl.TRIANGLES,0,6);
 gl.useProgram(pR);
 const wd=(vw<600?6:9)*(camMode==='follow'?1.3:1)*(all?.75:1),shown=all?GROUPS.map((g,i)=>i):[cur];
 const paint=ghost=>shown.forEach((i,k)=>{U3(pR,{m:MVP,view:[vw,vh],wd,day,now:T,grow,time,ghost,mono:all?1:0,off:all?(k-(shown.length-1)/2)*wd*1.1:0,mc:rgb(GROUPS[i].color)});gl.bindVertexArray(routes[i].a);gl.drawArrays(gl.TRIANGLES,0,routes[i].n)});
 paint(1);gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);gl.disable(gl.DEPTH_TEST);paint(.4);
 /* drifting clouds */
 gl.enable(gl.DEPTH_TEST);gl.depthMask(false);gl.useProgram(pC);gl.bindVertexArray(cloudQ.a);
 for(const[x,y,z,w,seed]of CLOUDS){const xx=((x+time*.07*(1+seed%3*.3)+4.5)%9)-4.5,fade=Math.min(1,(4.5-Math.abs(xx))/1.2);
  U3(pC,{m:MVP,pos:[xx,y*topY(),z],view:[vw,vh],sz:[w*zoom*.8,w*zoom*.36],col:s.amb.map((a,i)=>Math.min(1,a*.6+.5+s.sun[i]*.2)),al:.5*fade*(camMode==='follow'?.35:1),seed});gl.drawArrays(gl.TRIANGLES,0,6)}
 gl.depthMask(true);
 placeTags(pos);drawFX(s,pos);
}
/* ---- 2D effects: flags, hikers, birds, fireflies, confetti ---- */
const fx=$('#fx'),fc=fx.getContext('2d');let confetti=[];
function flag(x,y,col,big,ph){const h=big?34:24;fc.strokeStyle='#4a3524';fc.lineWidth=2.5;fc.beginPath();fc.moveTo(x,y);fc.lineTo(x,y-h);fc.stroke();
 fc.fillStyle=col;fc.beginPath();fc.moveTo(x,y-h);for(let i=1;i<=4;i++)fc.lineTo(x+i*(big?6:4.5),y-h+Math.sin(ph-i)*2.2+i*.8);for(let i=4;i>=0;i--)fc.lineTo(x+i*(big?6:4.5),y-h+(big?15:11)+Math.sin(ph-i)*2.2-i*.7);fc.closePath();fc.fill();
 fc.fillStyle='#4a352455';fc.beginPath();fc.ellipse(x,y,6,2.5,0,0,7);fc.fill()}
/* a little hiker with cap and backpack */
function hiker(x,y,k,shirt,ph,walking,night,face){
 fc.save();fc.translate(x,y);fc.scale(k*face,k);const sw=walking?Math.sin(ph)*5:0,bob=walking?Math.abs(Math.cos(ph))*2:Math.sin(ph*.3)*.6;
 fc.fillStyle='#0003';fc.beginPath();fc.ellipse(0,1,9,3,0,0,7);fc.fill();fc.translate(0,-bob);fc.lineCap='round';
 fc.strokeStyle='#35465c';fc.lineWidth=4;fc.beginPath();fc.moveTo(-1,-11);fc.lineTo(-1-sw,0);fc.moveTo(2,-11);fc.lineTo(2+sw,0);fc.stroke();
 fc.fillStyle='#8a5a2b';fc.beginPath();fc.roundRect(-9,-25,8,13,3);fc.fill();
 fc.fillStyle=shirt;fc.beginPath();fc.roundRect(-4,-24,11,15,5);fc.fill();
 fc.strokeStyle='#7a5a3a';fc.lineWidth=1.6;fc.beginPath();fc.moveTo(6,-18);fc.lineTo(11-sw*.4,0);fc.stroke();
 fc.fillStyle='#f4c9a0';fc.beginPath();fc.arc(2,-30,6,0,7);fc.fill();
 fc.fillStyle=shirt;fc.beginPath();fc.arc(2,-31.5,6.2,Math.PI,0);fc.fill();fc.fillRect(4,-32.5,7,2.2);
 if(night>.4){const g=fc.createRadialGradient(9,-31,0,9,-31,22);g.addColorStop(0,'#fff3b0ee');g.addColorStop(1,'#fff3b000');fc.fillStyle=g;fc.beginPath();fc.arc(9,-31,22,0,7);fc.fill()}
 fc.restore();
}
const xy=(p)=>project(W(p[0],p[1],routeY(p)));
/* ALL mode: one hiker per group, each with its own shirt, hat and name tag */
const lum=c=>{const v=[1,3,5].map(i=>parseInt(c.slice(i,i+2),16)/255);return .2126*v[0]+.7152*v[1]+.0722*v[2]};
function drawGroups(s){
 const finish=GROUPS.map(g=>g.days[day].wp.at(-1));
 shared.forEach((w,i)=>{const q=xy([w.x,w.y,w.z]),end=i===0||finish.some(f=>Math.hypot(f.x-w.x,f.y-w.y)<60);flag(q[0],q[1],w.t<=T?(day?'#0aa0d8':'#ff6a2a'):'#f6f1dc',end,(anim?now:0)*5+i)});
 const size=(camMode==='follow'?1.9:1.3)*(vw<600?.85:1.1)*Math.sqrt(zoom),clusters=[];
 /* groups walking together overlap (nudged a little so both shirts show); their name tags sit side by side */
 GROUPS.map((g,i)=>{const p=posIn(g.days,day,T),P=g.days[day].pts,q=xy(p.p),a=xy(P[Math.min(P.length-1,p.i+4)]);return{g,i,p,q,face:a[0]>=q[0]-.5?1:-1}})
 .forEach(m=>{const c=clusters.find(c=>Math.hypot(c[0].q[0]-m.q[0],c[0].q[1]-m.q[1])<28*size);c?c.push(m):clusters.push([m])});
 clusters.sort((a,b)=>a[0].q[1]-b[0].q[1]).forEach(c=>{
  c.forEach((m,k)=>{m.x=m.q[0]+(k-(c.length-1)/2)*10*size;m.y=m.q[1];
   hiker(m.x,m.y,size,m.g.color,now*(playing?11:4)+m.i*2,playing&&m.p.state==='行進中',s.night,m.face);
   if(m.i%2){fc.fillStyle='#e9cf8a';fc.beginPath();fc.ellipse(m.x+2*size*m.face,m.y-34*size,11*size,3*size,0,0,7);fc.fill();fc.beginPath();fc.arc(m.x+2*size*m.face,m.y-35*size,5*size,Math.PI,0);fc.fill()}});
  fc.font='800 14px sans-serif';fc.textAlign='center';fc.textBaseline='middle';
  const ws2=c.map(m=>fc.measureText(m.g.name).width+16),total=ws2.reduce((a,v)=>a+v+3,-3),ty=Math.min(...c.map(m=>m.y))-46*size-22;
  let left=c.reduce((a,m)=>a+m.x,0)/c.length-total/2;
  c.forEach((m,k)=>{fc.fillStyle=m.g.color;fc.beginPath();fc.roundRect(left,ty-11,ws2[k],22,11);fc.fill();fc.strokeStyle='#fff';fc.lineWidth=2;fc.stroke();fc.fillStyle=lum(m.g.color)>.45?'#23402c':'#fff';fc.fillText(m.g.name,left+ws2[k]/2,ty+1);left+=ws2[k]+3});
 });
}
/* north indicator: a little wooden compass lying flat like the model, so it turns and tilts with the view */
function drawCompass(){
 const intro=1-Math.min(1,grow/topY()),ya=yaw-intro*1.4,pi=Math.min(1.5708,pitch+intro*.45),cy=Math.cos(ya),sy=Math.sin(ya),sp=Math.sin(pi);
 const wide=innerWidth>900,r=wide?40:28,ox=wide?vw-78:vw-42,oy=wide?vh-178:46;
 /* (east, north) on the ground -> screen */
 const P=(e,n,h=0)=>[ox+r*(e*cy-n*sy),oy-r*sp*(e*sy+n*cy)-h];
 const path=(pts,fill,stroke)=>{fc.beginPath();pts.forEach((p,i)=>i?fc.lineTo(...p):fc.moveTo(...p));fc.closePath();if(fill){fc.fillStyle=fill;fc.fill()}if(stroke){fc.strokeStyle=stroke;fc.lineWidth=1.5;fc.stroke()}};
 const ring=(k,h)=>Array.from({length:40},(_,i)=>{const a=i/40*Math.PI*2;return P(Math.cos(a)*k,Math.sin(a)*k,h)});
 fc.save();fc.lineJoin='round';
 path(ring(1,-6),'#7a5a36');path(ring(1,0),'#fbfaf0','#2f6b45');path(ring(.78,0),null,'#2f6b4555');
 for(let i=0;i<8;i++){const a=i*Math.PI/4;path([P(Math.cos(a)*.8,Math.sin(a)*.8),P(Math.cos(a)*.95,Math.sin(a)*.95)],null,'#2f6b4599')}
 path([P(-.17,0,3),P(0,-.66,3),P(.17,0,3)],'#8fa389');
 path([P(-.2,0,3),P(0,.82,3),P(0,0,3)],'#f07a35');path([P(0,0,3),P(0,.82,3),P(.2,0,3)],'#d65a1c');
 const n=P(0,1.42,3);fc.fillStyle='#2f6b45';fc.strokeStyle='#fff';fc.lineWidth=2;fc.beginPath();fc.arc(n[0],n[1],11,0,7);fc.fill();fc.stroke();
 fc.fillStyle='#fff';fc.font='800 13px sans-serif';fc.textAlign='center';fc.textBaseline='middle';fc.fillText('北',n[0],n[1]+1);
 fc.restore();
}
/* the point the camera and lamp follow: the group on screen, or the middle of all groups */
function focus(){if(!all)return posAt(day,T);const ps=GROUPS.map(g=>posIn(g.days,day,T).p),p=ps[0].map((v,k)=>ps.reduce((a,x)=>a+x[k],0)/ps.length);return{p,i:0}}
function drawFX(s,pos){
 const k=fx.width/vw,time=anim?now:0;fc.setTransform(k,0,0,k,0,0);fc.clearRect(0,0,vw,vh);
 drawCompass();
 const done=grow>=topY();
 if(done&&all)drawGroups(s);
 else if(done){
  const ws=D[day].wp;ws.forEach((w,i)=>{const q=project(W(w.x,w.y,routeY([w.x,w.y,w.z]))),reached=w.t<=T,big=i===0||i===ws.length-1;flag(q[0],q[1],reached?(day?'#0aa0d8':'#ff6a2a'):'#f6f1dc',big,time*5+i)});
  /* team of three, spaced along the trail */
  const P=D[day].pts,head=project(W(pos.p[0],pos.p[1],routeY(pos.p))),team=[head];let i=pos.i-1,prev=head,acc=0;const gap=camMode==='follow'?38:17;
  while(team.length<3&&i>=0){const q=project(W(P[i][0],P[i][1],routeY(P[i]))),l=Math.hypot(q[0]-prev[0],q[1]-prev[1]);acc+=l;if(acc>=gap){team.push(q);acc=0}prev=q;i--}
  while(team.length<3)team.push([head[0]-team.length*gap*.7,head[1]+team.length*3]);
  const ahead=project(W(P[Math.min(P.length-1,pos.i+4)][0],P[Math.min(P.length-1,pos.i+4)][1],routeY(P[Math.min(P.length-1,pos.i+4)]))),face=ahead[0]>=head[0]-.5?1:-1;
  const size=(camMode==='follow'?1.7:1)*(vw<600?.8:1.05)*Math.sqrt(zoom);
  team.map((q,n)=>[q,n]).sort((a,b)=>a[0][1]-b[0][1]).forEach(([q,n])=>hiker(q[0],q[1],size*(n?.88:1),['#e8432e','#f2b320','#2f86c9'][n],now*(playing?11:4)+n*2,playing,s.night,face));
  const pulse=(now*1.2)%1;fc.strokeStyle=`rgba(255,245,160,${1-pulse})`;fc.lineWidth=3;fc.beginPath();fc.ellipse(head[0],head[1],10+pulse*30,(10+pulse*30)*.45,0,0,7);fc.stroke();
 }
 if(anim&&s.night<.4){fc.strokeStyle='#35483fbb';fc.lineWidth=2;for(let n=0;n<7;n++){const x=((now*(26+n*3)+n*230)%(vw+200))-100,y=vh*.13+n%4*24+Math.sin(now*.7+n)*14,w=6+Math.sin(now*7+n*2)*4;fc.beginPath();fc.moveTo(x-9,y-w*.6);fc.quadraticCurveTo(x-4,y-3,x,y);fc.quadraticCurveTo(x+4,y-3,x+9,y-w*.6);fc.stroke()}}
 if(anim&&s.night>.5){for(let n=0;n<40;n++){const x=(Math.sin(n*91.7)*.5+.5)*vw+Math.sin(now*.6+n)*26,y=vh*.45+(Math.sin(n*47.3)*.5+.5)*vh*.45+Math.cos(now*.8+n*2)*16,a=Math.max(0,Math.sin(now*2.2+n*1.9))*s.night;fc.fillStyle=`rgba(230,255,140,${a*.9})`;fc.beginPath();fc.arc(x,y,2.2,0,7);fc.fill();fc.fillStyle=`rgba(230,255,140,${a*.2})`;fc.beginPath();fc.arc(x,y,7,0,7);fc.fill()}}
 confetti.forEach(c=>{fc.save();fc.translate(c.x,c.y);fc.rotate(c.r);fc.fillStyle=c.c;fc.fillRect(-4,-2,8,4);fc.restore()});
}
function stepFX(dt){confetti.forEach(c=>{c.x+=c.vx*dt;c.y+=c.vy*dt;c.vy+=420*dt;c.r+=c.vr*dt;c.life-=dt});confetti=confetti.filter(c=>c.life>0)}
let bt;
let news=[];
function arrive(w,group){const b=$('#banner'),ws=(group?group.days:D)[day].wp,last=w===ws[ws.length-1],ms=last?3200:group?2400:1500;
 /* in ALL mode several groups can arrive close together: keep each message for its own time */
 const at=performance.now();news=group?news.filter(m=>m.until>at):[];
 news.push({until:at+ms,text:`${last?'🎉 '+(group?group.name+' ':'')+'完成':'🚩 '+(group?group.name+' ':'')+'抵達'} ${w.n}・${w.z} m・${hm(w.t)}`});news=news.slice(-GROUPS.length);
 b.textContent=news.map(m=>m.text).join('\n');b.classList.toggle('multi',all);b.classList.add('show');clearTimeout(bt);bt=setTimeout(()=>b.classList.remove('show'),ms);
 if(!anim||!MVP)return;const q=project(W(w.x,w.y,routeY([w.x,w.y,w.z])));for(let i=0;i<(last?220:60);i++){const a=-Math.random()*Math.PI,v=80+Math.random()*(last?380:240);confetti.push({x:q[0],y:q[1]-20,vx:Math.cos(a)*v,vy:Math.sin(a)*v,r:Math.random()*6,vr:Math.random()*14-7,life:1.2+Math.random(),c:group&&i%2?group.color:['#ff6a2a','#f2b320','#2f86c9','#4aa35a','#e85a9b'][i%5]})}}
/* labels */
let tags=[];
/* ALL mode: every group's waypoints; points of different groups within 60 m share one flag */
let shared=[];
function sharedWps(){const out=[];
 GROUPS.forEach((g,i)=>g.days[day].wp.forEach(w=>{const c=out.find(c=>!c.has.has(i)&&Math.hypot(c.x-w.x,c.y-w.y)<(c.names.has(w.n)?150:60));
  if(c){c.has.add(i);c.own.add(w);c.names.add(w.n);c.t=Math.min(c.t,w.t)}else out.push({x:w.x,y:w.y,z:w.z,t:w.t,has:new Set([i]),own:new Set([w]),names:new Set([w.n])})}));
 out.forEach(c=>c.n=[...c.names].join('／'));
 /* same name at two different places (e.g. two finish lines): say whose it is */
 const twice=out.filter(c=>out.some(d=>d!==c&&d.n===c.n));twice.forEach(c=>c.n+=`（${[...c.has].map(i=>GROUPS[i].name).join('、')}）`);return out.sort((a,b)=>a.t-b.t);
}
function makeTags(){const box=$('#labels');box.innerHTML='';shared=all?sharedWps():[];tags=(all?shared:D[day].wp).map(w=>{const b=document.createElement('button');b.className='tag';b.innerHTML=`${w.n}<small>${w.z} m</small>`;b.onclick=()=>{setT(w.t);if(!all)arrive(w)};box.appendChild(b);return{el:b,w}})}
function placeTags(pos){
 /* only the next waypoint is labelled (one per group in ALL); flags stay for every point */
 const ahead=ws=>ws.find(w=>w.t>T),next=all?GROUPS.map(g=>ahead(g.days[day].wp)):[ahead(D[day].wp)];
 const used=[],major=['C','教官協助','E','H1','I3','L1'],heads=(all?GROUPS.map(g=>posIn(g.days,day,T).p):[pos.p]).map(xy),order=[0,tags.length-1,...tags.map((t,i)=>i).filter(i=>major.includes(tags[i].w.n)),...tags.map((t,i)=>i)],done=new Set(),wide=innerWidth>900;
 for(const i of order){if(done.has(i))continue;done.add(i);const t=tags[i],q=project(W(t.w.x,t.w.y,routeY([t.w.x,t.w.y,t.w.z]))),w=t.el.offsetWidth||80,low=heads.some(h=>Math.abs(h[0]-q[0])<70&&Math.abs(h[1]-q[1])<50),y=low?q[1]+44:q[1]-30;
  /* hikers standing here: put the label under their feet (.below) */
  const isNext=all?next.some(w=>t.w.own.has(w)):next.includes(t.w);
  /* a label that has appeared stays at least 2.5 seconds, even if the point is passed sooner */
  const at=performance.now(),linger=!isNext&&t.since&&at-t.since<2500;
  if(!showTags||grow<topY()||!(isNext||linger)){t.el.style.visibility='hidden';t.since=0;continue}
  if(!t.since)t.since=at;if(linger)dirty=true; /* keep drawing until it expires */
  /* the next point must stay readable: if it is off screen or behind a panel, pin it to the edge with an arrow */
  const half=w/2+8,x0=(wide?150:0)+half,x1=vw-half-(wide?320:0),y0=wide?150:96,y1=vh-(wide?150:140);
  const free=q[0]>=half&&q[0]<=(wide&&q[1]<470?x1:vw-half)&&q[1]>=(wide?60:40)&&q[1]<=vh-(wide?130:100);
  let x=q[0],ty=y,far=!free;
  if(far){x=Math.max(x0,Math.min(x1,q[0]));ty=Math.max(y0,Math.min(y1,y))}
  while(used.some(u=>Math.abs(u[0]-x)<(u[2]+w)/2+4&&Math.abs(u[1]-ty)<30))ty+=32;
  t.el.classList.toggle('far',far);t.el.classList.toggle('below',low&&!far);
  if(far)t.el.style.setProperty('--dir',Math.atan2(q[1]-ty,q[0]-x)+'rad');
  t.el.style.visibility='visible';t.el.style.left=x+'px';t.el.style.top=(far?ty+30:q[1]+ty-y)+'px';used.push([x,ty,w])}
}
/* ---- time ---- */
function drawMini(){
 const c=$('#mini').getContext('2d'),P=D[day].pts,w=700,h=220;c.clearRect(0,0,w,h);
 const x=m=>10+(m-300)/1080*(w-20),y=z=>h-24-(z-150)/1350*(h-40);
 c.fillStyle='#3f5a6f22';c.fillRect(x(300),0,x(390)-x(300),h-24);c.fillRect(x(1025),0,x(1380)-x(1025),h-24);
 const path=()=>{c.beginPath();P.forEach((p,i)=>i?c.lineTo(x(p[3]),y(p[2])):c.moveTo(x(p[3]),y(p[2])))};
 path();c.strokeStyle='#a9bda0';c.lineWidth=3;c.stroke();
 c.save();c.beginPath();c.rect(0,0,x(T),h);c.clip();path();c.strokeStyle=day?'#0b8fc4':'#e85a1e';c.lineWidth=6;c.stroke();c.restore();
 c.strokeStyle='#23402c';c.lineWidth=2;c.beginPath();c.moveTo(x(T),0);c.lineTo(x(T),h-24);c.stroke();
 c.fillStyle='#6d7f68';c.font='20px sans-serif';c.textAlign='center';for(let t=360;t<=1260;t+=180)c.fillText(hm(t),x(t),h-4);
 c.textAlign='left';c.fillText('1,400 m',12,y(1400)-6);
}
const dayOf=()=>all?{t0:Math.min(...GROUPS.map(g=>g.days[day].t0)),t1:Math.max(...GROUPS.map(g=>g.days[day].t1))}:D[day];
function setT(t){
 T=Math.max(300,Math.min(1380,t));
 if(all){const s=skyAt(T);$('#tl').value=T;$('#clock').textContent=hm(T);$('#sky').textContent=s.label;$('#where').textContent=`${DN[day]}・同一時刻各組位置`;
  $('#legend').innerHTML=GROUPS.map(g=>{const p=posIn(g.days,day,T),d=g.days[day];return`<div><i style="background:${g.color}"></i><b>${g.name}</b><span>${p.km.toFixed(2)} 公里</span><small>${p.state==='當日結束'?hm(d.t1)+' 已完成':p.state==='尚未出發'?hm(d.t0)+' 出發':'行進中・海拔 '+Math.round(p.p[2])+' 公尺'}</small></div>`}).join('');dirty=true;return}
 $('#legend').innerHTML='';
 const d=D[day],pos=posAt(day,T),[u,dn]=climb(d.pts,0,pos.i),s=skyAt(T);
 $('#tl').value=T;$('#clock').textContent=hm(T);$('#sky').textContent=s.label;
 const nx=d.wp.find(w=>w.t>T),pv=[...d.wp].reverse().find(w=>w.t<=T);
 $('#where').textContent=`${DN[day]}・${pos.state}`+(pos.state==='行進中'&&pv&&nx?`・${pv.n} → ${nx.n}`:'');
 const st=(l,v,unit)=>`<div><span>${l}</span><b>${v}</b><span>${unit}</span></div>`;
 $('#live').innerHTML=st('已走距離',pos.km.toFixed(2),'公里')+st('目前海拔',Math.round(pos.p[2]),'公尺')+st('累積爬升／下降',`${u}<small>／${dn}</small>`,'公尺')+
  st('出發後',(m=>Math.floor(m/60)+':'+String(Math.round(m%60)).padStart(2,'0'))(Math.max(0,Math.min(T,d.t1)-d.t0)),'小時:分')+st('附近時速',(pos.state==='行進中'?pos.p[4]:0).toFixed(1),'公里／時')+st('下一航點',nx?nx.n:'—',nx?hm(nx.t)+' 抵達':'&nbsp;');
 drawMini();dirty=true;
}
function setDay(n,t){day=n;$$('[data-day]').forEach(b=>b.classList.toggle('on',+b.dataset.day===n));makeTags();setT(t===undefined?dayOf().t0:t)}
function setPlay(p){playing=p;$('#play').textContent=p?'❚❚ 暫停':'▶ 出發'}

/* ---- long-form content ---- */
function segs(n){const d=D[n];return d.segs.map((s,k)=>{const i0=d.pts.findIndex(p=>p[3]>=s.t0),i1r=d.pts.findIndex(p=>p[3]>s.t1),i1=i1r<0?d.pts.length-1:i1r-1;const[u,dn]=climb(d.pts,Math.max(0,i0),Math.max(i0,i1));
 const min=Math.max(1,s.t1-s.t0);return{...s,u,dn,min,v:s.km/min*60,eq:(s.km+u/100)/min*60}})}
const jump=(n,t)=>`data-j="${n},${t}"`;
function content(){
 if(all)return contentAll();
 const tot=k=>D[0][k]+D[1][k];
 const n0=v=>Math.round(v).toLocaleString(),span=d=>d.t1-d.t0,hrs=m=>{m=Math.round(m);return `${Math.floor(m/60)}<small>時</small>${m%60}<small>分</small>`};
 const kpi=(label,val,unit,sub,c)=>`<div class="kpi"${c?` style="border-top-color:${c}"`:''}><span>${label}</span><b>${val}${unit?`<small>${unit}</small>`:''}</b>${sub?`<i>${sub}</i>`:''}</div>`;
 const both=(f,u='')=>`第一天 ${f(D[0])}${u}・第二天 ${f(D[1])}${u}`,top=Math.max(D[0].top,D[1].top);
 let h=`<h2>行程總覽</h2><p>兩天合計關鍵數字（停留時間與時速為推估值）。</p><div class="kpis">`+
  kpi('總距離',tot('km').toFixed(1),'公里',both(d=>d.km.toFixed(1)))+
  kpi('累積爬升',n0(tot('up')),'公尺',both(d=>n0(d.up)))+
  kpi('累積下降',n0(tot('dn')),'公尺',both(d=>n0(d.dn)))+
  kpi('最高海拔',n0(top),'公尺',D[0].top>=D[1].top?'出現在第一天':'出現在第二天')+
  kpi('在山上總時間',hrs(span(D[0])+span(D[1])),'','不含過夜')+
  kpi('平均時速',(tot('km')/(span(D[0])+span(D[1]))*60).toFixed(2),'km/h','含停留時間')+
  `</div><div class="cards" style="margin-top:14px">`;
 D.forEach((d,n)=>{const S=segs(n),far=S.reduce((a,b)=>a.km>b.km?a:b),up=S.reduce((a,b)=>a.u>b.u?a:b),dn=S.reduce((a,b)=>a.dn>b.dn?a:b),long=S.reduce((a,b)=>a.min>b.min?a:b);
  h+=`<div class="card"><h3 style="margin-top:0;color:${COL[n]}">${DN[n]}　${hm(d.t0)} – ${hm(d.t1)}</h3><div class="kpis">`+
  kpi('距離',d.km.toFixed(1),'公里','',COL[n])+kpi('爬升',n0(d.up),'公尺','',COL[n])+kpi('下降',n0(d.dn),'公尺','',COL[n])+
  kpi('最高海拔',n0(d.top),'公尺','',COL[n])+kpi('總時間',hrs(span(d)),'','',COL[n])+kpi('停留或極慢',hrs(d.rest),'','',COL[n])+`</div><dl>
  <dt>爬升最多</dt><dd>${up.a} → ${up.b}，${up.u} 公尺</dd><dt>下降最多</dt><dd>${dn.a} → ${dn.b}，${dn.dn} 公尺</dd><dt>最長路段</dt><dd>${far.a} → ${far.b}，${far.km} 公里</dd><dt>最花時間</dt><dd>${long.a} → ${long.b}，${dur(long.min)}</dd>${n?`<dt>17:05 後</dt><dd>還走了約 ${d.night.toFixed(1)} 公里</dd>`:''}</dl></div>`});
 h+='</div>';
 D.forEach((d,n)=>{const S=segs(n),mx=Math.max(...S.map(s=>s.v));
  h+=`<h2>${DN[n]}・分段紀錄</h2><div class="scroll"><table><thead><tr><th>路段</th><th>時間</th><th>花費</th><th>公里</th><th>爬升 m</th><th>下降 m</th><th>時速 km/h</th><th>含爬升換算</th></tr></thead><tbody>`+
  S.map(s=>`<tr ${jump(n,s.t0)}><td><b>${s.a} → ${s.b}</b></td><td>${hm(s.t0)}–${hm(s.t1)}</td><td>${dur(s.min)}</td><td>${s.km.toFixed(2)}</td><td>${s.u}</td><td>${s.dn}</td><td><span class="bar" style="width:${Math.max(3,s.v/mx*70)}px;background:${COL[n]}"></span>${s.v.toFixed(2)}</td><td>${s.eq.toFixed(2)}</td></tr>`).join('')+'</tbody></table></div><p class="note">點任一列，上方模型會跳到該路段起點。時速含休息時間。含爬升換算：每爬升 100 公尺多算 1 公里。</p>'});
 h+=`<h2>地形圖（10 公尺等高線）</h2><div class="row" style="justify-content:center"><button data-z="1">整張</button><button data-z="2">放大 2×</button><button data-z="3.5">放大 3.5×</button></div><div id="mapbox"><canvas id="map" width="3200" height="3200"></canvas></div><p class="note">細線每 10 公尺、中線每 50 公尺、粗線每 100 公尺（附海拔數字）。放大後可拖曳移動。橘色實線為第一天，藍色虛線為第二天。範圍約 6.2 × 6.2 公里。10 公尺等高線是由約 30 公尺解析度的高程資料內插而成，小地形不一定準確。</p>
 <h2>海拔剖面</h2>`+D.map((d,n)=>`<h3 style="color:${COL[n]}">${DN[n]}</h3><canvas class="fig" data-prof="${n}" width="2000" height="480"></canvas>`).join('')+
 `<h2>航點一覽</h2><div class="cards">`+D.map((d,n)=>`<div class="scroll"><h3>${DN[n]}</h3><table><thead><tr><th>航點</th><th>抵達</th><th>海拔 m</th><th>累積 km</th></tr></thead><tbody>${d.wp.map(w=>`<tr ${jump(n,w.t)}><td><b>${w.n}</b></td><td>${hm(w.t)}</td><td>${w.z}</td><td>${(w.d/1000).toFixed(2)}</td></tr>`).join('')}</tbody></table></div>`).join('')+'</div>';
 h+=`<h2>怎麼看這份紀錄</h2><ul><li>頁面最上方的按鈕可切換組別；ALL 分頁讓各組依同一時間一起前進。</li><li>拖曳 3D 模型可旋轉；電腦用滑鼠滾輪可放大縮小，縮到最小後再往下滾就會捲到下方內容。手機單指左右滑動旋轉、上下滑動捲頁；兩指開合可放大縮小，兩指一起移動可平移畫面，按「重設視角」復原。</li><li>「空拍環繞」自動繞行，「跟拍隊伍」鏡頭跟著走，「重播造山」重看地形長出來的動畫。</li><li>拖曳時間軸或按「播放」，實色線是走過的路段，白色淡線是還沒走到的部分。</li><li>天色、太陽與月亮依時刻示意變化（日出約 06:30、日落約 17:05），不代表當天實際天氣。</li></ul>
 <h2>資料來源與限制</h2><ul><li>路線、時間、高度：${GROUPS[cur].name}兩天的 GPX 紀錄。</li>${GROUPS[cur].notes.map(t=>`<li>${t}</li>`).join('')}<li>${METHOD}</li><li>停留時間由位置幾乎沒變動的時段推估。</li><li>地形：AWS Open Data 的 Terrain Tiles（Mapzen；此區主要來自美國 NASA／USGS 的 SRTM），取樣間距約 30 公尺。3D 模型為了看得清楚做過視覺處理：地形高度預設誇張 2 倍（按「地形誇張」按鈕可切換，含 1 倍實際比例）、地形切成階梯狀分層、路線略為抬高（GPS 高度低於地形層時貼到層面上）；10 公尺等高線是由約 30 公尺間距的資料內插而成。樹木、雲、隊伍人物與天色是裝飾動畫，不代表實際植被、天氣或人數。小溪溝、陡崖等細節會被抹平，<b>不可作為導航或登山安全判斷依據</b>。</li></ul>`;
 $('main').innerHTML=h;
}
const METHOD='各組以同一方法計算：距離忽略 5 公尺內的 GPS 抖動，高度變化超過 8 公尺才累計爬升與下降。GPS 有誤差、各組裝置不同，數字為估算值，不適合拿來精確比較組別。';
/* ALL tab: key figures only */
function contentAll(){
 const n0=v=>Math.round(v).toLocaleString(),hrs=m=>{m=Math.round(m);return `${Math.floor(m/60)}<small>時</small>${m%60}<small>分</small>`};
 const kpi=(label,val,unit,sub,c)=>`<div class="kpi" style="border-top-color:${c}"><span>${label}</span><b>${val}${unit?`<small>${unit}</small>`:''}</b>${sub?`<i>${sub}</i>`:''}</div>`;
 $('main').innerHTML='<h2>各組關鍵數字（兩天合計）</h2><div class="gcards">'+GROUPS.map(g=>{const[a,b]=g.days,c=g.color,both=f=>`第一天 ${f(a)}・第二天 ${f(b)}`,sum=k=>a[k]+b[k];
  return`<div class="card gcard"><h3><i style="background:${c}"></i>${g.name}</h3><div class="kpis">`+kpi('總距離',sum('km').toFixed(1),'公里',both(d=>d.km.toFixed(1)),c)+
   kpi('累積爬升',n0(sum('up')),'公尺',both(d=>n0(d.up)),c)+kpi('累積下降',n0(sum('dn')),'公尺',both(d=>n0(d.dn)),c)+kpi('最高海拔',n0(Math.max(a.top,b.top)),'公尺',both(d=>n0(d.top)),c)+
   kpi('在山上總時間',hrs(a.t1-a.t0+b.t1-b.t0),'','不含過夜',c)+kpi('第一天',`${hm(a.t0)}–${hm(a.t1)}`,'','出發到抵達',c)+kpi('第二天',`${hm(b.t0)}–${hm(b.t1)}`,'','出發到抵達',c)+'</div></div>'}).join('')+
  `</div><p class="note">${METHOD}不可作為導航或登山安全判斷依據。</p>`;
}
function drawMap(){
 const cvs=$('#map'),c=cvs.getContext('2d'),S=cvs.width,P=(x,y)=>[(x-CX+HALF)/(2*HALF)*S,S-(y-CY+HALF)/(2*HALF)*S];
 const R=600,img=c.createImageData(R,R);for(let j=0;j<R;j++)for(let i=0;i<R;i++){const x=CX-HALF+(i+.5)/R*2*HALF,y=CY+HALF-(j+.5)/R*2*HALF,h=hAt(x,y),sh=Math.max(.72,Math.min(1.14,1+((h-hAt(x+30,y-30))/130))),t=Math.max(0,Math.min(1,(h-BASE)/(HI-BASE))),k=(j*R+i)*4;
  const base=[[206,226,186],[228,232,188],[244,232,196],[250,246,232]],a=Math.min(2.999,t*3),b=a|0,f=a-b;for(let n=0;n<3;n++)img.data[k+n]=Math.min(255,(base[b][n]+(base[b+1][n]-base[b][n])*f)*sh);img.data[k+3]=255}
 const o=document.createElement('canvas');o.width=o.height=R;o.getContext('2d').putImageData(img,0,0);c.drawImage(o,0,0,S,S);
 /* marching triangles on a 2x refined grid: every 10 m */
 const F=M*2,row=j=>{const y=CY-HALF+2*HALF*j/F,a=[];for(let i=0;i<=F;i++){const x=CX-HALF+2*HALF*i/F;a.push([x,y,hAt(x,y)+.003])}return a};
 const paths=[new Path2D(),new Path2D(),new Path2D()],labels=[];let top=row(0);
 for(let j=0;j<F;j++){const next=row(j+1);for(let i=0;i<F;i++)for(const t of[[top[i],top[i+1],next[i+1]],[top[i],next[i+1],next[i]]]){
   const mn=Math.min(t[0][2],t[1][2],t[2][2]),mx=Math.max(t[0][2],t[1][2],t[2][2]);
   for(let L=Math.ceil(mn/10)*10;L<=mx;L+=10){const q=[];for(let k=0;k<3;k++){const a=t[k],b=t[(k+1)%3];if((a[2]>=L)!==(b[2]>=L)){const f=(L-a[2])/(b[2]-a[2]);q.push(P(a[0]+(b[0]-a[0])*f,a[1]+(b[1]-a[1])*f))}}
     if(q.length===2){const n=L%100===0?2:L%50===0?1:0;paths[n].moveTo(...q[0]);paths[n].lineTo(...q[1]);if(n===2&&labels.every(l=>Math.hypot(l[0]-q[0][0],l[1]-q[0][1])>330))labels.push([q[0][0],q[0][1],L,Math.atan2(q[1][1]-q[0][1],q[1][0]-q[0][0])])}}}top=next}
 c.lineCap='round';[['#9b774866',1],['#8a6232b0',2.2],['#6b431cee',4]].forEach(([col,w],n)=>{c.strokeStyle=col;c.lineWidth=w;c.stroke(paths[n])});
 c.font='700 26px sans-serif';c.textAlign='center';c.textBaseline='middle';
 labels.forEach(([x,y,L,a])=>{if(a>Math.PI/2)a-=Math.PI;if(a<-Math.PI/2)a+=Math.PI;c.save();c.translate(x,y);c.rotate(a);c.strokeStyle='#fdf9e8';c.lineWidth=8;c.strokeText(L,0,0);c.fillStyle='#5a3814';c.fillText(L,0,0);c.restore()});
 D.forEach((d,n)=>{for(const[col,w]of[['#fff',16],[n?'#0b8fc4':'#e85a1e',8]]){c.beginPath();d.pts.forEach((p,i)=>i?c.lineTo(...P(p[0],p[1])):c.moveTo(...P(p[0],p[1])));c.strokeStyle=col;c.lineWidth=w;c.lineJoin='round';c.setLineDash(n&&w<10?[26,16]:[]);c.stroke();c.setLineDash([])}});
 const used=[];c.font='800 40px sans-serif';c.textAlign='left';
 D.forEach((d,n)=>d.wp.forEach(w=>{const[x,y]=P(w.x,w.y);c.fillStyle=n?'#0b8fc4':'#e85a1e';c.beginPath();c.arc(x,y,13,0,7);c.fill();c.strokeStyle='#fff';c.lineWidth=5;c.stroke();
  const tw=c.measureText(w.n).width+18;for(const[dx,dy]of[[22,0],[-22-tw,0],[-tw/2,-42],[-tw/2,42],[22,-42],[-22-tw,42]]){const bx=x+dx,by=y+dy-24;if(used.some(u=>bx<u[0]+u[2]&&bx+tw>u[0]&&by<u[1]+48&&by+48>u[1]))continue;used.push([bx,by,tw]);c.fillStyle='#fffffff0';c.fillRect(bx,by,tw,48);c.fillStyle='#23402c';c.fillText(w.n,bx+9,by+25);break}}));
 c.fillStyle='#23402c';c.fillRect(100,S-90,500/(2*HALF)*S,14);c.fillText('500 公尺',100,S-130);c.textAlign='center';c.fillText('北',S-100,80);c.beginPath();c.moveTo(S-100,115);c.lineTo(S-130,210);c.lineTo(S-100,188);c.lineTo(S-70,210);c.fill();c.textAlign='left';
}
function drawProfiles(){$$('[data-prof]').forEach(cvs=>{const n=+cvs.dataset.prof,d=D[n],c=cvs.getContext('2d'),w=cvs.width,h=cvs.height,mk=Math.max(D[0].km,D[1].km)*1000,x=m=>100+m/mk*(w-140),y=z=>h-60-(z-150)/1400*(h-120);
 c.font='26px sans-serif';c.textAlign='center';c.fillStyle='#6d7f68';c.strokeStyle='#d8e0c9';c.lineWidth=2;
 for(const z of[500,1000,1500]){c.beginPath();c.moveTo(100,y(z));c.lineTo(w-40,y(z));c.stroke();c.fillText(z+' m',52,y(z)+8)}
 for(let k=0;k<=mk/1000;k+=1)c.fillText(k+' km',x(k*1000),h-20);
 c.beginPath();c.moveTo(x(0),h-60);d.pts.forEach(p=>c.lineTo(x(p[5]),y(p[2])));c.lineTo(x(d.pts.at(-1)[5]),h-60);c.fillStyle=COL[n]+'44';c.fill();
 c.beginPath();d.pts.forEach((p,i)=>i?c.lineTo(x(p[5]),y(p[2])):c.moveTo(x(p[5]),y(p[2])));c.strokeStyle=COL[n];c.lineWidth=5;c.stroke();
 let last=-99;d.wp.forEach(q=>{c.fillStyle='#23402c';c.beginPath();c.arc(x(q.d),y(q.z),7,0,7);c.fill();if(x(q.d)-last>70){c.fillText(q.n,x(q.d),y(q.z)-20);last=x(q.d)}})})}

/* ---- events ---- */
let visible=true,lastDraw=0;
function playIntro(){if(!anim){grow=topY();return}growT0=performance.now();grow=.001}
function tick(t){
 const dt=Math.min(.1,(t-lastDraw)/1000);lastDraw=t;now=t/1000;
 if(growT0>=0){const f=Math.min(1,(t-growT0)/3600);grow=Math.max(.001,topY()*(1-Math.pow(1-f,2.2)));if(f>=1){growT0=-1;grow=topY()+1}dirty=true}
 if(playing){const d=dayOf();if(T>=d.t1)setPlay(false);else{const a=T;setT(Math.min(d.t1,T+dt*24*speed));
  if(all)GROUPS.forEach(g=>g.days[day].wp.forEach(w=>{if(w.t>a&&w.t<=T)arrive(w,g)}));else d.wp.forEach(w=>{if(w.t>a&&w.t<=T)arrive(w)})}}
 const pos=focus();
 const goal=camMode==='follow'?W(pos.p[0],pos.p[1],routeY(pos.p)):[pan[0],topY()*.04,pan[1]];const k=Math.min(1,dt*3);for(let i=0;i<3;i++)if(Math.abs(goal[i]-target[i])>.001){target[i]+=(goal[i]-target[i])*k;dirty=true}
 if(camMode==='orbit'&&anim){yaw+=dt*.045}
 if(camMode==='follow'&&anim){yaw+=dt*.03}
 stepFX(dt);if((anim||dirty||confetti.length)&&visible){dirty=false;draw()}
}
const loop=t=>{tick(t);requestAnimationFrame(loop)};
const nav=$('#groups');
nav.innerHTML=GROUPS.map(g=>`<button data-g="${g.id}"><i style="background:${g.color}"></i>${g.name}</button>`).join('')+'<button data-g="all">ALL</button>';
function setGroup(key){
 all=key==='all';if(!all){cur=Math.max(0,GROUPS.findIndex(g=>g.id===key));D=GROUPS[cur].days}else D=GROUPS[0].days;
 document.body.classList.toggle('all',all);$$('[data-g]').forEach(b=>b.classList.toggle('on',b.dataset.g===(all?'all':GROUPS[cur].id)));
 $('#gname').textContent=all?'':GROUPS[cur].name;$('#gname').hidden=all;confetti=[];$('#banner').classList.remove('show');news=[];setPlay(false);
 content();if(!all){drawMap();drawProfiles();$$('[data-z]').forEach(b=>b.onclick=()=>{const box=$('#mapbox'),z=+b.dataset.z;$('#map').style.width=z*100+'%';box.scrollLeft=(box.scrollWidth-box.clientWidth)/2;box.scrollTop=(box.scrollHeight-box.clientHeight)/2;$$('[data-z]').forEach(x=>x.classList.toggle('on',x===b))})}
 setDay(0);
}
nav.onclick=e=>{const b=e.target.closest('[data-g]');if(!b)return;setGroup(b.dataset.g);try{history.replaceState(null,'','#'+b.dataset.g)}catch(e){}scrollTo({top:0})};
const startKey=['all',...HIKE.list].includes(location.hash.slice(1))?location.hash.slice(1):HIKE.list[0];
addEventListener('hashchange',()=>{const k=location.hash.slice(1);if(['all',...HIKE.list].includes(k))setGroup(k)});
if(gl){
 initGL();rebuild();initPlate();setGroup(startKey);grow=topY()+1;playIntro();requestAnimationFrame(loop);
 new IntersectionObserver(e=>{visible=e[0].isIntersecting;dirty=true}).observe($('#view'));
}else{$('#view').innerHTML='<p style="padding:30px">這個瀏覽器無法顯示 3D 模型，下方的地形圖與紀錄仍可閱讀。</p>';makeTags=()=>{};arrive=()=>{};setGroup(startKey)}
$('#tl').oninput=e=>{setPlay(false);setT(+e.target.value)};
$$('[data-day]').forEach(b=>b.onclick=()=>{setPlay(false);setDay(+b.dataset.day)});
$('#play').onclick=()=>{const d=dayOf();if(!playing&&(T>=d.t1||T<d.t0))setT(d.t0);setPlay(!playing);if(playing){growT0=-1;grow=topY()+1}};
$('#next').onclick=()=>{const w=D[day].wp.find(w=>w.t>T+.5);if(w){setT(w.t);arrive(w)}};
$('#prev').onclick=()=>{const w=[...D[day].wp].reverse().find(w=>w.t<T-.5);if(w)setT(w.t)};
$('#mini').onclick=e=>{const r=e.target.getBoundingClientRect();setT(Math.round(300+((e.clientX-r.left)/r.width*700-10)/680*1080))};
$('main').onclick=e=>{const r=e.target.closest('[data-j]');if(!r)return;const[n,t]=r.dataset.j.split(',').map(Number);setPlay(false);setDay(n,t);$('#hero').scrollIntoView({behavior:'smooth'})};
const redo=()=>{dirty=true};
$('#zi').onclick=()=>{zoom=Math.min(3.5,zoom*1.3);redo()};$('#zo').onclick=()=>{zoom=Math.max(.6,zoom/1.3);redo()};
const setMode3=m=>{camMode=m;$('#orbit').classList.toggle('on',m==='orbit');$('#follow').classList.toggle('on',m==='follow');redo()};
$('#orbit').onclick=()=>setMode3(camMode==='orbit'?'free':'orbit');$('#follow').onclick=()=>{setMode3(camMode==='follow'?'free':'follow');if(camMode==='follow'){zoom=1;pitch=.55;if(!playing)$('#play').click()}};
$('#intro').onclick=()=>{setMode3('orbit');playIntro();redo()};
$('#top').onclick=()=>{setMode3('free');pitch=1.5;yaw=0;redo()};$('#home').onclick=()=>{setMode3('free');pan[0]=pan[1]=0;pitch=.62;yaw=.55;zoom=1;redo()};
$('#anim').onclick=e=>{anim=!anim;e.target.classList.toggle('on',anim);confetti=[];growT0=-1;grow=topY()+1;redo()};
$('#spd').onclick=e=>{speed={1:2,2:4,4:1}[speed];e.target.textContent=`速度 ${speed}×`};
let md=null;$('main').addEventListener('pointerdown',e=>{if(e.pointerType==='mouse'&&e.target.closest('#mapbox')){md=[e.clientX,e.clientY];e.preventDefault()}});addEventListener('pointerup',()=>md=null);
addEventListener('pointermove',e=>{if(!md)return;const b=$('#mapbox');b.scrollLeft-=e.clientX-md[0];b.scrollTop-=e.clientY-md[1];md=[e.clientX,e.clientY]});
$('#step').onclick=e=>{step=step===50?100:50;e.target.textContent=`等高線 ${step} m`;rebuild();plateText();native?cv.requestPaint():drawPlate();redo()};
$('#ex').onclick=e=>{exag={2:3,3:1,1:1.5,1.5:2}[exag];e.target.textContent=exag===1?'地形 1 倍（實際比例）':`地形誇張 ${exag} 倍`;rebuild();growT0=-1;grow=topY()+1;redo()};
$('#lb').onclick=e=>{showTags=!showTags;e.target.classList.toggle('on',showTags);redo()};
/* one finger / mouse: rotate. two fingers: pinch to zoom, move together to pan */
const view=$('#view'),touches=new Map();let drag=null,pinch=null;
const two=()=>{const[a,b]=[...touches.values()];return{d:Math.hypot(a[0]-b[0],a[1]-b[1]),x:(a[0]+b[0])/2,y:(a[1]+b[1])/2}};
view.addEventListener('pointerdown',e=>{if(e.target.closest('#tools'))return;
 if(e.pointerType==='touch'){if(e.isPrimary)touches.clear();touches.set(e.pointerId,[e.clientX,e.clientY]);if(touches.size===2){drag=null;pinch=two();if(camMode==='orbit')setMode3('free')}if(touches.size>1)return}
 if(e.target!==cv)return;if(camMode==='orbit')setMode3('free');drag=[e.clientX,e.clientY];if(e.pointerType==='mouse')cv.setPointerCapture(e.pointerId)});
addEventListener('pointermove',e=>{
 if(touches.has(e.pointerId)){touches.set(e.pointerId,[e.clientX,e.clientY]);
  if(pinch&&touches.size>=2){const n=two();zoom=Math.max(.6,Math.min(3.5,zoom*n.d/Math.max(1,pinch.d)));
   if(camMode!=='follow'){const k=2*camDist*Math.tan(.31)/vh,dx=(n.x-pinch.x)*k,dy=(n.y-pinch.y)*k,cy=Math.cos(yaw),sy=Math.sin(yaw),lim=HALF/1000;
    pan[0]=Math.max(-lim,Math.min(lim,pan[0]-dx*cy+dy*sy));pan[1]=Math.max(-lim,Math.min(lim,pan[1]-dx*sy-dy*cy))}
   pinch=n;redo();return}}
 if(!drag)return;yaw+=(e.clientX-drag[0])*.007;if(e.pointerType==='mouse')pitch=Math.max(.25,Math.min(1.5,pitch+(e.clientY-drag[1])*.005));drag=[e.clientX,e.clientY];redo()});
const lift=e=>{touches.delete(e.pointerId);if(touches.size<2)pinch=null;drag=null};
addEventListener('pointerup',lift);addEventListener('pointercancel',lift);
/* stop the browser from zooming or scrolling the page during a two-finger gesture (incl. iOS Safari) */
view.addEventListener('touchmove',e=>{if(e.touches.length>1)e.preventDefault()},{passive:false});
for(const n of['gesturestart','gesturechange'])view.addEventListener(n,e=>e.preventDefault());
/* wheel over the 3D view zooms; once at the zoom limit (or after the page has scrolled) the page scrolls as usual */
view.addEventListener('wheel',e=>{if(e.target.closest('#tools'))return;const pinchPad=e.ctrlKey;if(!pinchPad&&scrollY>10)return;
 const dy=e.deltaY*(e.deltaMode===1?33:1),z=Math.max(.6,Math.min(3.5,zoom*Math.exp(-dy*(pinchPad?.01:.0016))));
 if(z===zoom){if(pinchPad)e.preventDefault();return}e.preventDefault();zoom=z;redo()},{passive:false});
addEventListener('resize',redo);

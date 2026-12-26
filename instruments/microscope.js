const targets=['mitchell','threshold','peaks','draw'],methods=['round','interval','adaptive','reference'],dirs=['nearest','down','up'];
const names=['Mitchell','Threshold','Two peaks','Drawing'];
const bits=data.bits,cols=data.cols,low=bits.filter(p=>p<=24),high=bits.filter(p=>p>=53);
const blue='#3675b7',red='#d24b2d',purple='#8255a2',ivory='#f5efd9',yellow='#daa532';
const defaultKnots=()=>Array.from({length:32},(_,i)=>128+Math.round(78*Math.sin(i*Math.PI/8)));
const validKnots=a=>Array.isArray(a)&&a.length===32&&a.every(x=>Number.isInteger(x)&&x>=0&&x<=256);
function config(q={}){
  const target=targets.indexOf(q.target),custom=target===3;
  return {target:Math.max(target,0),b:cols.some(c=>c.b===+q.b)?+q.b:9,
    p:(custom?low:bits).includes(+q.p)?+q.p:12,
    method:methods.includes(q.method)&&!(custom&&['interval','adaptive'].includes(q.method))?q.method:'round',
    quota:!custom&&q.quota==='fixed'?1:0,dir:Math.max(0,dirs.indexOf(q.dir)),
    knots:validKnots(q.knots)?q.knots.slice():defaultKnots()};
}
function encode(v){
  return {target:targets[v.target],b:v.b,p:v.p,method:v.method,quota:v.quota?'fixed':'free',dir:dirs[v.dir],knots:v.knots};
}
function parse(raw){try{return JSON.parse(raw)}catch{return null}}
const q=Object.fromEntries(param),live=config({...q,knots:parse(q.knots)});
let pin=q.pin?config(parse(q.pin)||{}):null;
let lock=choice('lock','free',['free','height','precision']);
let wide=!!arg('wide',0,0,1)||live.p>24&&live.p<53,closeUp=!!arg('zoom',0,0,1);
let path=(q.path||'').split(',').filter(Boolean).map(s=>s.split('.').map(Number))
  .filter(([b,p])=>cols.some(c=>c.b===b)&&(live.target===3?low:bits).includes(p)).slice(0,512);
let tracing=!!path.length,idx=arg('step',0,0,Math.max(0,path.length-1));
let focus=closeUp&&Number.isFinite(+q.fx)&&Number.isFinite(+q.fy)?
    {x:clamp(+q.fx,-535,535),y:clamp(+q.fy,-535,535)}:null;
let pan=null,fieldFrame,picked=null,base=null,pinWalk=null,storeKey='',samples,visible;
const state=()=>({...encode(live),knots:JSON.stringify(live.knots),lock,wide:+wide,zoom:+closeUp,
  ...(closeUp&&focus?{fx:focus.x.toFixed(3),fy:focus.y.toFixed(3)}:{}),
  pin:pin?JSON.stringify(encode(pin)):'',path:tracing?path.map(v=>v.join('.')).join(','):'',step:idx});
const colFor=v=>cols[(v.b-7)/2];
const validBits=()=>live.target===3?low:bits;
const jump=(b,p)=>{if(!closeUp||b!==live.b)focus=null;live.b=b;live.p=p};
function table(){
  const all=validBits();
  const key=[live.target,live.quota,live.method,live.dir,...live.knots].join('.');
  if(key!==storeKey){
    samples=cols.map(col=>{
      if(live.target===3)col.custom=drawn(col,live.knots,low,live.dir);
      return all.map((p,i)=>sample(col,i,live.target,live.quota,live.method,live.dir));
    });
    storeKey=key;
  }
  visible=live.target===3?low:wide?bits:live.p>=53?high:low;
}
function at(b,p){return samples[(b-7)/2][bits.indexOf(p)]}
function ok(a){return a.status==='ok'&&!a.plus&&!a.minus}
function color(a){
  if(a.status!=='ok')return yellow;
  return a.plus?a.minus?purple:red:a.minus?blue:ivory;
}
function field(){
  const {c,w,h}=surface($('field')),left=28,top=7,dx=(w-left-6)/cols.length,dy=(h-34)/visible.length;
  const X=b=>left+dx*((b-7)/2+.5),Y=p=>top+dy*(visible.length-.5-visible.indexOf(p));
  fieldFrame={left,top,dx,dy};
  c.font='11px system-ui';
  for(const p of visible){
    const y=Y(p);
    c.fillStyle=p===live.p?ink:muted;c.textAlign='right';
    if(dy>=12||visible.indexOf(p)%2===0||p===live.p)c.fillText(p,left-6,y);
    for(const col of cols){
      const x=X(col.b),a=at(col.b,p);
      c.fillStyle=color(a);
      if(a.status==='ok'&&!ok(a))c.globalAlpha=.62+.38*Math.min(1,Math.log2((a.plus+a.minus)/16+1)/10);
      c.fillRect(x-dx/2+.5,y-dy/2+.5,dx-1,dy-1);c.globalAlpha=1;
      if(a.status==='reference'){c.textAlign='center';c.fillStyle=ink;c.fillText('×',x,y)}
    }
  }
  c.textAlign='center';
  for(const col of cols){
    c.fillStyle=col.b===live.b?ink:muted;
    const label=live.quota?(col.n/1000).toFixed(dx<42?0:1)+'k':col.b;
    c.fillText(label,X(col.b),h-13);
  }
  if(tracing){
    for(let i=0;i<path.length;i++){
      const [b,p]=path[i];if(!visible.includes(p))continue;
      if(i&&visible.includes(path[i-1][1]))line(c,X(path[i-1][0]),Y(path[i-1][1]),X(b),Y(p),ink,1.35);
      disc(c,X(b),Y(p),2.3,ink);
    }
  }
  if(pin&&visible.includes(pin.p)&&live.target===pin.target&&pin.method===live.method&&pin.dir===live.dir&&pin.quota===live.quota&&
     (live.target!==3||String(live.knots)===String(pin.knots))){
    disc(c,X(pin.b),Y(pin.p),4,ink);
  }
  const x=X(live.b),y=Y(live.p);
  line(c,left,y,w-6,y,'#23253366');line(c,x,top,x,h-27,'#23253366');
  c.lineWidth=2;c.strokeStyle=ink;c.strokeRect(x-dx/2,y-dy/2,dx,dy);
  disc(c,x,y,3.2,ink);disc(c,x,y,1.6,paper);
}
function fieldCell(x,y){
  const {left,top,dx,dy}=fieldFrame;
  return [cols[clamp(Math.floor((x-left)/dx),0,cols.length-1)].b,visible[clamp(visible.length-1-Math.floor((y-top)/dy),0,visible.length-1)]];
}
function pathInfo(){
  $('trace').hidden=!tracing;
  if(!tracing)return;
  const {c,w,h}=surface($('pathline')),dx=w/path.length;
  $('travel').max=Math.max(0,path.length-1);$('travel').value=idx;
  $('distance').textContent=(idx+1)+' / '+path.length;
  for(let i=0;i<path.length;i++){
    const a=at(...path[i]),mag=a.status==='ok'?Math.log2(1+a.plus+a.minus)*2.6:44;
    c.fillStyle=ok(a)?'#d7d1bf':color(a);
    c.fillRect(i*dx+1,h-4-mag,Math.max(.8,dx-2),mag+3);
  }
  line(c,dx*(idx+.5),1,dx*(idx+.5),h,ink,2);
}
function buildPin(){
  pinWalk=null;
  if(!pin)return;
  const col=colFor(pin);
  if(pin.target===3)col.custom=drawn(col,pin.knots,low,pin.dir);
  const a=sample(col,bits.indexOf(pin.p),pin.target,pin.quota,pin.method,pin.dir);
  if(a.active)pinWalk=construct(col,a.active);else pin=null;
  storeKey='';
}
function inspect(){
  const a=at(live.b,live.p),col=colFor(live);
  picked=a.active?construct(col,a.active):null;
  base=pinWalk&&picked?pinWalk:a.ref?construct(col,new Set(a.ref)):null;
  $('compare').disabled=!picked&&!pin;
  $('compare').textContent=pin?'Unpin':'Pin walk';
  pressed('compare',pin);
  $('place').textContent='b '+col.b+'   ·   '+live.p+' bits   ·   '+(picked?picked.route.length.toLocaleString('en-US')+' rooms':a.status==='reference'?'No reference':'Unresolved');
  let change,against;
  if(picked){
    const [gain,loss]=pin?difference(picked,base):[a.plus,a.minus];
    change=gain||loss?'+'+gain+'  −'+loss:'Same rooms';
    against=pin?'vs '+names[pin.target]+' b'+pin.b+' / '+pin.p+' bits · '+(pin.method==='round'?dirs[pin.dir]:pin.method)+(pin.quota?' · fixed':''):'vs '+base.route.length+' '+(a.cert?'certified':'exact');
    if(a.last)against+=' · certified at '+a.last;
  }else{
    change=base?'Reference only':'No certified walk';
    against=base?base.route.length+' rooms':'';
  }
  $('changes').textContent=change;$('against').textContent=against;
  $('baseline').textContent=pin&&picked?'┅ Pinned':'┅ Reference';
  $('zoom').disabled=!base;
  const z=blocks(col);
  const shadow=a.flips?.[0]||a.blocker;
  const z0=z[shadow];
  if(!focus)focus=z0&&!pin?{x:z0.u,y:z0.v}:{x:0,y:0};
  drawDisk();strip();audit(a,z);
}
let diskFrame;
// At subpixel scale, a single room raster avoids hundreds of thousands
// of tiny canvas commands. Keep the numerical grid and the field untouched.
const raster=document.createElement('canvas');
function denseDisk(c,X,Y,s,max,marks){
  const n=2*max+1;
  if(raster.width!==n)raster.width=raster.height=n;
  const ctx=raster.getContext('2d'),bitmap=ctx.createImageData(n,n),pixels=bitmap.data;
  let k=0;
  for(let y=max;y>=-max;y--)for(let x=-max;x<=max;x++,k+=4){
    const i=picked&&picked.visit(x,y),j=base.visit(x,y);
    if(!i&&!j)continue;
    const rgb=!picked?0xd7d4cc:!i?0x3675b7:!j?0xd24b2d:0x629d93;
    pixels[k]=rgb>>16;pixels[k+1]=rgb>>8&255;pixels[k+2]=rgb&255;pixels[k+3]=255;
    if(picked&&(!i||!j)&&!marks.length)marks.push([X(x+.5),Y(y),i?red:blue]);
  }
  ctx.putImageData(bitmap,0,0);
  c.drawImage(raster,X(-max),Y(max+.5),n*s,n*s);
}
function drawDisk(){
  const {c,w,h}=surface($('disk'));
  pressed('zoom',closeUp);$('zoom').textContent=closeUp?'Fit disk':'Magnify';
  if(!base)return;
  const R=Math.max(base.R,picked?.R||0),s=(Math.min(w,h)-18)/(closeUp?Math.max(live.b*2.3,22):2*R);
  const X=x=>w/2+(x-(closeUp?focus.x:0))*s,Y=y=>h/2-(y-(closeUp?focus.y:0))*s;
  diskFrame={s,w,h,R};
  $('disk').style.cursor=closeUp?'grab':'zoom-in';
  disc(c,X(0),Y(0),R*s,'#fffefb');
  // Only paint within the viewport, also at large magnification.
  const max=Math.ceil(R)+1;
  const start=(u,span)=>Math.max(-max,Math.floor((closeUp?u:0)-span/(2*s)-2));
  const end=(u,span)=>Math.min(max,Math.ceil((closeUp?u:0)+span/(2*s)+2));
  const lx=start(focus.x,w),rx=end(focus.x,w),ly=start(focus.y,h),ry=end(focus.y,h);
  const room=s>4?s*.87:s+.18;
  const marks=[],passages=[];
  if(s<1.6)denseDisk(c,X,Y,s,max,marks);
  else for(let y=ly;y<=ry;y++)for(let x=lx;x<=rx;x++){
    const i=picked?.visit(x,y)||0,j=base.visit(x,y);
    if(!i&&!j)continue;
    const mid=X(x+.5),v=Y(y);
    c.fillStyle=!picked?'#d7d4cc':!i?blue:!j?red:closeUp?'#b6dcd3':'#629d93';
    c.fillRect(mid-room/2,v-room/2,room,room);
    if(picked&&(!i||!j)&&marks.length<32)marks.push([mid,v,c.fillStyle]);
    if(s>4&&i){
      const next=picked.route[i];
      if(next!==undefined)passages.push([mid,v,X(next%picked.S-picked.S/2+.5),Y(Math.floor(next/picked.S)-picked.S/2)]);
    }
  }
  for(const segment of passages)line(c,...segment,ink,Math.max(.9,s*.12));
  if(!closeUp&&marks.length){
    const [x,y,color]=marks[0];
    disc(c,x,y,Math.max(6,s*3),paper,false,3);disc(c,x,y,Math.max(6,s*3),color,false,1.8);
  }
  for(const walk of [base,picked]){
    if(!walk)continue;
    const dashed=walk===base&&picked&&walk.R!==picked.R;
    if(dashed)c.setLineDash([4,3]);
    disc(c,X(0),Y(0),walk.R*s,dashed?purple:ink,false,1.25);c.setLineDash([]);
    const b=walk.col.b;
    for(const sign of [-1,1]){
      c.save();c.translate(X(sign*(b*b+5)),Y(sign*(b-.5)));c.rotate(Math.PI/4);c.fillStyle=ink;c.fillRect(-3,-3,6,6);c.restore();
    }
  }
}
function targetAt(t){
  if(live.target===0){
    const m=1/Math.LN2-1;
    return (Math.log2(1+t)-t)/(Math.log2(1+m)-m);
  }
  if(live.target===1)return 52/11833-2**-80;
  if(live.target===2)return Math.cos(t*2*Math.PI)**2;
  const a=t*Math.PI*2,[n,d]=spline(live.knots,Math.cos(a),Math.sin(a));return n/d;
}
function strip(){
  const {c,w,h}=surface($('strip')),n=512,dx=w/n,band=47,bottom=h-17,span=bottom-band-13;
  const curves=[[],[],[]];
  let error=0,otherError=0;
  c.fillStyle='#eae6da';c.fillRect(0,4,w,band);
  for(let j=0;j<=4;j++){
    const x=w*j/4;
    line(c,x,4,x,bottom,'#d6d3ca');
    c.fillStyle=muted;c.textAlign=j===0?'left':j===4?'right':'center';
    c.fillText(['0','¼','½','¾','1 turn'][j],x,h-6);
  }
  for(let j=0;j<n;j++){
    const t=(j+.5)/n,g=targetAt(t);
    curves[2].push(g);
    if(!base)continue;
    const paint=(a,b)=>{c.fillStyle=picked?teal:'#aaa69c';c.fillRect(j*dx,4+a*band,dx+.12,(b-a)*band)};
    curves[0].push(rayBands(base,t,picked?null:paint));
    otherError+=(curves[0].at(-1)-g)**2;
    if(picked){
      const v=rayBands(picked,t,paint);
      curves[1].push(v);error+=(v-g)**2;
    }
  }
  line(c,0,bottom,w,bottom,'#cfccbf');
  for(const i of [1,0,2]){
    c.beginPath();c.strokeStyle=[purple,teal,coral][i];c.lineWidth=[1.25,1.35,2.2][i];
    c.setLineDash(i===0?[4,4]:[]);
    curves[i].forEach((v,j)=>c.lineTo((j+.5)*dx,bottom-span*v));c.stroke();
  }
  if(live.target===3){
    for(let k=0;k<32;k++){
      const q=k/8,i=Math.floor(q),v=q-i;
      const t=(i+Math.atan2(v,1-v)*2/Math.PI)/4;
      disc(c,w*t,bottom-span*live.knots[k]/256,k===+$('knot').value?4.2:2.5,k===+$('knot').value?ink:coral);
    }
  }
  $('rms').textContent=picked?'Sampled RMS '+Math.sqrt(error/n).toFixed(4)+(pin?' · pin '+Math.sqrt(otherError/n).toFixed(4):''):'';
}
function audit(a,z){
  const col=colFor(live),samplesHere=samples[(live.b-7)/2];
  const first=samplesHere.findIndex(ok),last=samplesHere.findLastIndex(x=>!ok(x))+1;
  const text=i=>i<0||i>=samplesHere.length?'none':bits[i]+' bits';
  $('first').textContent='First agreement in this sample — '+text(first)+'. Agreement through the remaining sample — '+text(last)+'.';
  $('facts').textContent='R² = '+col.r4+'/4 · '+(z.length-1)+' blocks · '+(live.quota?col.n+' prescribed rooms':'grow at margin ≥ 0')+
    ' · '+(a.status==='reference'?'no certificate':a.cert?'reference certified at '+a.cert+' bits':'rational reference');
  let detail='';
  if(a.status==='budget')detail=a.blocker>0?'First unresolved sign at block '+a.blocker+'.':'The cutoff or score could not be certified.';
  else if(a.status==='reference')detail='No comparison assigned.';
  else if(a.flips.length){
    const k=a.flips[0],v=z[k];
    detail='First changed block in slab order is '+k+' at (j, x) = ('+v.j+', '+v.x+'). Its ray is ('+v.u+', '+v.v+'), depth '+v.d+'/'+col.r4+'. Reference '+(a.active.has(k)?'short':'tall')+', trial '+(a.active.has(k)?'tall':'short')+'. ';
    if(live.target===1)detail+='Target 52/11833 − 2⁻⁸⁰. ';
    if(live.target===3)detail+='Exact target and depth are '+a.scores[0]+'. They round to the same value.';
    else detail+='Rounded margin '+a.scores[0].replace('//','/')+'. ';
    if(live.quota)detail+='Exchanged with block '+a.flips.find(j=>a.active.has(j)!==a.active.has(k))+' at margin '+a.scores[1].replace('//','/')+'.';
  }else detail='All block choices match the local reference.';
  if(live.method==='adaptive'){
    const steps=[live.p];
    while(steps.at(-1)<(a.last||96))steps.push(Math.min(96,steps.at(-1)*2));
    detail+=' Rebuilt at '+steps.join(' → ')+' bits.';
  }
  if(live.target===1&&col.b===7&&!live.quota){
    detail+=' The two nearest blocks both have exact margin −2⁻⁸⁰. Nearest rounding separates the two operands at 71 bits, merges them at 72, then separates them for every p ≥ 73.';
  }
  $('decision').textContent=detail;
}
function render(){
  table();
  const custom=live.target===3;
  $('target').value=targets[live.target];$('method').value=live.method;
  $('method').options[1].disabled=custom;$('method').options[2].disabled=custom;
  $('direction').value=dirs[live.dir];$('direction').hidden=live.method!=='round';
  $('quota').hidden=custom;$('quota').value=live.quota?'fixed':'free';
  $('horizontal').textContent=live.quota?'Rooms →':'Height →';
  $('decrease').disabled=live.p===visible[0];$('increase').disabled=live.p===visible.at(-1);
  $('strip').classList.toggle('drag',custom);
  $('drawing').hidden=!custom;$('value').value=live.knots[+$('knot').value];
  $('range').hidden=custom;$('range').textContent=wide?'Detail':'All bits';
  $('range').disabled=tracing;
  for(const name of ['free','height','precision'])pressed(name,lock===name);
  pressed('path',tracing);
  field();pathInfo();inspect();
}
const soon=paintSoon(render);
function stopTrace(){tracing=false;path=[];idx=0}
function select(b,p){
  jump(lock==='height'?live.b:b,lock==='precision'?live.p:p);
  if(tracing&&$('route').value==='hand'&&path.length<512){
    const prev=path.at(-1),i=bits.indexOf(live.p);
    if(!prev)path.push([live.b,live.p]);
    else{
      const j=bits.indexOf(prev[1]),dx=(live.b-prev[0])/2,dy=i-j,n=Math.max(Math.abs(dx),Math.abs(dy));
      for(let k=1;k<=n&&path.length<512;k++)path.push([prev[0]+2*Math.round(dx*k/n),bits[j+Math.round(dy*k/n)]]);
    }
    idx=path.length-1;
  }
  soon();
}
function goPath(i){
  if(!path.length)return;
  idx=clamp(i,0,path.length-1);jump(...path[idx]);soon();
}
function preset(route){
  path=[];idx=0;lock='free';
  const n=visible.length;
  if(route==='up')path=visible.map(p=>[live.b,p]);
  if(route==='across')path=cols.map(c=>[c.b,live.p]);
  if(route==='together'||route==='stair')cols.forEach((c,i)=>{
    const p=visible[Math.round(i*(n-1)/(cols.length-1))];
    if(i&&route==='stair')path.push([c.b,path.at(-1)[1]]);
    path.push([c.b,p]);
  });
  if(!path.length)path.push([live.b,live.p]);
  goPath(0);
}
$('target').onchange=e=>{
  stopTrace();live.target=targets.indexOf(e.target.value);
  if(live.target===3){live.method='round';live.quota=0;live.p=Math.min(24,live.p)}
  focus=null;wide=false;if(live.p>24&&live.p<53)wide=true;
  render();
};
$('method').onchange=e=>{live.method=e.target.value;focus=null;render()};
$('quota').onchange=e=>{live.quota=Number(e.target.value==='fixed');focus=null;render()};
$('direction').onchange=e=>{live.dir=dirs.indexOf(e.target.value);focus=null;render()};
function example(t,b,p){
  stopTrace();pin=pinWalk=null;wide=closeUp=false;lock='free';
  Object.assign(live,{target:t,method:'round',quota:0,dir:0});
  jump(b,p);render();$('audit').open=true;
}
$('ghost').onclick=()=>example(1,7,53);
$('return').onclick=()=>example(0,9,11);
$('twins').onclick=()=>{
  stopTrace();wide=closeUp=false;lock='free';
  Object.assign(live,{target:0,method:'round',quota:1,dir:2});
  jump(7,7);pin=config({...encode(live),dir:'down'});buildPin();render();
  $('options').scrollIntoView({block:'start'});
};
$('range').onclick=()=>{
  wide=!wide;if(!wide&&live.p>24&&live.p<53)live.p=24;render();
};
function tune(d){
  stopTrace();jump(live.b,visible[visible.indexOf(live.p)+d]);render();
}
$('decrease').onclick=()=>tune(-1);$('increase').onclick=()=>tune(1);
$('compare').onclick=()=>{pin=pin?null:config(encode(live));buildPin();focus=null;render()};
for(const name of ['height','precision','free'])$(name).onclick=()=>{lock=name;stopTrace();render()};
$('path').onclick=()=>{
  if(tracing){stopTrace();render()}
  else{tracing=true;$('route').value='hand';preset('hand');render()}
};
$('route').onchange=e=>preset(e.target.value);
$('prev').onclick=()=>goPath(idx-1);$('next').onclick=()=>goPath(idx+1);
$('travel').oninput=e=>goPath(+e.target.value);
drag($('field'),(x,y)=>{
  if(tracing){path=[];$('route').value='hand'}
  select(...fieldCell(x,y));
},(x,y)=>select(...fieldCell(x,y)));
window.addEventListener('keydown',e=>{
  if($('notes').open||/INPUT|SELECT/.test(e.target.tagName))return;
  const d={ArrowLeft:[-2,0],ArrowRight:[2,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[e.key];
  if(!d)return;
  e.preventDefault();
  if(tracing&&$('route').value!=='hand'){goPath(idx+d[0]/2+d[1]);return}
  select(clamp(live.b+d[0],7,23),visible[clamp(visible.indexOf(live.p)+d[1],0,visible.length-1)]);
});
$('zoom').onclick=()=>{closeUp=!closeUp;focus=null;render()};
drag($('disk'),(x,y)=>{
  if(!base)return;
  pan={x,y,u:focus.x,v:focus.y,moved:false};
},(x,y)=>{
  if(!pan||!closeUp)return;
  const {R,s}=diskFrame;
  pan.moved=true;focus={x:clamp(pan.u-(x-pan.x)/s,-R,R),y:clamp(pan.v+(y-pan.y)/s,-R,R)};
  drawDisk();
},()=>{
  if(!pan)return;
  if(!pan.moved){
    const {w,h,s}=diskFrame;
    focus={x:(pan.x-w/2)/s,y:(h/2-pan.y)/s};
    closeUp=!closeUp;drawDisk();
  }
  pan=null;
});
let lastKnot;
function traceKnot(x,y){
  if(live.target!==3)return;
  const el=$('strip'),a=2*Math.PI*clamp(x/el.clientWidth,0,1);
  const k=Math.round(32*diamond(Math.cos(a),Math.sin(a)));
  const v=clamp(Math.round((el.clientHeight-17-y)*256/(el.clientHeight-77)),0,256);
  if(lastKnot){
    const [j,z]=lastKnot,delta=k-j;
    for(let i=1;i<Math.abs(delta);i++)live.knots[(j+i*Math.sign(delta))%32]=Math.round(z+(v-z)*i/Math.abs(delta));
  }
  live.knots[k%32]=v;lastKnot=[k,v];$('knot').value=k%32;soon();
}
drag($('strip'),traceKnot,traceKnot,()=>lastKnot=null);
$('knot').onchange=e=>{e.target.value=clamp(Math.round(+e.target.value),0,31);render()};
$('value').oninput=e=>{live.knots[+$('knot').value]=+e.target.value;soon()};
$('reset').onclick=()=>{live.knots.fill(128);render()};
buildPin();render();window.addEventListener('resize',soon);

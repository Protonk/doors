const screenCanvas=document.querySelector('canvas'),ctx=screenCanvas.getContext('2d',{alpha:false});
const cloth=document.createElement('canvas'),ink=cloth.getContext('2d',{alpha:false});
const curves=document.createElement('canvas'),pen=curves.getContext('2d',{alpha:false});
const reduced=matchMedia('(prefers-reduced-motion: reduce)');
const knots=turns.map(t=>wave(t,0));
let walk=walkAt(knots),width,height,portrait,map,light,dark,frame;
let extent,chart,pigment,measured,target;
let phase=.06,clock=0,last=0,buildTime=-1,drift=.009,velocity=0,rest=0;
let request=0,held=false,dirty=true;
const active=new Map(),lights=Array.from({length:5},(_,i)=>({
  index:(.078+i*.203)*walk.route.length,dir:1,speed:33+3*i,age:null
}));
let sparks=[],falling=[];
const colors=[
  [79,52,167],[135,68,192],[224,65,139],[252,86,92],[255,148,65],[255,213,104],
  [67,224,196],[19,193,201],[26,145,207],[69,98,214],[137,82,206],[235,82,152]
];
function pack(r,g,b){
  return (255<<24)|(clamp(b,0,255)<<16)|(clamp(g,0,255)<<8)|clamp(r,0,255);
}
// The chart never changes, only its cut and the set of occupied squares.
// Cache the inverse map once per viewport, including the pigment of each room.
function resize(){
  const w=innerWidth,h=innerHeight;
  const d=Math.min(2,devicePixelRatio||1,Math.sqrt(2350000/(w*h)));
  portrait=h>w;
  screenCanvas.width=Math.round(w*d);screenCanvas.height=Math.round(h*d);
  width=cloth.width=portrait?screenCanvas.height:screenCanvas.width;
  extent=portrait?screenCanvas.width:screenCanvas.height;
  chart=layout(extent);
  height=cloth.height=chart.strip;
  curves.width=width;curves.height=extent-height;
  measured=new Float64Array(width);target=new Float64Array(width);
  pigment=pen.createImageData(width,curves.height);
  const size=width*height,S=walk.S,o=S/2*(S+1);
  frame=ink.createImageData(width,height);
  map=new Uint16Array(size);light=new Uint32Array(size);dark=new Uint32Array(size);
  const us=new Float32Array(width),vs=new Float32Array(width);
  for(let i=0;i<width;i++){
    const a=tau*(i+.5)/width;
    us[i]=Math.cos(a);vs[i]=Math.sin(a);
  }
  let seed=57;
  for(let j=0,n=0;j<height;j++){
    const h=(j+.5)/height,r=walk.R*Math.sqrt(h);
    for(let i=0;i<width;i++,n++){
      const u=us[i]*r,v=vs[i]*r,x=Math.floor(u),y=Math.floor(v+.5);
      map[n]=o+x+S*y;
      const fx=u-x,fy=v-y+.5;
      const edge=Math.min(fx,1-fx,fy,1-fy);
      const slab=(v+.5)/data.b,k=Math.floor(slab),f=slab-k;
      const color=slabColor(y);
      seed=(Math.imul(1664525,seed)+1013904223)>>>0;
      const grain=seed/4294967296-.5;
      const shine=clamp(1-f*4)**2;
      const room=.98+.06*Math.sin(47*x+163*y);
      const shade=(.70+.33*(1-f)+.085*us[i])*room*(.75+.25*clamp(edge*26));
      const l=shine*64+grain*8;
      light[n]=pack(color[0]*shade+l,color[1]*shade+l,color[2]*shade+l);
      const deep=grain*4+(1-h)*9;
      dark[n]=pack(5+deep*.5,9+deep,27+deep*1.6);
    }
  }
  weave(true);render();wake();
}
function weave(force=false){
  dirty=false;
  const next=walkAt(knots,walk);
  // A change in the target need not cross a single block threshold.
  drawCurves(next,force||next!==walk);
  if(next===walk&&!force)return;
  if(next!==walk){
    for(const p of lights)p.index=transport(p.index,walk,next);
    walk=next;
  }
  const pixel=new Uint32Array(frame.data.buffer),cells=walk.grid;
  for(let i=0;i<map.length;i++)pixel[i]=cells[map[i]]?light[i]:dark[i];
  ink.putImageData(frame,0,0);
}
function curveY(v){return chart.base-v*chart.span}
function slabColor(y){return colors[clamp(Math.floor(y/data.b)+6,0,11)]}
function drawCurves(next,changed){
  const profile=quantized(knots);
  const pixels=new Uint32Array(pigment.data.buffer),base=chart.base-height;
  if(changed)pixels.fill(pack(5,9,27));
  const pieces=[];
  for(let i=0;i<width;i++){
    const t=(i+.5)/width;
    target[i]=targetAt(profile,t);
    if(!changed)continue;
    // Lay the pieces end to end in the same measure as the strip. The
    // stroke uses the unrounded total, independent of these painted pixels.
    pieces.length=0;
    measured[i]=rayBands(next,t,(lo,hi,y)=>pieces.push(hi-lo,y));
    let remaining=measured[i];
    for(let k=0;k<pieces.length;k+=2){
      const color=slabColor(pieces[k+1]);
      const end=Math.round(remaining*chart.span);
      remaining-=pieces[k];
      const begin=Math.round(remaining*chart.span);
      for(let j=begin;j<end;j++){
        const a=.54*j/chart.span;
        pixels[(base-1-j)*width+i]=pack(5+color[0]*a,9+color[1]*a,27+color[2]*a);
      }
    }
  }
  pen.putImageData(pigment,0,0);
  pen.lineCap='round';pen.lineJoin='round';
  const size=clamp(extent/620,1,3.6);
  function trace(values,tone,halo,weight){
    pen.beginPath();
    pen.moveTo(-.5,curveY(values[width-1])-height);
    for(let i=0;i<width;i++)pen.lineTo(i+.5,curveY(values[i])-height);
    pen.lineTo(width+.5,curveY(values[0])-height);
    for(const [color,factor] of [[halo+'08',9],[halo+'0d',6],[halo+'14',4],[halo+'28',2],[tone,1]]){
      pen.strokeStyle=color;pen.lineWidth=weight*size*factor;pen.stroke();
    }
  }
  trace(measured,'#74fff0','#1ce4ee',1.65);
  trace(target,'#ffda83','#ff7951',2.25);
}
function glow(x,y,r,power){
  const g=ctx.createRadialGradient(x,y,0,x,y,r);
  g.addColorStop(0,'rgba(255,241,176,'+power+')');
  g.addColorStop(.23,'rgba(255,174,101,'+power*.43+')');
  g.addColorStop(1,'rgba(255,101,68,0)');
  ctx.fillStyle=g;ctx.fillRect(x-r,y-r,2*r,2*r);
}
function at(x,y,r,power){
  glow(x,y,r,power);
  if(x<r)glow(x+width,y,r,power);
  if(x>width-r)glow(x-width,y,r,power);
}
function pulse(i,step,fade){
  const n=walk.route.length;
  const size=clamp(height/480,1,4);
  let px,py;
  for(let j=0;j<38;j++){
    const index=Math.floor(i)-step*j;
    if(index<0||index>=n)break;
    const [t,d]=project(walk,walk.route[index]);
    const x=wrap(t-phase)*width,y=d*height;
    if(j===0){
      at(x,y,16*size,fade);
      const column=Math.floor(t*width);
      at(x,curveY(measured[column]),12*size,fade*.86);
    }
    if(j){
      const dx=separation(x/width,px/width)*width;
      ctx.beginPath();
      if(Math.abs(dx)<width*.12){
        ctx.moveTo(px,py);ctx.lineTo(px+dx,y);
        if(Math.abs(x-px)>width/2){ctx.moveTo(x-dx,py);ctx.lineTo(x,y)}
      }
      ctx.strokeStyle='rgba(255,246,182,'+(.78*fade*(1-j/38)**2)+')';
      ctx.lineWidth=size*(2-j/22);ctx.stroke();
    }
    px=x;py=y;
  }
}
function touchLight(p){
  const x=wrap(p.t-phase)*width,i=Math.floor(p.t*width);
  const top=height*target[i],a=curveY(target[i]),b=curveY(measured[i]);
  const size=clamp(extent/620,1,3.6);
  // The same angular slice, before and after closing up the empty spaces.
  ctx.fillStyle='rgba(255,235,181,.16)';
  ctx.fillRect(x-size,0,2*size,chart.base);
  ctx.fillStyle='rgba(255,242,201,.8)';
  rayBands(walk,(i+.5)/width,(lo,hi)=>{
    ctx.fillRect(x-size*1.4,lo*height,size*2.8,(hi-lo)*height);
  });
  ctx.fillStyle='#ffce73';
  ctx.beginPath();ctx.arc(x,a,4*size,0,tau);ctx.fill();
  ctx.fillStyle='#62efec';
  ctx.beginPath();ctx.arc(x,b,3.3*size,0,tau);ctx.fill();
  at(x,a,26*size,.85);at(x,b,19*size,.6);at(x,top,height*.13,.85);
}
// On release carry one slice into the profile. Interpolating both ends
// closes the gaps while keeping the room order and the same angular cut.
function settle(p){
  const i=Math.floor(p.t*width),x=wrap(p.t-phase)*width;
  const u=clamp(p.age/.78),f=u*u*(3-2*u);
  const size=clamp(extent/620,1,3.6)*(2+Math.sin(f*Math.PI));
  let remaining=measured[i];
  ctx.save();ctx.globalAlpha=clamp((1.12-p.age)/.34);
  rayBands(walk,(i+.5)/width,(lo,hi,y)=>{
    const start=(1-f)*lo*height+f*curveY(remaining);
    remaining-=hi-lo;
    const stop=(1-f)*hi*height+f*curveY(remaining);
    ctx.fillStyle='rgb('+slabColor(y).join(',')+')';
    ctx.fillRect(x-size,start,size*2,stop-start);
  });
  at(x,(1-f)*height+f*curveY(measured[i]),12*size,.65);
  ctx.restore();
}
function render(){
  if(dirty)weave();
  ctx.save();
  if(portrait){ctx.translate(extent,0);ctx.rotate(Math.PI/2)}
  const x=Math.round(wrap(phase)*width);
  for(const offset of [-x,width-x]){
    ctx.drawImage(cloth,offset,0);ctx.drawImage(curves,offset,height);
  }
  ctx.globalCompositeOperation='lighter';ctx.lineCap='round';
  for(const p of lights){
    const power=p.age===null ? .73 : (1-p.age/1.55)**2;
    pulse(p.index,p.dir,power);
  }
  for(const spark of sparks){
    const power=(1-spark.age/1.55)**2;
    at(wrap(spark.t-phase)*width,spark.r*height,height*(.09+.12*spark.age),power);
  }
  for(const p of falling)settle(p);
  for(const p of active.values())touchLight(p);
  ctx.restore();
}
function tick(now){
  request=0;
  const dt=last?clamp((now-last)*.001,0,.05):0;last=now;
  // Reduced motion leaves the whole field still. Only deliberate touches
  // send light along the walk, with no momentum after a drag.
  const idle=!reduced.matches&&!held;
  if(idle&&!active.size){
    clock+=dt;
    rest=Math.max(0,rest-dt);
    velocity*=Math.exp(-dt*1.9);
    phase=wrap(phase+(velocity+drift*clamp(1-rest/4))*dt);
    if(!rest&&clock-buildTime>.056){
      const step=clamp((clock-buildTime)*2.6,0,.15);
      for(let i=0;i<count;i++)knots[i]+=step*(wave(turns[i],clock)-knots[i]);
      dirty=true;
    }
  }
  if(dirty){buildTime=clock;weave()}
  for(const p of sparks)if(p.fresh){
    const index=nearestVisit(walk,p.t,p.r);
    for(const dir of [-1,1])lights.push({index,dir,speed:84,age:0});
    p.fresh=false;
  }
  for(let i=lights.length-1;i>=0;i--){
    const p=lights[i];
    if(!idle&&p.age===null)continue;
    p.index+=dt*p.speed*p.dir*(reduced.matches ? .32 : 1);
    const end=p.index<0||p.index>=walk.route.length;
    if(p.age===null){
      if(end)p.index=0;
    }else if(end||(p.age+=dt)>=1.55)lights.splice(i,1);
  }
  for(const p of sparks)p.age+=dt;
  sparks=sparks.filter(p=>p.age<1.55);
  falling=falling.filter(p=>(p.age+=dt)<1.12);
  render();
  if(idle||sparks.length||active.size||lights.length>5||falling.length)wake();
}
function wake(){if(!request)request=requestAnimationFrame(tick)}
function position(e,origin){
  const rect=screenCanvas.getBoundingClientRect();
  const x=clamp((e.clientX-rect.left)/rect.width),y=clamp((e.clientY-rect.top)/rect.height);
  const u=portrait?y:x;
  const v=(portrait?1-x:y)*extent,curve=origin?origin.curve:v>=height;
  return {u,t:wrap(phase+u),curve,r:depthAt(chart,v,curve),time:e.timeStamp};
}
function strike(p){
  sparks.push({...p,age:0,fresh:true});
  if(sparks.length>14)sparks.shift();
}
function touch(e,first){
  const q=active.get(e.pointerId);
  if(!first&&!q)return;
  const p=position(e,q);
  if(first){
    screenCanvas.setPointerCapture(e.pointerId);velocity=0;
    paint(knots,p.t,p.r,.095);dirty=true;
    p.begin=p.u;p.depth=p.r;
    strike(p);p.spark=p.time;p.speed=0;
  }else{
    p.begin=q.begin;p.depth=q.depth;p.mode=q.mode;
    const a=Math.abs(p.u-p.begin)*width,b=Math.abs(p.r-p.depth)*height;
    if(!p.mode&&a+b>6)p.mode=!p.curve&&a>1.5*b&&active.size===1?'spin':'paint';
    if(p.mode==='spin'&&active.size===1){
      const dx=p.u-q.u;
      phase=wrap(phase-dx);p.t=q.t;
      p.speed=.45*q.speed-.55*dx*1000/Math.max(8,p.time-q.time);
    }else{
      const dx=separation(p.t,q.t),steps=Math.max(1,Math.ceil(Math.abs(dx)*count));
      for(let j=1;j<=steps;j++)paint(knots,q.t+dx*j/steps,q.r+(p.r-q.r)*j/steps,.06);
      p.speed=0;dirty=true;
    }
    p.spark=q.spark;
    if(p.time-q.spark>108){strike(p);p.spark=p.time}
  }
  active.set(e.pointerId,p);rest=12;wake();
}
function release(e){
  const p=active.get(e.pointerId);if(!p)return;
  if(active.size>1||e.type!=='pointerup'||e.timeStamp-p.time>100)velocity=0;
  else velocity=clamp(p.speed,-1.2,1.2)*.62;
  if(e.type==='pointerup'&&p.mode!=='spin'){
    falling.push({t:p.t,age:reduced.matches ? .78 : 0});
    if(falling.length>6)falling.shift();
  }
  active.delete(e.pointerId);wake();
}
screenCanvas.onpointerdown=e=>{if(e.button===0)touch(e,true)};
screenCanvas.onpointermove=e=>touch(e,false);
screenCanvas.onpointerup=screenCanvas.onpointercancel=screenCanvas.onlostpointercapture=release;
screenCanvas.oncontextmenu=e=>e.preventDefault();
window.addEventListener('keydown',e=>{
  if(e.key===' '){held=!held;velocity=0}
  else if(['ArrowLeft','ArrowRight','ArrowUp','ArrowDown'].includes(e.key)){
    const dx=Number(e.key==='ArrowRight')-Number(e.key==='ArrowLeft');
    const dy=Number(e.key==='ArrowDown')-Number(e.key==='ArrowUp');
    phase=wrap(phase+(portrait?dy:dx)/64);
    const t=wrap(phase+.5),i=Math.round(count*diamond(Math.cos(t*tau),Math.sin(t*tau)))%count;
    const r=clamp(knots[i]+(portrait?-dx:dy)*.1);
    paint(knots,t,r,.095);strike({t,r});rest=12;dirty=true;
  }else return;
  e.preventDefault();wake();
});
let resizeTimer;
window.addEventListener('resize',()=>{clearTimeout(resizeTimer);resizeTimer=setTimeout(resize,90)});
reduced.addEventListener('change',wake);
resize();

const tau=2*Math.PI;
const wrap=x=>x-Math.floor(x);
const clamp=(x,a=0,b=1)=>Math.max(a,Math.min(x,b));
const separation=(x,y)=>wrap(x-y+.5)-.5;
const count=128;
// The same rational diamond spline as the microscope. Precompute the
// ordinary turn corresponding to each knot for painting at the fingertip.
const turns=Array.from({length:count},(_,i)=>{
  const q=i*4/count,m=Math.floor(q),r=q-m;
  return (m+Math.atan2(r,1-r)*4/tau)/4;
});
const keys=blocks(data);
function plan(knots){
  const tall=new Set();
  for(let i=1;i<keys.length;i++){
    const z=keys[i],[a,d]=spline(knots,z.u,z.v);
    if(a*data.r4>=z.d*d)tall.add(i);
  }
  return tall;
}
function wave(t,time){
  const a=t*tau;
  return clamp(.48+.25*Math.sin(2*a-.44*time-.9)+.19*Math.cos(3*a+.33*time+.64)
    +.13*Math.sin(5*a+.23*time-.5)+.07*Math.cos(7*a-.55*time),.045,.99);
}
function paint(knots,t,r,width){
  t=wrap(t);
  for(let i=0;i<count;i++){
    const d=Math.abs(separation(turns[i],t))/width;
    if(d<1){
      const mix=1-d*d*(3-2*d);
      knots[i]+=mix*(clamp(r)-knots[i]);
    }
  }
}
function quantized(knots){
  return knots.map(v=>Math.round(clamp(v)*256));
}
function targetAt(profile,t){
  const [a,d]=spline(profile,Math.cos(t*tau),Math.sin(t*tau));
  return a/d;
}
function walkAt(knots,previous){
  const tall=plan(quantized(knots));
  if(previous&&previous.tall.size===tall.size&&[...tall].every(k=>previous.tall.has(k)))return previous;
  return {...construct(data,tall),tall};
}
// Both views run along the long edge. Depth increases toward the curves,
// whose heights grow back toward the strip. Keep the starting side of a drag.
function layout(shortSide){
  const strip=Math.round(.625*shortSide);
  const pad=Math.round(.033*shortSide);
  return {strip,base:shortSide-pad,span:shortSide-strip-2*pad};
}
function depthAt(layout,y,curve){
  return clamp(curve?(layout.base-y)/layout.span:y/layout.strip);
}
// Center to rim is squared radius. Keep the periodic direction independent
// of screen orientation, so a portrait display can use its longer axis.
function project(walk,id){
  const x=id%walk.S-walk.S/2+.5,y=Math.floor(id/walk.S)-walk.S/2;
  return [wrap(Math.atan2(y,x)/tau),(x*x+y*y)/(walk.R*walk.R)];
}
function roomAt(walk,t,depth){
  const r=walk.R*Math.sqrt(depth);
  return walk.visit(Math.floor(r*Math.cos(t*tau)),Math.floor(r*Math.sin(t*tau)+.5));
}
function nearestVisit(walk,t,depth){
  // In a gap, spark the closest thread in the unrolled view.
  let best=Infinity,at=0;
  for(let i=0;i<walk.route.length;i++){
    const [a,d]=project(walk,walk.route[i]),dist=(2*separation(a,t))**2+(d-depth)**2;
    if(dist<best){best=dist;at=i}
  }
  return at;
}
// The same square can change its visit number when a distant block grows.
// Carry a light by its square, then resume along the new sequence.
function transport(p,old,next){
  const i=Math.floor(p),id=old.route[i];
  if(next.grid[id])return next.grid[id]-1+(p-i);
  return nearestVisit(next,...project(old,id));
}

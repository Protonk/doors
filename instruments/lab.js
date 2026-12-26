"use strict";
const $=id=>document.getElementById(id);
const data=JSON.parse($('data').textContent);
const param=new URLSearchParams(location.hash.slice(1));
const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
const arg=(name,def,min,max)=>param.has(name)&&Number.isFinite(+param.get(name))?clamp(Math.round(+param.get(name)),min,max):def;
const choice=(name,def,opts)=>opts.includes(param.get(name))?param.get(name):def;
const ink='#222635', muted='#606675', teal='#00786f', coral='#c84d3d', gold='#b97910', violet='#7546a2',paper='#fcfaf4';
function surface(canvas){
  const w=canvas.clientWidth,h=canvas.clientHeight,d=Math.min(3,devicePixelRatio||1);
  if(canvas.width!==Math.round(w*d)||canvas.height!==Math.round(h*d)){
    canvas.width=Math.round(w*d);canvas.height=Math.round(h*d);
  }
  const c=canvas.getContext('2d');
  c.setTransform(d,0,0,d,0,0);c.clearRect(0,0,w,h);
  c.lineWidth=1;c.font='12px system-ui';c.textAlign='center';c.textBaseline='middle';
  return {c,w,h};
}
function line(c,x,y,X,Y,col,width=1){
  c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.strokeStyle=col;c.lineWidth=width;c.stroke();
}
function disc(c,x,y,r,col,fill=true,width=1){
  c.beginPath();c.arc(x,y,r,0,2*Math.PI);
  if(fill){c.fillStyle=col;c.fill()}else{c.lineWidth=width;c.strokeStyle=col;c.stroke()}
}
function pointer(el,e){
  const rect=el.getBoundingClientRect();
  return [e.clientX-rect.left,e.clientY-rect.top];
}
function drag(el,start,move,end=()=>{}){
  el.onpointerdown=e=>{
    if(e.button!==0||!e.isPrimary)return;
    el.setPointerCapture(e.pointerId);
    start(...pointer(el,e),e);
  };
  el.onpointermove=e=>{if(el.hasPointerCapture(e.pointerId))move(...pointer(el,e),e)};
  el.onlostpointercapture=end;
}
function share(){
  const url=location.href.split('#')[0]+'#'+new URLSearchParams(state()).toString();
  try{history.replaceState(null,'',url)}catch{location.hash=url.split('#')[1]}
  return url;
}
$('copy').onclick=async()=>{
  const url=share();
  try{await navigator.clipboard.writeText(url);$('copy').textContent='Copied';setTimeout(()=>$('copy').textContent='Copy link',1600)}
  catch{prompt('Copy this view',url)}
};
$('about').onclick=()=>$('notes').showModal();
$('close').onclick=()=>$('notes').close();
function pressed(id,on){$(id).setAttribute('aria-pressed',!!on)}
function paintSoon(fn){let frame=0;return ()=>{if(!frame)frame=requestAnimationFrame(()=>{frame=0;fn()})}}

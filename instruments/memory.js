let word=/^[01]{1,16}$/.test(param.get('word'))?param.get('word'):'101101';
let mode=choice('mode','periodic',['corner','room','periodic','manual','never']);
let period=arg('k',14,1,734),phase=arg('phase',2,0,period-1);
let manual=new Set((param.get('read')||'').split(',').map(Number).filter(k=>Number.isInteger(k)&&k>0));
let overlay=arg('overlay',0,0,1),zoom=arg('zoom',0,0,1),dir=arg('dir',1,-1,1)||1;
let pos=arg('t',98,1,word.length*44+30),running=false,lastTime=0;
let frames,pair,logs,grab,gap=0;
const current=()=>Math.floor(pos);
const state=()=>({word,t:current(),mode,k:period,phase,read:[...manual].sort((a,b)=>a-b).join(','),overlay:+overlay,zoom:+zoom,dir});
const complement=s=>[...s].map(x=>1-x).join('');
const nearest=()=>42+28*clamp(Math.round((current()-42)/28),0,word.length-1);
function rebuild(){
  frames=data[word.length-1];pos=clamp(pos,1,frames.length);
  period=clamp(period,1,frames.length);phase%=period;
  pair=[records(frames,word),records(frames,complement(word))];
  $('message').value=word;$('other').textContent='B  '+complement(word);
  $('seek').max=frames.length;$('period').max=frames.length;
  refresh();
}
function refresh(){
  logs=pair.map(r=>instrument(r,mode,period,phase,manual));
  $('period').value=period;$('mode').value=mode;$('phase').max=period-1;$('phase').value=phase;$('ph').value=phase;
  $('periodic').hidden=mode!=='periodic';$('wipe').hidden=mode!=='manual';
  paint();
}
function stage(){
  const {c,w,h}=surface($('walks')),t=current(),f=frames[t-1],a=f[3]/f[6],b=f[4]/f[6],r=Math.sqrt(f[5]/f[6]);
  const width=overlay?w:w/2;
  const scale=zoom?Math.min(width/11,h/10):Math.min((width-23)/(2*r),(h-30)/(2*r),48);
  const X=zoom?f[0]-2:a,Y=zoom?f[1]:b;
  const sx=x=>width/2+(x-X)*scale,sy=y=>h/2-(y-Y)*scale;
  if(!overlay)line(c,width,10,width,h-10,'#d7d6ce');
  for(let side=0;side<2;side++){
    c.save();c.translate(overlay?0:side*width,0);
    c.beginPath();c.rect(0,0,width,h);c.clip();
    const color=side?coral:teal,rx=pair[side],s=scale;
    if(!side||!overlay){
      disc(c,sx(a),sy(b),s*r,'#fffefb');
      // The future provides a faint, registered outline.
      c.fillStyle='#ddd9cc60';
      for(const [x,y] of (overlay?pair.flatMap(r=>r.slice(t)):rx.slice(t)))c.fillRect(sx(x)-s*.46,sy(y)-s*.46,.92*s,.92*s);
    }
    for(let i=0;i<t;i++){
      const [x,y]=rx[i],same=overlay&&x===pair[1-side][i][0]&&y===pair[1-side][i][1];
      if(same&&side)continue;
      c.fillStyle=same?'#d6dedc':color+'38';
      c.fillRect(sx(x)-s*.48,sy(y)-s*.48,.96*s,.96*s);
    }
    for(let i=1;i<t;i++){
      const [x,y]=rx[i],[u,v]=rx[i-1];
      const common=overlay&&pair[1-side][i][1]===y&&pair[1-side][i-1][1]===v;
      if(common&&side)continue;
      line(c,sx(u),sy(v),sx(x),sy(y),common?'#586572':color,Math.max(.9,s*.145));
    }
    const [x,y,m]=rx[t-1],same=overlay&&pair[1-side][t-1][1]===y;
    if(!same||!side){
      c.fillStyle=same?ink:color;
      c.fillRect(sx(x)-s/2,sy(y)-s/2,s,s);
      disc(c,sx(x),sy(y),Math.max(1.6,.14*s),'white');
    }
    if(pos>t&&t<rx.length){
      const [u,v]=rx[t];
      disc(c,sx(x+(u-x)*(pos-t)),sy(y+(v-y)*(pos-t)),2.4,ink);
    }
    if(!overlay||side){
      disc(c,sx(a),sy(b),s*r,ink,false,1.4);
      line(c,sx(a)-4,sy(b),sx(a)+4,sy(b),ink);line(c,sx(a),sy(b)-4,sx(a),sy(b)+4,ink);
      for(let i=7;i<f.length;i+=2){
        const u=sx(f[i]/2),v=sy(f[i+1]/2);
        c.save();c.translate(u,v);c.rotate(Math.PI/4);c.fillStyle=ink;c.fillRect(-3,-3,6,6);c.restore();
      }
    }
    if(m>0)for(let i=0;i<4;i++)if((m>>i)&1){
      const u=sx(x+(i>1?.5:-.5)),v=sy(y+(i%2?.5:-.5));
      disc(c,u,v,5.8,'#fff4d3');disc(c,u,v,5,gold,false,2.5);
    }
    c.textAlign='left';c.fillStyle=color;c.font='600 12px system-ui';
    c.fillText((side?'B':'A')+(m<0?'   skipped':m?'   retry':'   no retry'),overlay&&side?width-89:10,14);
    c.restore();
  }
  $('exact').textContent='Visit '+t+' · Center ('+f[3]+'/'+f[6]+', '+f[4]+'/'+f[6]+') · R² = '+f[5]+'/'+f[6]+'. Black diamonds mark a forcing set. Gold rings mark the retrying corners.';
}
function reader(){
  const r=infer(frames,logs[0].reads,current()),{c,w,h}=surface($('marks'));
  const n=Math.min(word.length,10),cols=2**Math.ceil(n/2),rows=2**Math.floor(n/2);
  const dx=Math.min((w-4)/cols,(h-4)/rows);
  for(let i=0;i<2**n;i++){
    const s=i.toString(2).padStart(n,'0');let x=0,y=0,ok=true;
    for(let j=0;j<n;j++){
      if(j%2)y=2*y+Number(s[j]);else x=2*x+Number(s[j]);
      if(r.known[j]!=='?'&&s[j]!==r.known[j])ok=false;
    }
    const u=w/2+(x+.5-cols/2)*dx,v=h/2+(y+.5-rows/2)*dx;
    if(ok)disc(c,u,v,Math.min(9,dx*.38),teal);
    else disc(c,u,v,Math.min(1.2,dx*.1),'#d8d6cc');
  }
  $('remaining').textContent=r.count.toLocaleString('en-US')+' of '+(2**word.length).toLocaleString('en-US');
  $('bits').textContent=r.info+(r.info===1?' bit learned':' bits learned')+(word.length>10?' · marks group prefixes':'');
  $('pattern').textContent=r.known;
}
const edge=68;
function tape(){
  const {w,h,c}=surface($('tape')),n=frames.length,dx=(w-edge-8)/n;
  const x=k=>edge+k*dx,t=current(),P=mode==='periodic';
  c.textAlign='right';c.fillStyle=muted;c.font='11px system-ui';
  for(const [y,s] of [[15,'Visit'],[36,'Clear'],[62,'A corners'],[82,'Room'],[94,'Lamp'],[117,'B corners'],[137,'Room'],[149,'Lamp']])c.fillText(s,edge-9,y);
  c.textAlign='center';
  const tick=[1,2,5,10,20,50,100,200].find(k=>k*dx>36)||500;
  for(let k=tick;k<=n;k+=tick){
    line(c,x(k),23,x(k),h-6,'#e1ded5');
    if(Math.abs(k-t)*dx>28)c.fillText(k,x(k),15);
  }
  logs.forEach((log,side)=>{
    const y=side?117:62,color=side?coral:teal;
    for(let j=0;j<4;j++)line(c,edge,y-7+5*j,w-8,y-7+5*j,'#e4e2d9');
    line(c,edge,y+20,w-8,y+20,'#dad8ce');
    log.rows.forEach((v,i)=>{
      const m=pair[side][i][2],u=x(i);
      c.globalAlpha=i<t?1:.24;
      if(v.lit){
        c.fillStyle=v.hot?color:side?'#efb6a9':'#a3d4ca';c.fillRect(u,y+27,Math.max(.8,dx),9);
      }
      if(v.hot){
        c.fillStyle=color;c.fillRect(u,y+16,Math.max(1,dx-.2),8);
        for(let j=0;j<4;j++)if(m>>j&1)disc(c,u+dx/2,y-7+5*j,clamp(dx*.45,1.4,3.5),gold);
      }
      c.globalAlpha=1;
    });
  });
  c.fillStyle=ink;
  line(c,edge,32,x(n),32,ink,1.5);
  const ticks=logs[0].rows.map((r,i)=>r.clear?i+1:0).filter(Boolean);
  if(mode==='corner'||mode==='room'){
    c.fillStyle='#747989';c.fillRect(edge,34,x(n)-edge,mode==='corner'?10:5);
    if(dx>3)for(let k=1;k<=n;k++)line(c,x(k),34,x(k),45,paper);
  }else for(const k of ticks){
    const u=x(k);c.fillStyle=ink;c.beginPath();c.moveTo(u-3.8,32);c.lineTo(u+3.8,32);c.lineTo(u,43);c.fill();
    line(c,u,43,u,156,'#24283947');
  }
  if(mode!=='room'&&mode!=='corner')for(let side=0;side<2;side++){
    for(const [slot,value] of logs[side].reads){
      if(slot>=4*t)break;
      const u=x((slot+1)/4),v=94+55*side;
      disc(c,u,v,3.2,value?ink:paper);disc(c,u,v,3.2,ink,false,1.2);
    }
  }
  gap=P&&phase+period<=n?x(phase+period):0;
  if(gap)disc(c,gap,32,5,gold);
  const cur=x(pos);
  line(c,cur,22,cur,h-4,violet,1.75);
  const tx=clamp(cur,edge+12,w-14);
  c.fillStyle=violet;c.fillRect(tx-14,4,28,19);c.fillStyle='white';c.fillText(t,tx,14);
  $('tape').setAttribute('aria-valuenow',t);$('tape').setAttribute('aria-valuemax',n);
  const reads=logs[0].reads.filter(([j])=>j<4*t);
  const m=pair[0][t-1][2],detail=m<0?'check skipped':m?['SW','NW','SE','NE'].filter((s,i)=>m>>i&1).join(' + ')+' retried':'no retry';
  $('summary').textContent='A at '+t+' · '+detail+' · '+(logs[0].rows[t-1].after?'lamp on':'lamp off')+' · '+reads.length+(reads.length===1?' reading':' readings')+(reads.length?' · last read '+reads[reads.length-1][1]:'')+(P?'   /   Drag the rail to shift it, the gold handle to change spacing.':mode==='manual'?'   /   Tap the tape to add or remove a read.':'');
}
function paint(){
  $('seek').value=pos;$('when').textContent='Visit '+current()+' / '+frames.length;
  $('go').textContent=running?'Pause':'Play';$('reverse').textContent=dir===1?'→':'←';
  $('flip').textContent='Flip bit '+((nearest()-42)/28+1);
  pressed('split',!overlay);pressed('merge',overlay);pressed('zoom',zoom);
  pressed('here',mode==='manual'&&manual.has(current()));
  stage();reader();tape();
}
function pause(){running=false}
function seek(v){pause();pos=clamp(v,1,frames.length);paint()}
function step(time){
  if(!running)return;
  pos=clamp(pos+dir*Math.min(80,time-lastTime)*.014,1,frames.length);
  if(pos===1||pos===frames.length)pause();
  lastTime=time;paint();if(running)requestAnimationFrame(step);
}
function play(){
  if(running){pause();paint();return}
  if(dir>0&&pos===frames.length)pos=1;else if(dir<0&&pos===1)pos=frames.length;
  running=true;lastTime=performance.now();requestAnimationFrame(step);
}
$('go').onclick=play;$('reverse').onclick=()=>{dir=-dir;paint()};
$('back').onclick=()=>seek(current()-1);$('next').onclick=()=>seek(current()+1);
$('seek').oninput=e=>seek(+e.target.value);
$('message').oninput=e=>{
  if(/^[01]{1,16}$/.test(e.target.value)){pause();word=e.target.value;rebuild()}
};
$('message').onchange=()=>$('message').value=word;
$('flip').onclick=()=>{const i=(nearest()-42)/28;word=word.slice(0,i)+(1-word[i])+word.slice(i+1);pos=nearest();pause();rebuild()};
$('split').onclick=()=>{overlay=false;paint()};$('merge').onclick=()=>{overlay=true;paint()};$('zoom').onclick=()=>{zoom=!zoom;paint()};
$('mode').onchange=e=>{mode=e.target.value;refresh()};
function shift(d){phase=((d%period)+period)%period;refresh()}
$('phase').oninput=e=>shift(+e.target.value);
$('earlier').onclick=()=>shift(phase-1);$('later').onclick=()=>shift(phase+1);
$('period').onchange=e=>{period=clamp(Math.round(+e.target.value)||1,1,frames.length);shift(phase)};
function toggle(k){
  pause();
  if(mode!=='manual'){manual=new Set(logs[0].rows.flatMap((r,i)=>r.clear?[i+1]:[]));mode='manual'}
  if(manual.has(k))manual.delete(k);else manual.add(k);refresh();
}
$('here').onclick=()=>toggle(current());$('wipe').onclick=()=>{manual.clear();refresh()};
$('magic').onclick=()=>{pause();pos=nearest();manual=new Set([pos-1]);mode='manual';refresh()};
const tapeVisit=x=>clamp(Math.round((x-edge)*frames.length/($('tape').clientWidth-edge-8)),1,frames.length);
drag($('tape'),(x,y)=>{
  pause();const k=tapeVisit(x);
  if(mode==='periodic'&&y>21&&y<52)grab={x,phase,period,resize:gap&&Math.abs(x-gap)<10};
  else if(mode==='manual'&&y>23){pos=k;toggle(k);grab=null}
  else{grab={seek:true};seek(k)}
},x=>{
  if(!grab)return;
  if(grab.seek){seek(tapeVisit(x));return}
  const diff=Math.round((x-grab.x)*frames.length/($('tape').clientWidth-edge-8));
  if(grab.resize){period=clamp(grab.period+diff,1,frames.length);shift(grab.phase)}
  else shift(grab.phase+diff);
},()=>grab=null);
const scrub=x=>seek(1+clamp(x/$('walks').clientWidth,0,1)*(frames.length-1));
drag($('walks'),scrub,scrub);
window.addEventListener('keydown',e=>{
  if($('notes').open||/INPUT|SELECT/.test(e.target.tagName))return;
  if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
    const d=e.key==='ArrowLeft'?-1:1;
    if(e.shiftKey&&mode==='periodic')shift(phase+d);else seek(current()+d);
  }else if(e.key===' '&&e.target.tagName!=='BUTTON')play();
  else if(e.key==='Enter'&&e.target===$('tape'))toggle(current());
  else if(e.key.toLowerCase()==='r')$('reverse').click();else return;
  e.preventDefault();
});
rebuild();window.addEventListener('resize',paintSoon(paint));

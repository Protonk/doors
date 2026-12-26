// From the repo root with jsc or node. Test the actual embedded model & data.
function assert(ok,label){if(!ok)throw new Error(label)}
function readText(path){
  return typeof readFile==='function'?readFile(path):require('fs').readFileSync(path,'utf8');
}
function loadModel(name,test){
  const path=name==='unrolled'?'docs/index.html':'docs/figures/'+name+'.html';
  const html=readText(path);
  const data=JSON.parse(html.split('id="data">')[1].split('</script>')[0]);
  const script=html.split('/* model */')[1].split('/* controls */')[0];
  new Function('data','assert',script+'\n('+test.toString()+')(data)')(data,assert);
}
// Run the same synthetic gestures as in WebKit. Stand in for the DOM and
// rasterizer only. Use the shipped event handlers and a controlled clock.
function exercisePage(width,height,reduced){
  const html=readText('docs/index.html');
  const script=html.split('<script>')[1].split('</script>')[0];
  const noop=()=>{};
  const context=new Proxy({
    createImageData:(w,h)=>({data:new Uint8ClampedArray(4*w*h)}),
    createRadialGradient:()=>({addColorStop:noop})
  },{get:(obj,name)=>obj[name]||noop});
  const canvas={getContext:()=>context,hasPointerCapture:()=>false,
    getBoundingClientRect:()=>({left:0,top:0,width,height})};
  const elements={data:{textContent:html.split('id="data">')[1].split('</script>')[0]}};
  for(const id of ['info','about','reset']){
    elements[id]={hidden:id==='about',click(){this.onclick()},setAttribute:noop};
  }
  const doc={querySelector:()=>canvas,createElement:()=>({getContext:()=>context}),getElementById:id=>elements[id]};
  const handlers={};
  const page=new Function('window','document','innerWidth','innerHeight','devicePixelRatio',
    'matchMedia','requestAnimationFrame','assert','handlers',
    script+';\n'+readText('instruments/tests/gestures.js')+';\n('+checkReturn.toString()+')()');
  page({addEventListener:(name,handler)=>handlers[name]=handler},doc,width,height,2,
    ()=>({matches:reduced,addEventListener:noop}),()=>1,assert,handlers);
}
function checkReturn(){
  const original=knots.join();
  handlers.keydown({key:portrait?'ArrowDown':'ArrowRight',target:resetButton,preventDefault(){}});
  assert(knots.join()===original&&phase!==.06,'an arrow turn changed the drawing');
  dab({t:.2,r:.05});
  const edited=knots.slice();
  tick(1);
  for(let i=1;i<=80;i++)tick(1+50*i);
  assert(knots.join()===edited.join(),'lost the drawing too soon');
  for(let i=81;i<=100;i++)tick(1+50*i);
  const delta=Math.max(...knots.map((v,i)=>Math.abs(v-edited[i])));
  assert(reduced.matches?delta===0:delta>0&&delta<.1,'abrupt or missing return');
}
exercisePage(640,360,false);
exercisePage(320,640,true);
loadModel('unrolled',function(data){
  const flat=value=>Array(count).fill(value);
  assert(walkAt(flat(0)).route.length===data.low,'all short');
  assert(walkAt(flat(1)).route.length===data.high,'all tall');
  const knots=turns.map(t=>wave(t,0));
  const original=walkAt(knots);
  assert(original===walkAt(knots,original),'unchanged field');
  const empty=walkAt(flat(0)),raised=flat(1/256);
  assert(walkAt(raised,empty)===empty&&targetAt(quantized(raised),.25)===1/256,
    'target can move under the first block threshold');
  const profile=quantized(knots);
  const full=walkAt(flat(1));
  assert(empty.route.every(id=>original.grid[id])&&original.route.every(id=>full.grid[id]),
    'opening rooms lie between the two extreme walks');
  let below=0,above=0;
  for(let j=0;j<2048;j++){
    const t=(j+.5)/2048,g=targetAt(profile,t);
    below+=g<rayBands(empty,t);
    above+=g>rayBands(full,t);
  }
  assert(below===294&&above===630,'opening targets outside the thickness bounds');
  turns.forEach((t,i)=>assert(Math.abs(targetAt(profile,t)-profile[i]/256)<1e-12,'target knot'));
  for(const size of [390,768,1200]){
    const box=layout(size);
    for(const h of [0,.02,.5,.99,1]){
      assert(Math.abs(depthAt(box,h*box.strip,false)-h)<1e-12,'strip gesture');
      assert(Math.abs(depthAt(box,box.base-h*box.span,true)-h)<1e-12,'curve gesture');
    }
  }
  // Measure a strip column directly, independently of the ray traversal.
  for(let i=0;i<48;i++){
    const t=(i+.5)/48,n=8192;
    let filled=0,previous=0;
    const thickness=rayBands(original,t,(lo,hi,y)=>{
      assert(lo>=previous&&hi>=lo&&hi<=1,'strip order');
      const id=original.route[roomAt(original,t,(lo+hi)/2)-1];
      assert(Math.floor(id/original.S)-original.S/2===y,'carried slab color');
      previous=hi;
    });
    for(let j=0;j<n;j++)if(roomAt(original,t,(j+.5)/n))filled++;
    assert(Math.abs(thickness-filled/n)<.002,'thickness follows the rooms');
  }
  for(let n=0;n<12;n++){
    const walk=walkAt(turns.map(t=>wave(t,n)));
    const {route,S}=walk;
    for(let i=0;i<route.length;i++){
      const [t,d]=project(walk,route[i]);
      assert(d<=1&&roomAt(walk,t,d)===i+1,'room projection');
      if(i>0){
        const delta=Math.abs(route[i]-route[i-1]);
        assert(delta===1||delta===S,'disconnected walk');
        if(i>1)assert(delta!==Math.abs(route[i-1]-route[i-2]),'missing turn');
      }
      if(i%199===0){
        const k=transport(i,walk,original);
        assert(k>=0&&k<original.route.length,'lost spark');
        if(original.grid[route[i]])assert(route[i]===original.route[k],'moved spark');
      }
    }
  }
  const a=flat(0),b=flat(0);
  paint(a,0,1,.1);paint(b,1,1,.1);
  assert(a.join()===b.join()&&a[1]>0&&a[count-1]>0,'brush crosses the cut');
  assert(walkAt(a).route.length>data.low,'touch changes the geometry');
});
loadModel('memory',function(data){
  for(const f of data){
    const n=(f.length-30)/44;
    const configurations=[['never'],['room'],['corner'],['manual',0,0,new Set([41,42])]];
    for(const k of [5,13,14,15,28])for(let ph=0;ph<k;ph++)configurations.push(['periodic',k,ph]);
    for(const args of configurations){
      const tapes=[];
      for(let v=0;v<2**Math.min(5,n);v++){
        const bits=v.toString(2).padStart(n,'0'),log=instrument(records(f,bits),...args);
        tapes.push([bits,log.reads]);
        const {known,info}=infer(f,log.reads,f.length);
        assert([...known].every((c,i)=>c==='?'||c===bits[i]),'truth excluded');
        if(args[0]==='never')assert(info===0&&log.rows.at(-1).after&&log.reads.length===1,'sticky flag');
        if(['room','corner'].includes(args[0]))assert(info===n,'lossless');
        if(args[0]==='manual')assert(info===1,'isolate');
        if(args[1]===14&&args[2]===2)assert(info===n,'phase 2');
        if(n>1&&(args[1]===28||args[1]===14&&args[2]===1))assert(info===0,'blind comb');
      }
      if(n>5)continue;
      for(const t of [1,41,42,43,70,f.length]){
        const counts=new Map(),keys=tapes.map(([,r])=>r.filter(([k])=>k<4*t).map(x=>x[1]).join(''));
        for(const k of keys)counts.set(k,(counts.get(k)||0)+1);
        tapes.forEach(([,r],i)=>assert(infer(f,r,t).count===counts.get(keys[i]),'brute force'));
      }
    }
  }
});
loadModel('microscope',function(data){
  const {bits,cols}=data;
  for(const col of cols)for(let target=0;target<3;target++)for(let quota=0;quota<=1;quota++){
    const series=col.targets[target][quota],ref=construct(col,new Set(series.tall)),{S,route}=ref;
    let x=0,y=0;
    for(let k=0;k<route.length;k++){
      x+=((k+1)%251)*(route[k]%S-S/2);y+=((k+1)%251)*(Math.floor(route[k]/S)-S/2);
    }
    assert(x===series.check[0]&&y===series.check[1],'Julia route');
    for(const sign of [-1,1]){
      const b=col.b;
      assert(ref.visit(sign*(b*b+5)-(sign>0?1:0),sign*(b-1)),'rim contact');
    }
    if(quota)assert(route.length===col.n,'prescribed size');
    for(let dir=0;dir<3;dir++)for(let i=0;i<bits.length;i++){
      const a=sample(col,i,target,quota,'round',dir);
      assert(!quota||a.plus===a.minus,'same count');
      if((i===0&&dir===0)||col.b===7&&a.plus+a.minus){
        const walk=construct(col,a.active),[plus,minus]=difference(walk,ref);
        assert(plus===a.plus&&minus===a.minus,'actual set difference');
      }
      if(!dir){
        const fixed=sample(col,i,target,quota,'interval',dir),adaptive=sample(col,i,target,quota,'adaptive',dir);
        assert((fixed.status==='ok')===(series.status[i]===0),'interval');
        assert((adaptive.status==='ok')===Boolean(series.lastbits[i]),'refinement');
        if(fixed.active)assert(adaptive.last===bits[i],'immediate certificate');
      }
    }
  }
  const col=cols[0],current=p=>sample(col,bits.indexOf(p),1,0,'round',0).plus;
  assert([53,71,72,73].map(current).join()==='32,0,32,0','threshold return');
  const twins=[1,2].map(dir=>construct(col,sample(col,1,0,1,'round',dir).active));
  assert(difference(...twins).join()==='128,128','prescribed exchange');
  for(const walk of twins){
    let error=0;
    for(let i=0;i<512;i++){
      const x=(i+.5)/512,m=1/Math.LN2-1;
      const g=(Math.log2(1+x)-x)/(Math.log2(1+m)-m);
      error+=(rayBands(walk,x)-g)**2;
    }
    assert(Math.sqrt(error/512).toFixed(4)==='0.3294','same reported RMS');
  }
  assert(quantize(9,16,3,0)===.5&&quantize(11,16,3,0)===.75,'ties even');
  assert(quantize(9,16,3,1)===.5&&quantize(9,16,3,2)===.625,'directed');
  const knots=Array.from({length:32},(_,i)=>i*8);
  for(const c of cols){
    c.custom=drawn(c,knots,bits.slice(0,19),0);
    for(const z of blocks(c).slice(1)){
      const [a,b]=spline(knots,z.u,z.v);
      assert(a>=0&&a<=b&&Number.isSafeInteger(b*z.d),'rational sample bounds');
    }
    for(let i=0;i<19;i++)assert(sample(c,i,3,0,'round',0).minus===0,'monotone rounding');
  }
  const ref=construct(col,new Set());
  let area=0;
  for(let k=0;k<8192;k++)area+=rayBands(ref,(k+.5)/8192);
  assert(Math.abs(area/8192-ref.route.length/(Math.PI*ref.R**2))<.0002,'strip area');
});

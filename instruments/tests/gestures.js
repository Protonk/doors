// Run in the Unrolled page's console or through instruments/tests/instruments.js.
// Synchronous synthetic gestures, in coordinates relative to the long edge.
(()=>{
  const check=(ok,why)=>{if(!ok)throw Error(why)};
  const reset=()=>document.getElementById('reset').click();
  const capture=screenCanvas.setPointerCapture;
  screenCanvas.setPointerCapture=()=>{};
  let time=100;
  function finger(type,u,v,dt=20,pointerId=1){
    time+=dt;
    const event={pointerId,type,timeStamp:time,button:0,
      clientX:(portrait?1-v:u)*innerWidth,clientY:(portrait?u:v)*innerHeight};
    screenCanvas['on'+type](event);
  }
  const down=(...args)=>finger('pointerdown',...args);
  const moveTo=(...args)=>finger('pointermove',...args);
  const up=(...args)=>finger('pointerup',...args);
  const drawing=()=>knots.join();
  try{
    reset();
    const initial=drawing(),start=phase;
    down(.18,.06);moveTo(.4,.06);up(.5,.07);
    check(drawing()===initial&&phase!==start,'spinning changed the drawing');
    check(automatic()?velocity<0:velocity===0,'flick velocity');
    if(automatic()){
      down(.35,.1);up(.35,.1);
      check(!velocity&&drawing()===initial,'catch wrote a dent');
    }
    down(.35,.1);moveTo(.354,.1);up(.354,.1);
    check(drawing()!==initial&&falling.length===1,'tap with thumb wobble');
    reset();
    down(.18,.06);moveTo(.4,.06);up(.5,.07);
    down(.72,.92);up(.72,.92);
    check(drawing()!==initial&&!velocity,'curve lost the first stroke after a flick');
    reset();
    info.click();down(.4,.92);up(.4,.92);
    check(about.hidden&&drawing()===initial,'dismissal painted the graph');
    down(.35,.1);finger('pointercancel',.35,.1);
    check(!active.size&&drawing()===initial,'cancelled tap committed');
    down(.14,.1);down(.66,.2,10,2);
    up(.14,.1);up(.66,.2,10,2);
    check(falling.length===2&&drawing()!==initial,'overlapping taps cancelled each other');
    reset();
    down(.14,.1);down(.66,.2,10,2);
    moveTo(.32,.1);moveTo(.84,.2,10,2);
    up(.32,.1);up(.84,.2,10,2);
    check(drawing()===initial&&Math.abs(separation(phase,start)+.18)<1e-9,'two-finger spin');
    reset();
    down(.36,.1);moveTo(.62,.1);moveTo(.62,.4,300);
    check(drawing()!==initial,'cannot pull after stopping a spin');
    up(.62,.4);reset();
    down(.24,.1);down(.54,.2,10,2);moveTo(.32,.1);moveTo(.62,.2,10,2);
    up(.32,.1);moveTo(.78,.2,20,2);
    check(Math.abs(separation(phase,start)+.24)<1e-9&&drawing()===initial,'second finger stuck');
    up(.78,.2,20,2);reset();
    down(.4,.76);moveTo(.4,.1);
    const afterCrossing=drawing();
    moveTo(.4,.42);
    check(drawing()!==afterCrossing,'drag stuck at boundary');
    up(.4,.42);
    reset();
    down(.42,.2);moveTo(.25,.2);
    down(.7,.3,10,2);moveTo(.18,.2);
    check(drawing()===initial,'second hand turned spin into paint');
    reset();up(.18,.2);up(.7,.3,10,2);
    check(!active.size&&phase===start&&drawing()===initial&&!velocity&&!held&&
      !sparks.length&&!falling.length&&lights.length===5,'incomplete reset');
    return 'gestures passed';
  }finally{
    screenCanvas.setPointerCapture=capture;
    reset();
  }
})()

// From the repo root with jsc or node. Test the actual embedded model & data.
function assert(ok,label){if(!ok)throw new Error(label)}
function loadModel(name,test){
  const path='docs/figures/'+name+'.html';
  const html=typeof readFile==='function'?readFile(path):require('fs').readFileSync(path,'utf8');
  const data=JSON.parse(html.split('id="data">')[1].split('</script>')[0]);
  const script=html.split('/* model */')[1].split('/* controls */')[0];
  new Function('data','assert',script+'\n('+test.toString()+')(data)')(data,assert);
}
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
        if(args[0]==='never')assert(info===0,'sticky flag');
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

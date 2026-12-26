// Slab and block indices are one-based throughout the export. Walk x is
// stored half a room west of its physical coordinate relative to the disk.
function blocks(col){
  const a=[null],b=col.b;
  for(const [j,l,r] of col.rows)for(let x=l;x<r;x+=4){
    const u=j%2?-x-2:x+2,v=j*b+(b-1)/2;
    a.push({j,x,u,v,d:4*(u*u+v*v)});
  }
  return a;
}
function sample(col,i,target,quota,method,dir){
  const series=target===3?col.custom:col.targets[target][quota];
  if(!series)return {status:'reference'};
  const {status,lastbits,tall,runs}=series;
  const bad=method==='interval'&&status[i]||method==='adaptive'&&!lastbits[i];
  const [flips=[],scores=[]]=method==='round'?runs[dir][i]:[];
  const active=new Set(tall),cost=4*(col.b-3);
  let plus=0,minus=0;
  for(const k of flips){
    if(active.delete(k))minus+=cost;
    else{active.add(k);plus+=cost}
  }
  return {status:bad?'budget':'ok',ref:tall,active:bad?null:active,plus,minus,flips,scores,
          blocker:status[i],last:method==='adaptive'?lastbits[i]:0,cert:series.bits};
}
function construct(col,tall){
  const b=col.b,R=Math.sqrt(col.r4)/2,S=2*(Math.ceil(R)+2),o=(S/2)*(S+1);
  const route=new Int32Array(col.low+4*(b-3)*tall.size),grid=new Int32Array(S*S);
  let k=0,index=0;
  for(const [j,l,r] of col.rows){
    const y=j*b+1;
    function room(x,v){
      const id=o+(j%2?-x-1:x)+S*v;
      if(grid[id])throw Error('room visited twice');
      route[k]=id;grid[id]=++k;
    }
    function up(x,h){
      for(let i=0;i<h;i++){room(x+i%2,y+i);room(x+1-i%2,y+i)}
    }
    for(let x=l;x<r;x+=4){
      if(x>l){room(x-1,y-1);room(x,y-1)}
      const h=tall.has(++index)?b-2:1;
      up(x,h);room(x+1,y+h);room(x+2,y+h);
      for(let i=h-1;i>=0;i--){room(x+2+i%2,y+i);room(x+3-i%2,y+i)}
    }
    if(j!==b-2){
      room(r-1,y-1);room(r,y-1);up(r,b-1);room(r,y+b-1);room(r-1,y+b-1);
    }
  }
  if(k!==route.length)throw Error('wrong length');
  const visit=(x,y)=>Math.abs(x)<S/2&&Math.abs(y)<S/2?grid[o+x+y*S]:0;
  return {route,grid,S,R,visit,col};
}
function difference(a,b){
  let gain=0,loss=0;
  for(const [walk,other] of [[a,b],[b,a]]){
    const {S,route}=walk;
    for(const v of route)if(!other.visit(v%S-S/2,Math.floor(v/S)-S/2)){
      if(walk===a)gain++;else loss++;
    }
  }
  return [gain,loss];
}
// Display only. Intersect the ray with successive vertical and horizontal
// room boundaries, measuring occupied bands in squared-radius coordinates.
function rayBands(walk,t,fill){
  const {visit,R}=walk,angle=t*Math.PI*2,u=Math.cos(angle),v=Math.sin(angle);
  const dx=u>=0?1:-1,dy=v>=0?1:-1,hx=1/Math.abs(u),hy=1/Math.abs(v);
  let x=u>=0?0:-1,y=0,ex=hx,ey=hy/2,r=0,sum=0;
  while(r<R){
    const next=Math.min(ex,ey,R);
    if(visit(x,y)){
      const lo=(r/R)**2,hi=(next/R)**2;
      sum+=hi-lo;if(fill)fill(lo,hi);
    }
    if(next===ex){ex+=hx;x+=dx}
    if(next===ey){ey+=hy;y+=dy}
    r=next;
  }
  return sum;
}
// A periodic linear spline on the rational diamond coordinate. At all
// sampled rays the cross products and scaled dividends are exact integers.
function diamond(x,y){return (y>=0?1-x/(Math.abs(x)+Math.abs(y)):3+x/(Math.abs(x)+Math.abs(y)))/4}
function spline(knots,u,v){
  const d=Math.abs(u)+Math.abs(v),p=(v>=0?d-u:3*d+u)*(knots.length/4);
  const i=Math.floor(p/d),r=p-i*d;
  return [(d-r)*knots[i%knots.length]+r*knots[(i+1)%knots.length],d*256];
}
function quantize(n,d,p,dir){
  if(!n)return 0;
  let scale=2**(p-1);
  while(n<d){n*=2;scale*=2}
  const a=n*2**(p-1);
  if(!Number.isSafeInteger(a))throw Error('drawing precision exceeded');
  const r=a%d,q=(a-r)/d;
  const up=dir===2?r!==0:dir===0&&(2*r>d||2*r===d&&q%2===1);
  return (q+Number(up))/scale;
}
function drawn(col,knots,bits,dir){
  const z=blocks(col),tall=[],sets=bits.map(()=>[]),runs=[];
  for(let k=1;k<z.length;k++){
    const {u,v,d}=z[k],[n,m]=spline(knots,u,v);
    const exact=n*col.r4>=m*d;
    if(exact)tall.push(k);
    for(let i=0;i<bits.length;i++){
      const a=quantize(n,m,bits[i],dir),b=quantize(d,col.r4,bits[i],dir);
      if((a>=b)!==exact)sets[i].push(k);
    }
  }
  runs[dir]=sets.map(ids=>{
    if(!ids.length)return [];
    const {u,v,d}=z[ids[0]],g=spline(knots,u,v);
    return [ids,[g.join('/')+' vs '+d+'/'+col.r4]];
  });
  return {tall,bits:0,runs,status:[],lastbits:[]};
}

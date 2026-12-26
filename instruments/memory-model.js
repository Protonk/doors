// Slots in a room are SW NW SE NE. On a skipped room all four are silent.
// A latch is 0 (empty), -1 (forced hot), or a one-based message position.
// Independent symbols never reach a latch together: a fixed retry separates them.
function source(k){
  const n=(k-42)/28;
  return n>=0&&Number.isInteger(n)?n:-1;
}
function records(frames,bits){
  return frames.map(([x,y,m],i)=>{
    const j=source(i+1), b=j>=0?j:source(i+2);
    return [x,b>=0&&bits[b]==='1'?0:y,j>=0&&bits[j]==='1'?4:m];
  });
}
function schedule(mode,k,period,phase,custom){
  return mode==='room'||mode==='periodic'&&k%period===phase||mode==='manual'&&custom.has(k);
}
// The instrument sees the room masks. Only the delivered pairs (slot,value)
// and the publicly computed reset list go to the reader below.
function instrument(rooms,mode,period,phase,custom){
  let flag=false;
  const reads=[],rows=[];
  rooms.forEach((r,i)=>{
    const k=i+1, hot=r[2]>0, inherited=flag;
    const clear=schedule(mode,k,period,phase,custom);
    for(let j=0;j<4;j++){
      if(r[2]>0&&(r[2]>>j&1))flag=true;
      if(mode==='corner'||j===3&&(clear||k===rooms.length)){
        reads.push([4*i+j,Number(flag)]);
        if(mode==='corner'||clear)flag=false; // A lone terminal read leaves the lamp alone.
      }
    }
    rows.push({hot,inherited,lit:mode==='corner'?hot:inherited||hot,clear:clear||mode==='corner',after:flag});
  });
  return {reads,rows};
}
function infer(frames,reads,t){
  const n=(frames.length-30)/44,known=Array(n).fill('?');
  let from=0;
  for(const [end,value] of reads){
    if(end>=4*t)break;
    let latch=0;
    for(;from<=end;from++){
      const i=from>>2,j=from&3,m=frames[i][2],b=source(i+1);
      if(m>0&&(m>>j&1))latch=-1;
      if(b>=0&&b<n&&j===2&&latch!==-1){
        if(latch)throw Error('missing fixed retry between bits');
        latch=b+1;
      }
    }
    if(latch>0)known[latch-1]=String(value);
    else if(value!==Number(latch===-1))throw Error('impossible observation');
  }
  const info=known.filter(x=>x!=='?').length;
  return {known:known.join(''),info,count:2**(n-info)};
}

// From the repository root with jsc or node.
const path = 'instruments/breath-sound.js';
const code = typeof readFile === 'function' ? readFile(path) : require('fs').readFileSync(path, 'utf8');
const sound = new Function(code + '\nreturn BreathSound')();
function assert(ok, label) {
  if (!ok) throw Error(label);
}
function same(a, b) {
  const bits = new Uint32Array(b.buffer);
  return a.length === b.length && new Uint32Array(a.buffer).every((v, i) => v === bits[i]);
}
for (const stretch of [1, 2]) {
  const n = 18720 * stretch;
  const full = sound.render([[0, 37440]], stretch);
  const broken = sound.render([[0, 9360], [28080, 37440]], stretch);
  const joined = sound.render([[1200, 5200], [5200, 19920]], stretch);
  assert(same(full.call, full.echo) && same(full.call, full.foil), 'identity');
  assert(same(broken.echo, joined.echo), 'equal counts');
  assert(same(joined.call.slice(1200 * stretch, 19920 * stretch), joined.echo), 'merged edges');
  assert(same(joined.foil, joined.echo) && same(joined.gated, joined.echo),
    'trim silence outside the first and last rooms');
  const offset = sound.render([[1200,10560],[29280,36240]], stretch);
  const trimmed = sound.render([[0,9360],[28080,35040]], stretch);
  for (const k of ['foil','gated']) {
    assert(same(offset[k], trimmed[k]), 'the comparison depends only on the occupied span');
    assert(offset[k].slice(-300).some(x => Math.abs(x) > .1), 'last breath reaches the end');
  }
  assert(broken.call.length === 2*n && broken.echo.length === n, 'clock lengths');
  assert(broken.call.slice(n/2, 3*n/2).every(x => x === 0), 'call silence');
  assert(broken.call[n/2+120+n] === broken.echo[n/2+120], 'source resumes');
  for (const samples of [broken.foil, broken.gated]) {
    assert(samples.length === n && samples.slice(n/4+8, 3*n/4-8).every(x => x === 0), 'compressed gap');
  }
  assert(same(broken.gated.slice(0, n/4-96), broken.call.slice(0, n/4-96)), 'same carrier');
  assert(!same(broken.gated, broken.foil), 'literal speedup changes carrier');
  const {samples, cues} = sound.sequence([...joined.pair, ...broken.pair]);
  const gap = (stretch === 1 ? .85 : 1.5) * sound.rate;
  assert(cues[0].start === 4800 && samples.slice(0,4800).every(x => !x), 'quiet lead-in');
  assert(cues[1].start - cues[0].start - 19920*stretch === gap, 'early last room');
  assert(cues[3].start - cues[2].end === gap, 'late last room');
  assert(cues[2].start - cues[1].end > gap, 'spacing between pairs');
  assert(same(samples.slice(cues[1].start,cues[1].end), broken.echo), 'scheduled echo');
  assert(full.echo.every(x => Math.abs(x) < .8), 'headroom');
  const rms = Math.sqrt(full.echo.reduce((s, x) => s + x*x, 0) / full.echo.length);
  assert(rms > .04 && rms < .15, 'level');
}
assert(sound.render([]).foil.length === 0, 'empty slice');

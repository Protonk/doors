// From the repo root with Node or jsc. Check every embedded breath run against
// direct squared-radius midpoint samples of the actual Unrolled model.
function assert(ok, label) {
  if (!ok) throw new Error(label);
}
function readText(path) {
  return typeof readFile === 'function'
    ? readFile(path)
    : typeof require === 'function'
      ? require('fs').readFileSync(path, 'utf8')
      : Deno.readTextFileSync(path);
}
function embeddedData(html) {
  const match = html.match(/<script\b[^>]*\bid=["']data["'][^>]*>([\s\S]*?)<\/script>/);
  assert(match, 'missing data script');
  return JSON.parse(match[1]);
}
function exactRuns(walk, column) {
  const count = 37440, angle = (column + .5) / 2048 * 2 * Math.PI;
  const cosine = Math.cos(angle), sine = Math.sin(angle), runs = [];
  let start = -1;
  for (let k = 0; k < count; k++) {
    const depth = (k + .5) / count;
    const radius = walk.R * Math.sqrt(depth);
    const hit = !!walk.visit(Math.floor(radius * cosine), Math.floor(radius * sine + .5));
    if (hit && start < 0) start = k;
    if (!hit && start >= 0) {
      runs.push([start, k]);
      start = -1;
    }
  }
  if (start >= 0) runs.push([start, count]);
  return runs;
}
function sameRuns(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i][0] !== b[i][0] || a[i][1] !== b[i][1]) return false;
  }
  return true;
}
function sameFloatBits(a, b) {
  if (a.length !== b.length) return false;
  const x = new Uint32Array(a.buffer, a.byteOffset, a.length);
  const y = new Uint32Array(b.buffer, b.byteOffset, b.length);
  for (let i = 0; i < x.length; i++) if (x[i] !== y[i]) return false;
  return true;
}

const html = readText('docs/figures/breath.html');
const data = embeddedData(html);
const front = readText('docs/index.html');
const model = front.split('/* model */')[1].split('/* controls */')[0];
const {walk, knots} = new Function('data', model + `
  const start = turns.map(t => wave(t, 0));
  return {walk:walkAt(start), knots:quantized(start)};`)(embeddedData(front));
assert(knots.join() === data.knots.join(), 'opening knots');
assert(data.trio.join() === '28,1209,1525', 'three selected slices');
assert(data.runs.length === 2048, 'expected runs for all 2048 columns');
for (let column = 0; column < 2048; column++) {
  assert(sameRuns(exactRuns(walk, column), data.runs[column]), `column ${column} runs`);
}

const sound = new Function(html.split('/* model */')[1].split('/* controls */')[0] + '\nreturn BreathSound;')();
const args = typeof process !== 'undefined' ? process.argv :
  typeof Deno !== 'undefined' ? Deno.args : arguments;
const log = typeof print === 'function' ? print : console.log;
for (const stretch of [1, 2]) {
  const trio = data.trio.map(column => sound.render(data.runs[column], stretch).echo);
  assert(trio.length === 3, 'expected three echo buffers');
  assert(sameFloatBits(trio[0], trio[1]) && sameFloatBits(trio[0], trio[2]),
    `trio echo bits at stretch ${stretch}`);
  // Resampling every angle costs considerably more than the geometry check.
  if (!args.includes('--full')) continue;
  let faint = 0, peak = 0;
  for (const [j, runs] of data.runs.entries()) {
    const {call, echo, foil, gated, pair} = sound.render(runs, stretch);
    assert(runs[0][0] === 0 && pair[0].pause > 0, 'valid rest at ' + j);
    for (const reply of [foil, gated]) {
      assert(reply.length === echo.length && !sameFloatBits(reply, echo), 'distinct replies at ' + j);
    }
    for (const buffer of [call, echo, foil, gated]) {
      for (const x of buffer) peak = Math.max(peak, Math.abs(x));
    }
    let tail = 0;
    for (const x of gated.subarray(-960)) tail += x*x;
    if (tail < .01) faint++;
  }
  assert(peak < 1, 'finite signals without clipping');
  log(`stretch ${stretch}, peak ${peak}, faint endings ${faint}`);
}
log('breath columns passed');

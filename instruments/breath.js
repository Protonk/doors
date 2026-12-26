const $ = id => document.getElementById(id);
const {rate, frames, render, sequence} = BreathSound;
const player = BreathSound.player(), strip = $('strip');
const columns = data.runs.length, offset = 212;
const colors = ['#ffcc76', '#ff8294', '#bb9aff'], sea = '#73f5e0';
const ms = count => Math.round(1000 * count / rate) + ' ms';
const params = new URLSearchParams(location.hash.slice(1));
const initial = Number(params.get('slice'));
let picked = params.has('slice') && Number.isInteger(initial) && initial >= 0 && initial < columns ? initial : null;
let stretch = params.has('slow') ? 2 : 1, blind = params.has('blind');
let sources, comparison, trial, answer, trioOnly = false, keepTimbre = true;
let frame, playing, request = 0;
const pressed = (id, on) => $(id).setAttribute('aria-pressed', String(on));

function permalink() {
  const hash = new URLSearchParams();
  if (picked !== null && !blind) hash.set('slice', picked);
  if (stretch === 2) hash.set('slow', '1');
  if (blind) hash.set('blind', '1');
  // Some local file viewers forbid replaceState.
  try { history.replaceState(null, '', hash.size ? '#' + hash : location.pathname) } catch {}
}

function light(part, fraction) {
  if (playing !== part) {
    if (playing) {
      playing.button.classList.remove('playing');
      playing.pin?.classList.remove('active');
      playing.join?.classList.remove('lit');
    }
    playing = part;
    if (!part) return;
    part.button.classList.add('playing');
    part.pin?.classList.add('active');
    part.join?.classList.add('lit');
  }
  if (part) {
    const x = 100 * fraction + '%';
    if (part.cursor) part.cursor.style.left = x;
    if (part.pin) part.pin.style.setProperty('--y', x);
  }
}

function stop() {
  request++;
  player.stop();
  cancelAnimationFrame(frame);
  light(null);
  $('play').classList.remove('stop');
  $('play').textContent = blind ? 'Compare' : picked === null ? 'Play all' : 'Play pair';
}

async function play(parts) {
  stop();
  const id = request, {samples, cues} = sequence(parts);
  $('failure').hidden = true;
  $('play').textContent = 'Stop';
  $('play').classList.add('stop');
  function tick() {
    if (id !== request) return;
    const now = player.position();
    const i = cues.findIndex(cue => cue.start <= now && now < cue.end);
    if (i < 0) light(null);
    else light(parts[i], (now - cues[i].start) / parts[i].audio.length);
    frame = requestAnimationFrame(tick);
  }
  function failed() {
    if (id !== request) return;
    stop();
    $('failure').hidden = false;
  }
  try {
    await player.play(samples, stop, failed);
    tick();
  } catch { failed(); }
}

function canvasSize(canvas) {
  const d = Math.min(2, window.devicePixelRatio || 1);
  canvas.width = Math.max(1, Math.round(canvas.clientWidth * d));
  canvas.height = Math.max(1, Math.round(canvas.clientHeight * d));
  return canvas.getContext('2d');
}

// Peak and RMS of the actual signal per device pixel. A fine ivory thread
// on the axis keeps even the long first silence connected to its ending.
function waveform({canvas, audio, color}) {
  const ctx = canvasSize(canvas), w = canvas.width, h = canvas.height;
  const gradient = ctx.createLinearGradient(0, 0, 0, h);
  for (const [t, c] of [[0,color+'14'],[.35,color],[.5,'#fff9e6'],[.65,color],[1,color+'14']])
    gradient.addColorStop(t, c);
  ctx.fillStyle = color + '66';
  ctx.fillRect(0, Math.floor(h / 2), w, 1);
  ctx.fillStyle = gradient;
  for (let x = 0; x < w; x++) {
    const a = Math.floor(x * audio.length / w), b = Math.floor((x + 1) * audio.length / w);
    let peak = 0, energy = 0;
    for (let i = a; i < b; i++) {
      const v = audio[i] / 2;
      peak = Math.max(peak, Math.abs(v));
      energy += v * v;
    }
    const span = Math.min(.49, peak * 1.35) * h;
    const core = Math.min(.42, 1.65 * Math.sqrt(energy / (b - a))) * h;
    ctx.globalAlpha = .64;
    ctx.fillRect(x, h/2 - span, 1, span * 2);
    ctx.globalAlpha = 1;
    ctx.fillRect(x, h/2 - core, 1, core * 2);
  }
}

// Each vertical line comes straight from the clock intervals used to
// make the audio. This cut keeps all three witness marks away from edges.
function drawStrip() {
  const ctx = canvasSize(strip), w = strip.width, h = strip.height;
  const palette = ['#ffd76c','#ff7451','#ff5197','#9b65f0','#4f63e6','#2dcde0','#60e7bb','#ffd76c'];
  const gradient = ctx.createLinearGradient(0, 0, w, 0);
  palette.forEach((c,i) => gradient.addColorStop(i/(palette.length-1), c));
  ctx.fillStyle = gradient;
  for (let x = 0; x < w; x++) {
    const j = (Math.floor((x+.5)*columns/w) - offset + columns) % columns;
    for (const [a,b] of data.runs[j]) ctx.fillRect(x, a*h/frames, 1, (b-a)*h/frames);
  }
  ctx.globalCompositeOperation = 'source-atop';
  const shade = ctx.createLinearGradient(0, 0, 0, h);
  shade.addColorStop(0, '#ffffff30');
  shade.addColorStop(.5, '#070a2122');
  shade.addColorStop(1, '#070a2188');
  ctx.fillStyle = shade;
  ctx.fillRect(0, 0, w, h);
}

function track(button, audio, color, number) {
  button.style.setProperty('--voice', color);
  button.innerHTML = (number ? '<span class="number">'+number+'</span>' : '') +
    '<span class="orb"></span><span class="sound"><canvas></canvas><i class="cursor"></i></span>';
  return {button, audio, color, canvas:button.querySelector('canvas'), cursor:button.querySelector('i')};
}

function showSlices() {
  const trio = picked === null;
  const selection = trio ? data.trio : [picked];
  const echo = $('echo');
  $('restore').hidden = trio;
  $('callLabel').textContent = trio ? 'Breaths' : 'Slice ' + picked;
  $('echoLabel').textContent = trio ? 'Shared echo' : 'Echo';
  $('duration').textContent = ms(frames * stretch);
  $('score').classList.toggle('solo', !trio);
  $('bridge').hidden = trio;
  for (const id of ['calls','joins','pins']) $(id).replaceChildren();
  let shared;
  sources = selection.map((j, i) => {
    const tone = colors[i], {call,echo:reply,pair} = render(data.runs[j], stretch, false);
    if (!shared) shared = track(echo, reply, sea);
    const label = trio ? i + 1 : '';
    const line = document.createElement('button');
    line.className = 'track';
    line.setAttribute('aria-label', 'Play breath ' + (label || j) + ' and its echo');
    const part = track(line, call, tone, label);
    $('calls').append(line);
    const pin = document.createElement('span');
    pin.className = 'pin';
    pin.style.left = ((j+offset+.5)%columns)*100/columns + '%';
    pin.style.setProperty('--voice', tone);
    pin.style.color = tone;
    if (label) pin.innerHTML = '<b>'+label+'</b>';
    $('pins').append(pin);
    const join = document.createElementNS('http://www.w3.org/2000/svg','path');
    const y = trio ? (i+.5)*100/3 : 50;
    join.setAttribute('d','M0 '+y+' C45 '+y+' 55 50 94 50');
    join.setAttribute('stroke', tone);
    $('joins').append(join);
    Object.assign(pair[0], part, {pin,join});
    Object.assign(pair[1], shared);
    line.onclick = () => play(pair);
    return pair;
  });
  echo.onclick = () => play([shared]);
  $('length').textContent = ms(shared.audio.length);
  const n = shared.audio.length / stretch;
  $('caption').textContent = trio
    ? 'Three patterns of silence. Each leaves 19,034 instants of breath.'
    : n.toLocaleString('en-US') + ' of 37,440 instants fall inside rooms. The echo plays the same air with softened edges.';
  strip.setAttribute('aria-valuenow', selection[0]);
  strip.setAttribute('aria-valuetext', 'Slice ' + selection[0] + ' of 0 through 2047');
  drawWaves();
}
function drawWaves() {
  for (const [call] of sources) waveform(call);
  const [first, echo] = sources[0];
  const width = first.canvas.getBoundingClientRect().width;
  echo.canvas.parentElement.style.width = width * echo.audio.length / first.audio.length + 'px';
  waveform(echo);
  if (picked === null) return;

  // In the single-slice view each ribbon has the same width at both
  // ends. Slide successive intervals left by the accumulated silence.
  const bridge = $('bridge'), ctx = canvasSize(bridge);
  const w = bridge.width/frames, h = bridge.height, mid = h/2;
  const ink = ctx.createLinearGradient(0, 0, 0, h);
  ink.addColorStop(0, colors[0]);
  ink.addColorStop(1, sea);
  ctx.fillStyle = ctx.strokeStyle = ink;
  let pos = 0;
  for (const [a,b] of data.runs[picked]) {
    const end = pos + b-a;
    ctx.beginPath();
    ctx.moveTo(a*w, 0);
    ctx.bezierCurveTo(a*w, mid, pos*w, mid, pos*w, h);
    ctx.lineTo(end*w, h);
    ctx.bezierCurveTo(end*w, mid, b*w, mid, b*w, 0);
    ctx.globalAlpha = .22;
    ctx.fill();
    ctx.globalAlpha = .64;
    ctx.stroke();
    pos = end;
  }
}

function compare() {
  const sounds = render(data.runs[trial], stretch);
  const other = keepTimbre ? sounds.gated : sounds.foil;
  comparison = [sounds.call, answer ? other : sounds.echo, answer ? sounds.echo : other]
    .map((audio, i) => ({button:$(['original','a','b'][i]),audio,
      pause:i ? .62 : sounds.pair[0].pause}));
  $('explain').textContent = keepTimbre
    ? 'One version closes the gaps. The other squeezes the timing of the rooms and gaps together, keeping the same sound of air.'
    : 'Speedup demonstration. The breath between the first and last rooms plays faster, so its pitch can give it away.';
  pressed('carrier', keepTimbre);
  pressed('stars', trioOnly);
}
function newTrial() {
  stop();
  do {
    trial = trioOnly ? data.trio[Math.floor(Math.random()*3)] : Math.floor(Math.random()*columns);
  } while (!trioOnly && data.trio.includes(trial));
  answer = Math.random() < .5 ? 0 : 1;
  $('result').textContent = '';
  for (const id of ['chooseA','chooseB']) $(id).disabled = false;
  compare();
}
function view() {
  stop();
  pressed('slow', stretch === 2);
  $('mode').textContent = blind ? 'Back to listening' : 'Blind comparison';
  $('stage').hidden = blind;
  $('trials').hidden = !blind;
  $('title').innerHTML = blind ? 'Which is the <em>echo?</em>' :
    picked === null ? 'Three breaths, <em>one echo</em>' : 'A breath <em>and its echo</em>';
  $('hint').textContent = blind ? 'Listen to a breath, then two equally long replies.' :
    picked === null ? 'Tap a breath to hear its echo.' : 'The echo closes the gaps in this slice.';
  if (blind) newTrial();
  else { showSlices(); drawStrip(); }
  permalink();
}

$('play').onclick = () => {
  if ($('play').classList.contains('stop')) stop();
  else play(blind ? comparison : sources.flat());
};
$('mode').onclick = () => { blind = !blind; view(); };
$('slow').onclick = () => {
  stop();
  stretch = 3 - stretch;
  pressed('slow', stretch === 2);
  if (blind) compare();
  else showSlices();
  permalink();
};
$('restore').onclick = () => { picked = null; view(); $('play').focus({preventScroll:true}); };
$('notes').onclick = () => { stop(); $('guide').showModal(); };
$('close').onclick = () => $('guide').close();
$('another').onclick = newTrial;
$('stars').onclick = () => { trioOnly = !trioOnly; newTrial(); };
$('carrier').onclick = () => { keepTimbre = !keepTimbre; newTrial(); };
['chooseA','chooseB'].forEach((id, i) => {
  $(id).onclick = () => {
    $('result').textContent = 'You picked ' + (i ? 'B' : 'A') + '. ' +
      (answer ? 'B' : 'A') + ' closed the gaps in slice ' + trial + '.';
    $('chooseA').disabled = $('chooseB').disabled = true;
  };
});
['original','a','b'].forEach((id,i) => {
  $(id).onclick = () => play([comparison[i]]);
});

let dragging = null;
function select(j) {
  if (j === picked) return;
  const first = picked === null;
  picked = j;
  if (first) view();
  else { stop(); showSlices(); }
}
function point(e) {
  const box = strip.getBoundingClientRect();
  if (picked === null && e.clientY > box.bottom - 35) {
    const pin = data.trio.find(j =>
      Math.abs((j + offset + .5) % columns / columns * box.width - e.clientX + box.left) < 16);
    if (pin !== undefined) { select(pin); return; }
  }
  const x = Math.max(0, Math.min(columns-1,Math.floor((e.clientX-box.left)*columns/box.width)));
  select((x - offset + columns) % columns);
}
strip.onpointerdown = e => {
  if (e.button !== 0 || dragging !== null) return;
  dragging = e.pointerId;
  strip.setPointerCapture(dragging);
  stop();
};
strip.onpointermove = e => { if (dragging === e.pointerId) point(e); };
strip.onpointerup = e => {
  if (dragging !== e.pointerId) return;
  dragging = null;
  point(e);
  permalink();
  play(sources[0]);
};
strip.onlostpointercapture = () => { dragging = null; permalink(); };
strip.onkeydown = e => {
  const next = (picked ?? data.trio[0]) + (e.shiftKey ? 16 : 1) *
    (['ArrowRight','ArrowUp'].includes(e.key) ? 1 : -1);
  if (['Enter',' '].includes(e.key)) play(sources[0]);
  else if (e.key === 'Home') select(0);
  else if (e.key === 'End') select(columns - 1);
  else if (e.key.startsWith('Arrow')) select((next+columns)%columns);
  else return;
  e.preventDefault();
  permalink();
};
window.addEventListener('keydown', e => { if (e.key === 'Escape') stop(); });
window.addEventListener('pagehide', stop);
document.addEventListener('visibilitychange', () => { if (document.hidden) stop(); });
window.addEventListener('resize', () => { if (!blind) { drawWaves(); drawStrip(); } });
view();

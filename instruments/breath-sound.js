// Mono PCM. All endpoints and playback positions use the same 48 kHz clock.
const BreathSound = (() => {
  const rate = 48000, frames = 37440;

  // Two smoothed versions of the same air noise. Their difference keeps
  // most energy in the midrange, with a slow swell over the exhalation.
  const air = new Float32Array(2 * frames);
  let seed = 0x519a3caf, fast = 0, slow = 0, smooth = 0;
  for (let i = 0; i < air.length; i++) {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    const white = seed / 2147483648;
    fast += .36 * (white - fast);
    slow += .09 * (white - slow);
    smooth += .48 * (fast - slow - smooth);
    air[i] = smooth;
  }

  function gated(runs, length, stretch) {
    const samples = new Float32Array(length);
    let cursor = 0;
    for (const [start, end] of runs) {
      for (let i = start; i < end; i++) {
        const edge = Math.min(i - start, end - 1 - i);
        const gain = edge >= 96 ? 1 : .5 - .5 * Math.cos(Math.PI * edge / 96);
        const swell = .38 + .2 * Math.sin(Math.PI * cursor / (frames * stretch));
        samples[i] = 2 * air[cursor++] * gain * swell;
      }
    }
    return samples;
  }

  // Join touching runs before applying edge fades.
  function merge(runs, scale) {
    const result = [];
    let previous = 0;
    for (const [start, end] of runs) {
      if (!Number.isInteger(start) || !Number.isInteger(end) ||
          start < previous || end < start || end > frames) {
        throw new RangeError('Expected ordered, disjoint clock intervals');
      }
      previous = end;
      const a = scale(start), b = scale(end);
      if (a === b) continue;
      const last = result[result.length - 1];
      if (last && last[1] === a) last[1] = b;
      else result.push([a, b]);
    }
    return result;
  }

  // Hann-windowed sinc in output-frame units. Widen the low-pass kernel
  // in input time as compression increases. Outside the call is silence.
  function compress(call, count) {
    if (count === call.length) return call.slice();
    const result = new Float32Array(count);
    const step = call.length / count;
    for (let i = 0; i < count; i++) {
      const center = (i + .5) * step - .5;
      const first = Math.max(0, Math.ceil(center - 8 * step));
      const last = Math.min(call.length - 1, Math.floor(center + 8 * step));
      let sum = 0;
      for (let j = first; j <= last; j++) {
        const x = Math.PI * (j - center) / step;
        const sinc = x === 0 ? 1 : Math.sin(x) / x;
        sum += call[j] * sinc * (.5 + .5 * Math.cos(x / 8));
      }
      result[i] = sum / step;
    }
    return result;
  }

  function render(runs, stretch = 1, compare = true) {
    if (stretch !== 1 && stretch !== 2) throw new RangeError('Expected stretch 1 or 2');
    const length = frames * stretch;
    const occupied = merge(runs, x => x * stretch);
    const count = occupied.reduce((n, [a, b]) => n + b - a, 0);
    const call = gated(occupied, length, stretch);
    const echo = gated([[0, count]], count, stretch);
    // All sampled columns begin in a room. Measure the response delay
    // from the last room, including the silence already on the clock.
    const first = occupied.length ? occupied[0][0] : 0;
    const last = occupied.length ? occupied[occupied.length - 1][1] : 0;
    const rest = (stretch === 1 ? .85 : 1.5) - (length - last) / rate;
    const pause = stretch === 1 ? 1.15 : 1.8;
    const pair = [{audio:call, pause:rest}, {audio:echo, pause}];
    if (!compare) return {call, echo, pair};
    if (!count) return {call, echo, pair, foil:echo, gated:echo};
    // A blind comparison must not offer the silence beyond the last
    // room as a giveaway. Fit the occupied span to the echo's clock.
    const mapped = merge(runs, x => Math.round((x * stretch - first) * count / (last - first)));
    const foil = compress(call.subarray(first, last), count);
    return {call, echo, pair, foil, gated: gated(mapped, count, stretch)};
  }

  // One buffer per gesture. The display follows this clock, even when a
  // browser drops a frame. Leave more space between pairs than within one.
  function sequence(parts) {
    let size = Math.round(.1 * rate);
    const cues = parts.map(({audio, pause = 0}) => {
      const start = size, end = start + audio.length;
      size = end + Math.round(rate * pause);
      return {start, end};
    });
    const samples = new Float32Array(cues[cues.length - 1].end);
    parts.forEach(({audio}, i) => samples.set(audio, cues[i].start));
    return {samples, cues};
  }

  function player() {
    let context, active, generation = 0, available = 0;
    function stop() {
      generation++;
      if (!active) return;
      const {source, gain, start} = active;
      active = null;
      const now = context.currentTime;
      if (now < start) {
        source.stop(now);
        return;
      }
      available = now + .006;
      gain.gain.setValueAtTime(1, now);
      gain.gain.linearRampToValueAtTime(0, available);
      source.stop(available);
    }

    async function play(samples, onEnd, interrupted) {
      stop();
      const request = generation;
      if (!samples.length) {
        if (onEnd) onEnd();
        return;
      }
      if (!context || context.state === 'closed') {
        context = new (window.AudioContext || window.webkitAudioContext)();
        context.onstatechange = () => {
          if (active && context.state !== 'running') active.interrupted();
        };
      }
      // WebKit can leave resume pending indefinitely when interrupted.
      let timeout;
      try {
        await Promise.race([context.resume(), new Promise((_, reject) => {
          timeout = setTimeout(() => reject(Error('Audio did not resume')), 3000);
        })]);
      } finally {
        clearTimeout(timeout);
      }
      if (generation !== request) return;
      if (context.state !== 'running') throw Error('Audio unavailable');
      // BufferSource converts from the buffer's own rate to the device rate.
      const buffer = context.createBuffer(1, samples.length, rate);
      buffer.getChannelData(0).set(samples);
      const source = context.createBufferSource();
      const gain = context.createGain();
      source.buffer = buffer;
      source.connect(gain);
      gain.connect(context.destination);
      source.onended = () => {
        source.disconnect();
        gain.disconnect();
        if (generation !== request) return;
        active = null;
        if (onEnd) onEnd();
      };
      const start = Math.max(context.currentTime, available);
      source.start(start);
      active = {source, gain, start, length: samples.length, interrupted};
    }

    function position() {
      if (!active) return 0;
      const elapsed = Math.floor((context.currentTime - active.start) * rate);
      return Math.max(0, Math.min(active.length, elapsed));
    }
    return {play, stop, position};
  }
  return {render, player, sequence, rate, frames};
})();

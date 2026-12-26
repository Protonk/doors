// Make a plain mono PCM fallback from the published Play all buffers.
import {readFileSync, writeFileSync} from 'node:fs';
import {Buffer} from 'node:buffer';

const base = new URL('../docs/figures/', import.meta.url);
const page = readFileSync(new URL('breath.html', base), 'utf8');
const data = JSON.parse(page.split('id="data">')[1].split('</script>')[0]);
const code = page.split('/* model */')[1].split('/* controls */')[0];
const {render, sequence, rate} = new Function(code + '\nreturn BreathSound')();
const parts = data.trio.flatMap(j => render(data.runs[j], 1, false).pair);
const {samples} = sequence(parts);
const wav = Buffer.alloc(44 + samples.length * 2);
wav.write('RIFF', 0);
wav.writeUInt32LE(wav.length - 8, 4);
wav.write('WAVEfmt ', 8);
wav.writeUInt32LE(16, 16);
wav.writeUInt16LE(1, 20);
wav.writeUInt16LE(1, 22);
wav.writeUInt32LE(rate, 24);
wav.writeUInt32LE(rate * 2, 28);
wav.writeUInt16LE(2, 32);
wav.writeUInt16LE(16, 34);
wav.write('data', 36);
wav.writeUInt32LE(wav.length - 44, 40);
samples.forEach((x, i) => wav.writeInt16LE(Math.round(32767*x), 44 + 2*i));
const url = new URL('three-breaths.wav', base);
if (process.argv.includes('--check')) {
  if (!wav.equals(readFileSync(url))) throw Error('Regenerate three-breaths.wav');
} else writeFileSync(url, wav);

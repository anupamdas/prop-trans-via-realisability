// Make a downloadable single-file edition of the same page and extracted worker.
// esbuild is used only at build time. ESBUILD can point to an installed binary.
import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const docs = join(root, 'docs');
const executable = process.env.ESBUILD || 'npm';
const prefix = process.env.ESBUILD ? [] : ['exec', '--yes', '--package', 'esbuild@0.27.0', '--', 'esbuild'];

function bundle(path, options) {
  return execFileSync(executable, [...prefix, path, '--bundle', '--minify', '--target=es2020', ...options], {
    cwd: docs, encoding: 'utf8', maxBuffer: 32 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'inherit'],
  }).trim();
}

function replaceOnce(text, pattern, replacement) {
  if ((text.match(pattern) || []).length !== 1) {
    throw new Error(`Expected one ${pattern} in docs/index.html`);
  }
  return text.replace(pattern, () => replacement);
}

const style = bundle('style.css', ['--loader:.woff2=dataurl', '--loader:.svg=dataurl', '--loader:.png=dataurl']);
const app = bundle('app.js', ['--format=iife']);
const worker = bundle('worker.js', ['--format=iife']);
const workerData = JSON.stringify(worker).replace(/</g, '\\u003c');
const setupWorker = `document.documentElement.dataset.worker = URL.createObjectURL(new Blob([${workerData}], {type: 'text/javascript'}));`;
// The standalone file carries the notice for Agda's embedded runtime with it.
const license = readFileSync(join(docs, 'licenses/agda.txt'), 'utf8').replaceAll('--', '—');
const scripts = `<script type="module">\n${setupWorker}\n${app.replace(/<\/script/gi, '<\\/script')}\n</script>`;
let page = readFileSync(join(docs, 'index.html'), 'utf8');
page = replaceOnce(page, /<link\b[^>]*\bhref=["'](?:\.\/)?style\.css["'][^>]*>/gi, `<style>${style}</style>`);
page = replaceOnce(page, /<script\b[^>]*\bsrc=["'](?:\.\/)?app\.js["'][^>]*>\s*<\/script>/gi, scripts);
page = replaceOnce(page, /<\/html>/gi, `<!-- Agda compiler runtime\n${license}\n-->\n</html>`);
writeFileSync(join(docs, 'standalone.html'), page);
console.log(`Built docs/standalone.html (${Buffer.byteLength(page)} bytes)`);

const examples = {
  pw: {
    formula: [
      { title: 'Odd predicate indices', n: 3, source: 'exists i < x. R(2 * i + 1)' },
      { title: 'Successive indices', n: 4, source: 'forall i < x. (R(i) -> R(i + 1))' },
      { title: 'Nested quantifiers', n: 3, source: 'forall i < x. exists j < i. R(i + j)' },
    ],
  },
  cook: {
    formula: [
      { title: 'Successor equals two', n: 3, source: 'x + 1 = 2' },
      { title: 'A sharp existential', n: 3, source: 'exists i <= len(x). i = 1' },
      { title: 'Compare a square', n: 3, source: 'x * x < 9' },
    ],
  },
};

const proofExamples = [
  { title: 'Apply modus ponens', n: 3, source: 'K (x = x) ; (x = 0)\nREFL x\nMP 1 2' },
  { title: 'Identity implication', n: 3, source: 'ID (x = 0)' },
  { title: 'Double negation', n: 3, source: 'DNE (x = 0)' },
];
examples.pw.proof = [
  ...proofExamples,
  { title: 'Induction with an unbounded cut', n: 3, source: 'INDUCTION-DEMO' },
  { title: 'Editable induction proof', n: 2, source: `[
  ["id", "R(0)"],
  ["foldImp", 1],
  ["id", "R(1+x)"],
  ["foldImp", 3],
  ["k", "R(1+x) -> R(1+x)", "R(x) -> R(x)"],
  ["mp", 5, 4],
  ["gen", 6],
  ["ind", "R(x) -> R(x)"],
  ["mp", 8, 2],
  ["mp", 9, 7]
]` },
  { title: 'Bounded predecessor', n: 2, source: '[["pred"], ["gen", 1]]' },
];
examples.cook.proof = [
  ...proofExamples,
  { title: 'Extract a bounded witness', n: 3, source: 'WITNESS-DEMO' },
  { title: 'Bounded copy witness', n: 2, source: 'COPY-WITNESS' },
  { title: 'Editable witness refutation', n: 2, source: `{
  "witnessBits": 1,
  "matrix": "y0",
  "proof": [["tag", ["x0"]], ["tag", ["!x0"]], ["mp", 2, 1]]
}` },
  { title: 'Arithmetic witness matrix', n: 2, source: `{
  "witnessBits": 1,
  "arithmetic": "y = 0",
  "proof": [["tag", ["false"]], ["certify", ["false"]], ["mp", 1, 2]]
}` },
];

const form = document.getElementById('workbench');
const source = document.getElementById('source');
const number = document.getElementById('number');
const sampleMenu = document.getElementById('examples');
const stop = document.getElementById('stop');
const copy = document.getElementById('copy');
const status = document.getElementById('status');
const output = document.getElementById('output');
const stats = document.getElementById('stats');
const panel = document.querySelector('.result');
const kindButtons = document.querySelectorAll('[data-kind]');
const drafts = new Map();
let mode = 'pw';
let kind = 'formula';
let running = null;
let deadline;

function show(state, message, content = '', detail = '') {
  panel.dataset.state = state;
  panel.setAttribute('aria-busy', String(state === 'running'));
  status.textContent = message;
  output.textContent = content;
  stats.textContent = detail;
  copy.disabled = state !== 'done';
  copy.textContent = 'Copy';
  stop.hidden = state !== 'running';
}

function cancel() {
  clearTimeout(deadline);
  if (running) running.terminate();
  running = null;
}

function execute() {
  cancel();
  const n = number.valueAsNumber;
  if (!Number.isSafeInteger(n) || n < 0) {
    show('error', 'Input error', 'Enter a non-negative whole number within the supported integer range.');
    number.focus();
    return;
  }
  if (!source.value.trim()) {
    show('error', 'Input error', kind === 'proof' ? 'Enter a proof to translate.' : 'Enter a formula to translate.');
    source.focus();
    return;
  }
  show('running', 'Translating…');
  try {
    const bundledWorker = document.documentElement.dataset.worker;
    const worker = new Worker(bundledWorker || './worker.js', { type: bundledWorker ? 'classic' : 'module' });
    running = worker;
    deadline = setTimeout(() => {
      if (worker !== running) return;
      cancel();
      show('error', 'Time limit reached', 'This computation took over 15 seconds. Reduce the parameter or shorten the proof, then translate again.');
    }, 15000);
    worker.onmessage = ({ data }) => {
      if (worker !== running) return;
      cancel();
      if (data.ok) {
        show('done', kind === 'proof' ? 'Proof translated' : 'Formula translated', data.output, data.stats);
      } else {
        show('error', 'Translation error', data.error);
      }
    };
    worker.onerror = () => {
      if (worker !== running) return;
      cancel();
      show('error', 'Worker error', 'The translation worker could not run. Reload the page or open the standalone HTML download.');
    };
    worker.postMessage({ mode, kind, source: source.value, n });
  } catch (error) {
    cancel();
    show('error', 'Worker error', String(error.message || error));
  }
}

function saveDraft() {
  drafts.set(mode + ':' + kind, { source: source.value, n: number.value, sample: sampleMenu.value });
}

function selectExample(index) {
  const sample = examples[mode][kind][Number(index)];
  source.value = sample.source;
  number.value = String(sample.n);
  sampleMenu.value = index;
  execute();
}

function populate() {
  const options = examples[mode][kind];
  sampleMenu.replaceChildren(new Option('Custom input', 'custom'), ...options.map((s, i) => new Option(s.title, String(i))));
  sampleMenu.options[0].disabled = true;
  number.max = mode === 'pw' ? '256' : '32';
  document.getElementById('n-label').textContent = mode === 'pw' ? 'Value of x' : 'Bit width of x';
  document.getElementById('source-label').textContent = kind === 'proof' ? 'Hilbert proof instructions' : 'Arithmetic formula';
  for (const button of kindButtons) {
    button.setAttribute('aria-pressed', String(button.dataset.kind === kind));
  }
  const draft = drafts.get(mode + ':' + kind);
  if (draft) {
    source.value = draft.source;
    number.value = draft.n;
    sampleMenu.value = draft.sample;
    show('ready', 'Ready to translate');
  } else {
    selectExample('0');
  }
}

function switchTo(nextMode, nextKind) {
  if (mode === nextMode && kind === nextKind) return;
  cancel();
  saveDraft();
  mode = nextMode;
  kind = nextKind;
  populate();
}

function markEdited() {
  cancel();
  sampleMenu.value = 'custom';
  show('ready', 'Ready to translate');
}

for (const radio of document.querySelectorAll('input[name="mode"]')) {
  radio.addEventListener('change', () => switchTo(radio.value, kind));
}

for (const button of kindButtons) {
  button.addEventListener('click', () => switchTo(mode, button.dataset.kind));
}

sampleMenu.addEventListener('change', () => selectExample(sampleMenu.value));
source.addEventListener('input', markEdited);
number.addEventListener('input', markEdited);
form.addEventListener('submit', event => {
  event.preventDefault();
  execute();
});
form.addEventListener('keydown', event => {
  if (event.key === 'Enter' && (event.ctrlKey || event.metaKey)) {
    event.preventDefault();
    execute();
  }
});
stop.addEventListener('click', () => {
  cancel();
  show('ready', 'Translation stopped');
});
copy.addEventListener('click', async () => {
  const result = output.textContent;
  try {
    await navigator.clipboard.writeText(result);
    copy.textContent = 'Copied';
  } catch {
    const range = document.createRange();
    range.selectNodeContents(output);
    const selection = window.getSelection();
    selection.removeAllRanges();
    selection.addRange(range);
    output.focus();
    status.textContent = 'Output selected. Press Ctrl or ⌘ + C to copy.';
  }
});

populate();

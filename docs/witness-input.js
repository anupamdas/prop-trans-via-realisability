// This adapter parses public syntax. The extracted checker scopes bit indices,
// verifies every line, and constructs the witness circuit and its Frege proof.
import W from './generated/jAgda.WitnessInput.mjs';
import I from './generated/jAgda.Input.mjs';
import { parse, withinBudget } from './parser.js';

const raw = W.Raw;
const fals = raw.fals;
const truth = raw.arr(fals)(fals);
const neg = a => raw.arr(a)(fals);
const aliases = { '∧': '&', '∨': '|', '→': '->', '¬': '!', '⊤': 'true', '⊥': 'false' };

function bitFormula(text) {
  if (typeof text !== 'string' || !text.trim()) throw Error('Expected a bit formula as a string.');
  const pattern = /\s+|->|[!()&|¬→∧∨⊥⊤]|[a-zA-Z][a-zA-Z0-9]*|[01]/gy;
  const words = [];
  for (let pos = 0; pos < text.length; ) {
    pattern.lastIndex = pos;
    const m = pattern.exec(text);
    if (!m) throw Error('Unexpected bit-formula character at column ' + (pos + 1) + '.');
    pos = pattern.lastIndex;
    const token = m[0];
    if (token.trim()) words.push(aliases[token] || token.toLowerCase());
  }
  if (words.length > 120) throw Error('Use at most 120 tokens per bit formula in the browser.');
  let i = 0;
  function atom() {
    const token = words[i++];
    if (token === '!') return neg(atom());
    if (token === '(') {
      const a = implication();
      if (words[i++] !== ')') throw Error('Missing closing parenthesis in a bit formula.');
      return a;
    }
    if (token === 'false' || token === '0') return fals;
    if (token === 'true' || token === '1') return truth;
    const bit = /^([xy])(\d{1,3})$/.exec(token || '');
    if (bit) return (bit[1] === 'x' ? raw.input : raw.witness)(BigInt(bit[2]));
    throw Error('Expected an input bit x0, a witness bit y0, a Boolean constant, or a parenthesis.');
  }
  function conjunction() {
    let a = atom();
    while (words[i] === '&') { i++; a = neg(raw.arr(a)(neg(atom()))); }
    return a;
  }
  function disjunction() {
    let a = conjunction();
    while (words[i] === '|') { i++; a = raw.arr(neg(a))(conjunction()); }
    return a;
  }
  function implication() {
    const a = disjunction();
    if (words[i] !== '->') return a;
    i++; return raw.arr(a)(implication());
  }
  const result = implication();
  if (i !== words.length) throw Error('Unexpected bit-formula token ' + words[i] + '.');
  return result;
}

function parseLine(row) {
  if (!Array.isArray(row) || typeof row[0] !== 'string') throw Error('Expected an instruction array.');
  const [name, ...args] = row;
  const op = name.toUpperCase();
  if (op === 'TAG' || op === 'CERTIFY') {
    if (args.length !== 1 || !Array.isArray(args[0])) throw Error(op + ' takes one array of witness bits.');
    const word = args[0].map(bitFormula);
    return (op === 'TAG' ? W.Command.tagLine : W.Command.certify)(word);
  }
  if (op === 'MP') {
    if (args.length !== 2 || !args.every(i => Number.isSafeInteger(i) && i >= 1 && i <= 64))
      throw Error('MP takes two one-based line numbers.');
    return W.Command.MP(BigInt(args[0]))(BigInt(args[1]));
  }
  const arity = {K:2, S:3, DNE:1, ID:1, CASES:2};
  if (!Object.hasOwn(arity, op)) throw Error('Unknown witness proof command ' + name + '.');
  if (args.length !== arity[op]) throw Error(op + ' expects ' + arity[op] + ' bit formulas.');
  return args.reduce((f, a) => f(bitFormula(a)), W.Command[op]);
}

function compileSyntax(node) {
  if (typeof node === 'number') return BigInt(node);
  const constructor = (node.sort === 'term' ? I.Term : I.Form)[node.tag];
  return node.args.reduce((f, a) => f(compileSyntax(a)), constructor);
}

export function witnessInput(source, n) {
  try {
    const data = JSON.parse(source);
    if (!data || Array.isArray(data) || typeof data !== 'object') throw Error('Expected a witness proof object.');
    const b = data.witnessBits;
    if (!Number.isSafeInteger(b) || b < 0 || b > 8) throw Error('Use a witnessBits value from 0 to 8 in the browser.');
    if (!Array.isArray(data.proof) || !data.proof.length || data.proof.length > 32) throw Error('Use 1–32 witness proof lines in the browser.');
    if (Object.hasOwn(data, 'matrix') === Object.hasOwn(data, 'arithmetic')) throw Error('Supply exactly one of matrix and arithmetic.');
    const steps = data.proof.map((row, i) => {
      try { return parseLine(row); }
      catch (e) { throw Error('Line ' + (i + 1) + ': ' + e.message); }
    });
    if (Object.hasOwn(data, 'matrix')) {
      return W.run(BigInt(n))(BigInt(b))(bitFormula(data.matrix))(steps);
    }
    if (typeof data.arithmetic !== 'string') throw Error('The arithmetic matrix must be a formula string.');
    const f = parse(data.arithmetic, 'cook', 'formula', ['y', 'x']);
    withinBudget([f], Math.max(n, b), 'cook');
    return W.runArithmetic(BigInt(n))(BigInt(b))(compileSyntax(f))(steps);
  } catch (e) {
    if (e instanceof RangeError) return ['bad','Witness expansion exceeded the browser budget. Shorten the refutation or reduce the bit widths.'];
    return ['bad', e.message || String(e)];
  }
}

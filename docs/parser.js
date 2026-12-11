// The parser builds syntax only. Proof checking and both translations run in Agda.
const alias = new Map(Object.entries({
  '∀': 'forall', '∃': 'exists', '≤': '<=', '→': '->', '∧': '&', '∨': '|',
  '¬': '!', '⊤': 'true', '⊥': 'false', '×': '*', and: '&', or: '|', not: '!',
}));
const token = /\s+|->|<=|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()=<>+*!.;&|∀∃≤→∧∨¬⊤⊥×]/gy;
const operators = {
  '->': [1, 'imp', 'formula'], '|': [2, 'disj', 'formula'], '&': [3, 'conj', 'formula'],
  '=': [4, 'eq', 'term'], '<': [4, 'lt', 'term'],
  '+': [5, 'add', 'term'], '*': [6, 'mul', 'term'],
};
const ast = (sort, tag, ...args) => ({ sort, tag, args });
function tokenize(text) {
  const tokens = [];
  let i = 0;
  while (i < text.length) {
    token.lastIndex = i;
    const m = token.exec(text);
    if (!m) throw Error('Unrecognised character at column ' + (i + 1) + ': ' + text[i]);
    if (!/^\s+$/.test(m[0])) tokens.push({ s: alias.get(m[0]) || m[0], col: i + 1 });
    i = token.lastIndex;
    if (tokens.length > 320) throw Error('Use at most 320 tokens in one expression.');
  }
  tokens.push({ s: '', col: text.length + 1 });
  return tokens;
}

export function parse(text, mode, sort = 'formula', variables = ['x']) {
  const stream = tokenize(text);
  let i = 0;
  const peek = () => stream[i].s;
  function fail(msg) { throw Error('Column ' + stream[i].col + ': ' + msg); }
  function expect(s) { if (peek() !== s) fail('expected ' + s); i++; }
  function typed(node, t) { if (node.sort !== t) fail('expected an arithmetic ' + t); return node; }
  function expression(min, env) {
    const here = stream[i];
    const s = here.s;
    if (!s) fail('expected an expression');
    i++;
    let node;
    if (s === '(') {
      node = expression(0, env); expect(')');
    } else if (s === '!') {
      node = ast('formula', 'neg', typed(expression(4, env), 'formula'));
    } else if (s === 'forall' || s === 'exists') {
      const name = peek();
      if (!/^[A-Za-z_][A-Za-z_0-9]*$/.test(name) || ['true','false','R','succ','half','dbl','len','forall','exists'].includes(name)) fail('expected a bound variable');
      i++;
      const sharp = mode === 'cook';
      if (sharp) { expect('<='); expect('len'); expect('('); } else { expect('<'); }
      const bound = typed(expression(5, env), 'term');
      if (sharp) expect(')');
      expect('.');
      const body = typed(expression(0, [name, ...env]), 'formula');
      const tag = s === 'forall' ? (sharp ? 'allLen' : 'allB') : (sharp ? 'exLen' : 'exB');
      node = ast('formula', tag, bound, body);
    } else if (s === 'true' || s === 'false') {
      node = ast('formula', s === 'true' ? 'top' : 'bot');
    } else if (['R','succ','half','dbl'].includes(s)) {
      if (s === 'R' && mode !== 'pw') fail('R is available in Paris–Wilkie mode');
      if (s === 'half' && mode !== 'cook') fail('half is available in Cook mode');
      expect('('); const arg = typed(expression(0, env), 'term'); expect(')');
      node = s === 'R' ? ast('formula', 'rel', arg) : ast('term', s === 'succ' ? 'succT' : s, arg);
    } else if (/^\d+$/.test(s)) {
      if (s.length > 7 || Number(s) > 4096) fail('the browser accepts numerals up to 4096');
      node = ast('term', 'lit', Number(s));
    } else {
      const index = env.indexOf(s);
      if (index < 0) throw Error('Column ' + here.col + ': unknown variable or symbol ' + s);
      node = ast('term', 'var', index);
    }
    while (Object.hasOwn(operators, peek()) && operators[peek()][0] >= min) {
      const op = peek(), [prec, tag, operand] = operators[op];
      i++;
      const left = typed(node, operand);
      const right = typed(expression(prec + (op === '->' ? 0 : 1), env), operand);
      node = ast(prec > 4 ? 'term' : 'formula', tag, left, right);
    }
    return node;
  }
  const result = typed(expression(0, variables), sort);
  if (peek()) fail('unexpected ' + peek());
  return result;
}

export function parseProof(source, mode) {
  const rows = source.split(/\r?\n/).map(s => s.trim()).filter(Boolean);
  if (rows.length > 64) throw Error('Use at most 64 proof lines in the browser.');
  return rows.map((s, i) => {
    try {
      const m = /^([A-Za-z]+)\s+(.+)$/.exec(s);
      if (!m) throw Error('expected a proof command followed by arguments');
      const op = m[1].toUpperCase(), rest = m[2];
      if (op === 'MP') {
        const refs = /^(\d+)\s+(\d+)$/.exec(rest);
        if (!refs) throw Error('use MP i j, with the implication first');
        const nums = refs.slice(1).map(Number);
        if (nums.some(k => !Number.isSafeInteger(k) || k > 65535)) throw Error('invalid line reference');
        return { op, args: nums };
      }
      const count = { K: 2, S: 3, ID: 1, DNE: 1, REFL: 1 }[op];
      if (!count) throw Error('unknown proof command ' + op);
      const parts = rest.split(';');
      if (parts.length !== count) throw Error(op + ' expects ' + count + ' argument(s), separated by semicolons');
      return { op, args: parts.map(p => parse(p, mode, op === 'REFL' ? 'term' : 'formula')) };
    } catch (e) { throw Error('Line ' + (i + 1) + ': ' + e.message); }
  });
}

// Conservative resource estimates for interactive use only. Neither the
// mathematical output nor a proof-validity decision is computed here.
export function withinBudget(expressions, n, mode) {
  const max = 20000, cap = x => Math.min(x, max + 1);
  const bits = x => x ? Math.floor(Math.log2(x)) + 1 : 0;
  function cost(node, env) {
    const [a,b] = node.args, tag = node.tag;
    if (tag === 'var') return { bound: env[a] ?? n, work: 1 };
    if (tag === 'lit') return { bound: mode === 'pw' ? a : bits(a), work: 1 };
    if (tag === 'top' || tag === 'bot') return { work: 1 };
    const p = cost(a,env), u = p.bound;
    if (['allB','exB','allLen','exLen'].includes(tag)) {
      const fan = mode === 'pw' ? u : u + 1;
      if (fan > 600) throw Error('A quantified range exceeds the browser limit of 600 instances.');
      const q = cost(b,[mode === 'pw' ? Math.max(0,u-1) : bits(u), ...env]);
      return { work: cap(p.work + (fan + 1) * (q.work + 1)) };
    }
    const q = b ? cost(b,env) : {work: 0}, v=q.bound;
    let work = cap(1+p.work+q.work), bound;
    if (node.sort === 'term') {
      if (mode === 'pw') {
        bound = { add: u+v, mul: u*v, succT:u+1, dbl:2*u }[tag];
      } else {
        bound = {add:Math.max(u,v)+1, mul:2*u+v+1, succT:Math.max(u,1)+1, half:Math.max(0,u-1), dbl:u+1}[tag];
        work = cap(work + (tag==='mul' ? (u+1)*(u+v+1)*8 : bound));
        if (bound > 160) throw Error('An intermediate word exceeds the interactive width limit.');
      }
      bound = cap(bound);
    }
    return {bound,work};
  }
  const total = expressions.reduce((sum,e) => sum + cost(e,[n]).work, 0);
  if (total > max) throw Error('The estimated expansion exceeds the browser budget. Try a smaller parameter or fewer nested quantifiers.');
}

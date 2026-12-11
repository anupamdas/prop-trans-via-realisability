import G from './generated/jAgda.Playground.mjs';
import I from './generated/jAgda.Input.mjs';
import Q from './generated/jAgda.ProofInput.mjs';
import A from './generated/jAgda.Adapter.mjs';
import {witnessInput} from './witness-input.js';
import {firstOrder} from './firstorder.js';
import { parse, parseProof, withinBudget } from './parser.js';

function build(node) {
  if (typeof node === 'number') return BigInt(node);
  const ctor = (node.sort === 'term' ? I.Term : I.Form)[node.tag];
  return node.args.reduce((f, a) => f(build(a)), ctor);
}

export function translate({ mode, kind, source, n }) {
  try {
    if (!['pw','cook'].includes(mode) || !['formula','proof'].includes(kind)) throw Error('Unknown translation mode.');
    const limit = mode === 'pw' ? 256 : 32;
    if (!Number.isSafeInteger(n) || n < 0 || n > limit) throw Error('Enter an integer from 0 to ' + limit + ' for this mode.');
    if (typeof source !== 'string' || !source.trim() || source.length > 6000) throw Error('Enter between 1 and 6000 characters.');
    const parameter = BigInt(n), selected = A.Mode[mode];
    let result;
    if (kind === 'formula') {
      const f = parse(source,mode);
      withinBudget([f], n, mode);
      result = G.formula(selected)(parameter)(build(f));
    } else if (mode === 'cook' && source.trim().startsWith('{')) {
      result = witnessInput(source,n);
    } else if (mode === 'pw' && source.trim().startsWith('[')) {
      result = firstOrder(source,n,build);
    } else if (mode === 'pw' && source.trim().toUpperCase() === 'INDUCTION-DEMO') {
      if (n > 12) throw Error('Use at most 12 for the full induction trace in the browser.');
      result = ['good',G.inductionDemo(parameter)];
    } else if (mode === 'cook' && source.trim().toUpperCase() === 'COPY-WITNESS') {
      if (n > 3) throw Error('Use a width from 0 to 3 when displaying the extracted copy-witness circuit.');
      result = ['good',G.copyWitness(parameter)];
    } else if (mode === 'cook' && source.trim().toUpperCase() === 'WITNESS-DEMO') {
      if (n === 0) throw Error('Choose a positive width for this example, which uses the most significant input bit.');
      result = ['good',G.witnessDemo(parameter-1n)];
    } else {
      const cmds = parseProof(source,mode);
      withinBudget(cmds.flatMap(c => c.args.filter(a => typeof a !== 'number')),n,mode);
      // Expansion into a printed proof tree can duplicate a referenced subproof.
      const weights = [];
      for (const c of cmds) {
        const [i,j] = c.args;
        const weight = c.op === 'MP' ? 1 + (weights[i-1] || 0) + (weights[j-1] || 0) : 1;
        if (weight > 512) throw Error('The expanded proof exceeds the interactive rendering budget.');
        weights.push(weight);
      }
      const steps = cmds.map(c => c.args.reduce((f,a) => f(build(a)), Q.Command[c.op]));
      result = G.proof(selected)(parameter)(steps);
    }
    const [tag, value] = result;
    if (tag !== 'good') return {ok:false,error:value};
    if (value.length > 1000000) throw Error('Output exceeds one million characters. Try a smaller instance.');
    const lines = value.trimEnd().split('\n').length;
    return {ok:true,output:value.trimEnd(),stats:lines + (lines === 1 ? ' output line' : ' output lines')};
  } catch (err) {
    return {ok:false,error:err instanceof RangeError ? 'This instance exceeds the browser execution limit. Try a smaller parameter.' : String(err.message || err)};
  }
}
if (typeof self !== 'undefined') self.onmessage = ({data}) => self.postMessage(translate(data));

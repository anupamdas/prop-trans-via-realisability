// External concrete syntax for PWScript. The Agda checker constructs the
// source judgement, handles substitution and supplies the target derivation.
import {parse, withinBudget} from './parser.js';
import Adapter from './generated/jAgda.Adapter.mjs';
import Bridge from './generated/jAgda.PWBridge.mjs';
import Script from './generated/jAgda.PWScript.mjs';

const commands = {
  id:['idL','f'], k:['kL','ff'], s:['sL','fff'], dne:['dneL','f'],
  mp:['mpL','ii'], gen:['genL','i'], spec:['specL','it'], ind:['indL','b'],
  refl:['reflL','t'], eqsub:['eqSubL','ftt'],
  foldimp:['foldImpL','i'], unfoldimp:['unfoldImpL','i'],
  pred:['predL',''], pluszero:['plusZeroL','t'], timeszero:['timesZeroL','t'],
  unfold:['unfoldL','i'], fold:['foldL','bi'], dist:['distL','ff'], instax:['instAxL','ft'],
  numeral:['numeralL','n'], succnonzero:['succNonzeroL','t'], belowzero:['belowZeroL','t'],
  zerobelowsucc:['zeroBelowSuccL','t'], succinjective:['succInjectiveL','tt'],
  plussucc:['plusSuccL','tt'], timessucc:['timesSuccL','tt'], ltsuccelim:['ltSuccElimL','tt'],
  ltsuccintro:['ltSuccIntroL','tt'],
};
export function firstOrder(source,n,build) {
  if (n > 16) throw Error('Use a value up to 16 when expanding a first-order proof in the browser.');
  let rows;
  try { rows=JSON.parse(source); } catch { throw Error('Use a JSON array of proof instructions, with quoted command names.'); }
  if (!Array.isArray(rows) || !rows.length || rows.length > 64) throw Error('Provide between 1 and 64 proof instructions.');
  let nodes=0;
  function bounded(s,t,env) {
    if (typeof s !== 'string') throw Error('expected a string containing arithmetic syntax');
    const node=parse(s,'pw',t ? 'term' : 'formula',env);
    withinBudget([node],n,'pw');
    return (t ? Adapter.pwTerm : Adapter.pwFormula)(build(node));
  }
  function first(value,env=['x']) {
    if (++nodes > 300) throw Error('Too many first-order formula components.');
    if (typeof value === 'string') return Bridge.First.bounded(bounded(value,false,env));
    if (!Array.isArray(value) || value.length!==3) throw Error('use a bounded formula string, ["arr", A, B] or ["all", "i", A]');
    if (value[0]==='arr') return Bridge.First.arr(first(value[1],env))(first(value[2],env));
    if (value[0]==='all' && typeof value[1]==='string' && /^[A-Za-z_][A-Za-z_0-9]*$/.test(value[1]))
      return Bridge.First.all(first(value[2],[value[1],...env]));
    throw Error('invalid first-order formula constructor');
  }
  const args=rows.map((row,index)=>{
    try {
      if (!Array.isArray(row) || typeof row[0]!=='string') throw Error('expected ["command", ...]');
      const name=row[0].toLowerCase();
      if (!Object.hasOwn(commands,name)) throw Error('unknown first-order command '+row[0]);
      const [ctor,sig]=commands[name];
      if (row.length!==sig.length+1) throw Error(row[0]+' expects '+sig.length+' arguments');
      return Array.from(sig).reduce((f,kind,j)=>{
        const a=row[j+1];
        if (kind==='n') {
          if (!Number.isSafeInteger(a) || a<0 || a>256) throw Error('expected a numeral from 0 to 256');
          return f(BigInt(a));
        }
        if (kind==='i') {
          if (!Number.isSafeInteger(a) || a<1 || a>index) throw Error('expected a reference to an earlier line');
          return f(BigInt(a));
        }
        return f(kind==='f' ? first(a) : bounded(a,kind==='t',['x']));
      },Script.Command[ctor]);
    } catch(err){throw Error('Line '+(index+1)+': '+err.message);}
  });
  return Script.run(BigInt(n))(args);
}

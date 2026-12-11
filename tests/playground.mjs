import { test } from 'node:test';
import assert from 'node:assert/strict';
import { translate } from '../docs/worker.js';

function call(mode, source, n, kind='formula') {
  const r=translate({mode,kind,source,n});
  assert.equal(r.ok,true,r.error);
  return r.output;
}
// An independent evaluator for the *printed* Cook gate list. This also tests
// the renderer, wire order and the public interface of the extracted program.
function checkCircuit(text,x) {
  const gates=[];
  const ref=s=>{const i=Number(/^g(\d+)$/.exec(s)[1]); assert.ok(i<gates.length);return gates[i];};
  for(const line of text.split('\n')){
    if(line.startsWith('output = ')) return ref(line.slice(9));
    const [,id,expression]=/^g(\d+) = (.*)$/.exec(line);
    assert.equal(Number(id),gates.length);
    let value;
    if(expression==='0'||expression==='1') value=expression==='1';
    else if(expression.startsWith('x[')) value=Boolean(x & (1<<Number(/^x\[(\d+)\]$/.exec(expression)[1])));
    else if(expression.startsWith('¬')) value=!ref(expression.slice(1));
    else {const [a,op,b]=expression.split(' '), l=ref(a),r=ref(b);
      assert.ok(['∧','∨','⊕'].includes(op));value=op==='∧'?l&&r:op==='∨'?l||r:l!==r;}
    gates.push(value);
  }
  assert.fail('missing circuit output');
}

test('PW expands bounds, empty ranges, and nested variables without capture',()=>{
  assert.equal(call('pw','exists i < x. R(2*i+1)',3),'(p_1 ∨ p_3 ∨ p_5)');
  assert.equal(call('pw','exists i < 0. R(i)',4),'⊥');
  assert.equal(call('pw','forall i < 0. R(i)',4),'⊤');
  const output=call('pw','∀ i < x. ∃ x < i. R(x+i)',3);
  assert.ok(output.includes('p_2') && output.includes('p_3'));
  assert.equal(call('pw','(x+1)*2 < 8',2),'⊤');
});
test('Cook output has the stated truth table, including padded and zero-width inputs',()=>{
  const samples=[
    ['x * x < 9',x=>x*x<9], ['x+x = 6',x=>2*x===6], ['x+1 = 8',x=>x+1===8],
    ['half(dbl(x)) = x',()=>true], ['! (x = 0) -> 0 < x',()=>true],
    ['exists i <= len(x). i = 3',x=>x>=4],
    ['forall i <= len(x). i < 2',x=>x<2],
    ['exists i <= len(x). exists j <= len(i). j = 2',x=>x>=2],
  ];
  for(const width of [0,1,3]) for(const [formula,expected] of samples) {
    const output=call('cook',formula,width);
    for(let x=0;x<2**width;x++) assert.equal(checkCircuit(output,x),expected(x),formula+' at '+x);
  }
});
test('Hilbert input checks intermediate lines and constructs PW modus ponens',()=>{
  const p='K (x = x) ; (x = 0)\nREFL x\nMP 1 2';
  assert.match(call('pw',p,4,'proof'),/\(⊥ → ⊤\).*\[MP 1, 2\]/);
  const cook=call('cook',p,3,'proof');
  assert.ok(cook.includes('MP'));
  for(const source of ['MP 1 2','REFL x\nMP 1 1','ID (x=0)\nREFL x\nMP 1 2','ID (x=x)\nMP 0 1']) {
    assert.equal(translate({mode:'pw',source,kind:'proof',n:1}).ok,false,source);
  }
});
test('the induced Frege proof grows with n and proves the expected oracle instance',()=>{
  const p=call('pw','INDUCTION-DEMO',2,'proof').split('\n');
  assert.match(p.at(-1),/\(p_2 → p_2\)/);
  for(const [i,line] of p.entries()) {
    const refs=/\[MP (\d+), (\d+)\]/.exec(line);
    if(refs) for(const id of refs.slice(1)) assert.ok(+id>0 && +id<=i);
  }
});
test('the witness example executes the extracted selector and certificate',()=>{
  const s=call('cook','WITNESS-DEMO',3,'proof');
  assert.match(s,/candidate/i);assert.match(s,/\d+ (Hilbert |proof )?lines/i);
});
test('syntax errors and oversized ranges are reported by the worker',()=>{
  for(const [mode,source] of [['pw','R(y)'],['cook','R(x)'],['cook','∀ i < x. true'],['pw','exists i < 4096. true'],['pw','x+'],['pw','true & 2']]) {
    assert.equal(translate({mode,source,n:3,kind:'formula'}).ok,false,source);
  }
});

test('editable first-order predecessor and induction proofs use the extracted source interpreter',()=>{
  const ind=[
    ['id','R(0)'], ['foldImp',1], ['id','R(1+x)'], ['foldImp',3],
    ['k','R(1+x) -> R(1+x)','R(x) -> R(x)'], ['mp',5,4], ['gen',6],
    ['ind','R(x) -> R(x)'], ['mp',8,2], ['mp',9,7],
  ];
  for(const n of [0,2,3]){
    const end=call('pw',JSON.stringify(ind),n,'proof').split('\n').at(-1);
    assert.ok(end.includes('(p_'+n+' → p_'+n+')'));
  }
  assert.match(call('pw','[["pred"],["gen",1]]',1,'proof'),/conjunction|De Morgan/i);
  assert.equal(translate({mode:'pw',kind:'proof',source:'[["ind","R(x)"],["gen",4]]',n:3}).ok,false);
});
test('editable tagged witnesses reject invalid refutations and extract words from valid proofs',()=>{
  const go = data=>translate({mode:'cook',kind:'proof',source:JSON.stringify(data),n:2});
  const bit={witnessBits:1,matrix:'y0',proof:[['tag',['x0']],['tag',['!x0']],['mp',2,1]]};
  const arith={witnessBits:1,arithmetic:'y = 0',proof:[['tag',['false']],['certify',['false']],['mp',1,2]]};
  for(const a of [bit,arith]){const r=go(a);assert.equal(r.ok,true,r.error);assert.match(r.output,/selector/i);}
  for(const a of [{...bit,proof:[['tag',['x0']]]},{...bit,witnessBits:2},{...bit,proof:[['mp',2,1]]}])
    assert.equal(go(a).ok,false);
});
test('the finite arithmetic proof produces an input-dependent witness net',()=>{
  for(const n of [0,2]){
    const out=call('cook','COPY-WITNESS',n,'proof');
    assert.match(out,/y\s*=\s*x/); assert.match(out,/gate/i);
  }
});

import Identity from '../docs/generated/jAgda.WitnessIdentity.mjs';
import Witness from '../docs/generated/jAgda.Witness.mjs';
import Sigma from '../docs/generated/jAgda.Agda.Builtin.Sigma.mjs';

test('all output wires of the compiled arithmetic witness copy their input bits',()=>{
  const fin=i=>i===0?['first',null]:['next',null,fin(i-1)];
  function wire(address,count) {
    let offset=0;
    while(address[0]==='next'){offset++;address=address[2];}
    assert.equal(address[0],'first');
    const i=count-offset-1;
    assert.ok(i>=0 && i<count,'wire must point backwards');
    return i;
  }
  for(let width=0;width<=3;width++){
    const input=Array.from({length:width},(_,i)=>Witness.F.letter(BigInt(i)));
    let net=Sigma['Σ'].fst(Identity.compileCopy(input));
    const gates=[];
    while(net[0]==='put'){gates.push(net[1]);net=net[2];}
    assert.equal(net[0],'out');
    for(let x=0;x<2**width;x++){
      const values=[];
      const read=addr=>values[wire(addr,values.length)];
      for(const [op,a,b,c] of gates){
        let v;
        if(op==='source') v=a[0]==='high' || (a[0]==='pin' && Boolean(x & (1<<Number(a[1]))));
        else if(op==='imp') v=!read(a)||read(b);
        else {assert.equal(op,'cond');v=read(a)?read(b):read(c);}
        values.push(v);
      }
      const word=Array.from({length:width},(_,i)=>Number(read(net[1](fin(i))))*2**i);
      assert.equal(word.reduce((sum,bit)=>sum+bit,0),x);
    }
  }
});

import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessCompile  from "./jAgda.WitnessCompile.mjs";
import z_jAgda_WitnessCook  from "./jAgda.WitnessCook.mjs";
import z_jAgda_WitnessNet  from "./jAgda.WitnessNet.mjs";
import z_jAgda_WitnessReal  from "./jAgda.WitnessReal.mjs";
import z_jAgda_WitnessSource  from "./jAgda.WitnessSource.mjs";
import z_jAgda_WitnessTemplate  from "./jAgda.WitnessTemplate.mjs";

const exports = {};

exports["Form"] = {};
exports["Proof"] = {};
exports["NoExtra"] = {};
exports["Form"]["closedTest"] = a => ["closedTest",a];
exports["Form"]["_⊃_"] = a => b => ["_⊃_",a,b];
exports["Form"]["all"] = a => ["all",a];
exports["Form"]["weak"] = a => ["weak",a];
exports["Form"]["inst"] = a => b => ["inst",a,b];
exports["Form"]["parent"] = a => ["parent",a];
exports["Form"]["exists≤"] = a => b => ["exists≤",a,b];
exports["Form"]["matrixAt"] = a => b => c => ["matrixAt",a,b,c];
exports["neg"] = a => exports["Form"]["_⊃_"](a)(exports["Form"]["falsum"]);
exports["indAxiom"] = a => b => exports["Form"]["_⊃_"](
    exports["Form"]["inst"](z_jAgda_Cook["Term"]["lit"](0n))(exports["Form"]["exists≤"](a)(b))
  )(
    exports["Form"]["_⊃_"](
      exports["Form"]["all"](
        exports["Form"]["_⊃_"](
          exports["Form"]["parent"](exports["Form"]["exists≤"](a)(b))
        )(exports["Form"]["exists≤"](a)(b))
    ) )(
      exports["Form"]["all"](exports["Form"]["exists≤"](a)(b))
  ) );
exports["Proof"]["K"] = a => b => ["K",a,b];
exports["Proof"]["S"] = a => b => c => ["S",a,b,c];
exports["Proof"]["DN"] = a => ["DN",a];
exports["Proof"]["MP"] = a => b => c => d => ["MP",a,b,c,d];
exports["Proof"]["gen"] = a => b => ["gen",a,b];
exports["Proof"]["ui"] = a => b => ["ui",a,b];
exports["Proof"]["dist"] = a => b => ["dist",a,b];
exports["Proof"]["pind"] = a => b => ["pind",a,b];
exports["Proof"]["witnessIntro"] = a => b => c => ["witnessIntro",a,b,c];
exports["Proof"]["extra"] = a => b => ["extra",a,b];
exports["prev"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_Agda_Builtin_List["List"]["_∷_"](a)(a),
      "_∷_": (b,c) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](z_jAgda_Cook["tail"](null)(b))(c)
  } );
exports["padded"] = a => b => (a == 0n) ? z_jAgda_Witness["Word"]["ε"]
  : (
    c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => z_jAgda_Witness["Word"]["_▸_"](null)(z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["zeros"](c)),
      "_∷_": (d,e) => z_jAgda_Witness["Word"]["_▸_"](null)(d)(exports["padded"](c)(e))
  } )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["meaning"] = a => b => c => (b[0] == "falsum") ? z_jAgda_WitnessSource["Ty"]["ground"](z_jAgda_Witness["F"]["bot"])
  : (b[0] == "closedTest") ? z_jAgda_WitnessSource["Ty"]["ground"](
    z_jAgda_Cook["Interpret"]["form"](null)(exports["symOps"])(b[1])(c)
  )
  : (b[0] == "_⊃_") ? z_jAgda_WitnessSource["Ty"]["_⊃_"](exports["meaning"](a)(b[1])(c))(exports["meaning"](a)(b[2])(c))
  : (b[0] == "all") ? z_jAgda_WitnessSource["Ty"]["every"](null)(
      d => exports["meaning"](a)(b[1])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](d)(c)
  ) )
  : (b[0] == "weak") ? exports["meaning"](a)(b[1])(z_jAgda_Cook["tail"](null)(c))
  : (b[0] == "inst") ? exports["meaning"](a)(b[2])(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      z_jAgda_Cook["Interpret"]["term"](null)(exports["symOps"])(b[1])(c)
    )(c)
  )
  : (b[0] == "parent") ? exports["meaning"](a)(b[1])(exports["prev"](c))
  : (b[0] == "exists≤") ? z_jAgda_WitnessSource["NP"](null)(
    z_jAgda_WitnessCook["compileMatrix"](a)(
      z_jAgda_WitnessCook["boundedBody"](b[1])(b[2])
    )(c)
  )
  : (b[0] == "matrixAt") ? z_jAgda_WitnessSource["Ty"]["ground"](
    z_jAgda_Witness["at"](null)(
      z_jAgda_WitnessCook["compileMatrix"](a)(
        z_jAgda_WitnessCook["boundedBody"](b[1])(b[2])
      )(c)
    )(
      exports["padded"](a)(
        z_jAgda_Cook["Interpret"]["term"](null)(exports["symOps"])(b[3])(c)
  ) ) )
  : undefined;
exports["npInd"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => z_jAgda_WitnessSource["upNP"](null)(null)(null)(
    z_jAgda_WitnessReal["inductionRealiser"](a)(null)(
      exports[
      "_NameId 260 (ModuleNameHash 18087114683510471583)"
      ]["m"](a)(b)(c)(d)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
    )(
      z_jAgda_WitnessSource["downNP"](null)(null)(null)(
        z_jAgda_WitnessSource["weaken"](
          z_jAgda_WitnessSource["NP"](null)(
            exports[
            "_NameId 260 (ModuleNameHash 18087114683510471583)"
            ]["m"](a)(b)(c)(d)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(
              z_jAgda_Agda_Builtin_List["List"]["[]"]
        ) ) )(null)(null)(p => q => m(p)(j(p)(q)))(h)
    ) )(
        p => q => r => s => t => z_jAgda_WitnessSource["downNP"](null)(null)(null)(
        k(r)(u => v => s(u)(m(u)(v)))(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](p)(q)
        )(r)(u => v => v)(
          z_jAgda_WitnessSource["upNP"](null)(null)(null)(t)
    ) ) )(n)
  )(null);
exports[
"_NameId 260 (ModuleNameHash 18087114683510471583)"
] = {};
exports[
"_NameId 260 (ModuleNameHash 18087114683510471583)"
]["m"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => z_jAgda_WitnessCook["compileMatrix"](a)(
    z_jAgda_WitnessCook["boundedBody"](b)(c)
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](p)(d)
  );
exports["zeroNegative"] = a => b => c => (
    d => (c[0] == "first") ? z_jAgda_Witness["ident"](null)(
    z_jAgda_Witness["bit"](null)(z_jAgda_Witness["zeros"](b))(z_jAgda_Witness["Fin"]["first"](null))
  )
  : (c[0] == "next") ? exports["zeroNegative"](null)(d)(c[2])
  : undefined
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["Bits"] = {};
exports["Bits"]["Al"] = {};
exports["Bits"]["Al"]["addCarry"] = a => z_jAgda_Cook["Word"]["addCarry"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["Al"]["any"] = a => z_jAgda_Cook["Word"]["any"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["Al"]["borrow"] = a => z_jAgda_Cook["Word"]["borrow"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["Al"]["eqW"] = a => z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["Al"]["guard"] = a => z_jAgda_Cook["Word"]["guard"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["Al"]["mulW"] = a => z_jAgda_Cook["Word"]["mulW"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["Al"]["plusW"] = a => z_jAgda_Cook["Word"]["plusW"](null)(z_jAgda_WitnessCook["ops"](null));
exports["Bits"]["borrowNegative"] = a => b => c => d => e => f => g => h => (c == 0n) ? h
  : (
    i => exports["Bits"]["borrowNegative"](null)(null)(i)(
      j => d(
      z_jAgda_Witness["Fin"]["next"](null)(j)
  ) )(
    z_jAgda_WitnessCook["either"](null)(
      d(z_jAgda_Witness["Fin"]["first"](null))
    )(e)
  )(f)(
      j => g(
      z_jAgda_Witness["Fin"]["next"](null)(j)
  ) )(
    z_jAgda_Witness["ded"](null)(
      z_jAgda_Witness["at"](null)(
        z_jAgda_WitnessCook["either"](null)(
          d(z_jAgda_Witness["Fin"]["first"](null))
        )(e)
      )(f)
    )(z_jAgda_Witness["F"]["bot"])(
      z_jAgda_Witness["Der"]["_·_"](z_jAgda_Witness["at"](null)(e)(f))(null)(
        z_jAgda_Witness["wk"](null)(
          z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["at"](null)(e)(f))(z_jAgda_Witness["F"]["bot"])
        )(null)(h)
      )(
        z_jAgda_Witness["Der"]["_·_"](
          z_jAgda_Witness["at"](null)(
            z_jAgda_WitnessCook["inv"](null)(
              d(z_jAgda_Witness["Fin"]["first"](null))
          ) )(f)
        )(null)(
          z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
        )(
          z_jAgda_Witness["wk"](null)(
            z_jAgda_Witness["at"](null)(
              z_jAgda_WitnessCook["inv"](null)(
                d(z_jAgda_Witness["Fin"]["first"](null))
            ) )(f)
          )(null)(
            g(z_jAgda_Witness["Fin"]["first"](null))
  ) ) ) ) )
  )( (
      i => j => agdaRTS.uprimIntegerMinus(i,j)
    )(c)(1n)
  );
exports["zeroCase"] = a => b => c => z_jAgda_Witness["ded"](null)(
    z_jAgda_Witness["at"](null)(
      z_jAgda_Witness["Matrix"]["_⇛_"](
        z_jAgda_Cook["Interpret"]["form"](null)(
          z_jAgda_Cook["kit"](z_jAgda_WitnessCook["z"](null))(z_jAgda_WitnessCook["o"](null))(z_jAgda_WitnessCook["inv"](null))(
              d => e => z_jAgda_WitnessCook["inv"](null)(
              z_jAgda_Witness["Matrix"]["_⇛_"](d)(z_jAgda_WitnessCook["inv"](null)(e))
          ) )(z_jAgda_WitnessCook["either"](null))(z_jAgda_WitnessCook["parity"](null))
        )(
          z_jAgda_Cook["Formula"]["neg"](
            z_jAgda_Cook["Formula"]["lt"](
              z_jAgda_WitnessCook["liftTerm"](z_jAgda_Cook["Term"]["lit"](0n))
            )(z_jAgda_Cook["Term"]["var"](0n))
        ) )(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            z_jAgda_WitnessCook["tab"](null)(b)(z_jAgda_Witness["Matrix"]["arg"])
          )(
            z_jAgda_Cook["map"](null)(null)(
              z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
            )(c)
      ) ) )(
        z_jAgda_WitnessCook["inv"](null)(
          z_jAgda_Cook["Interpret"]["form"](null)(
            z_jAgda_Cook["kit"](z_jAgda_WitnessCook["z"](null))(z_jAgda_WitnessCook["o"](null))(z_jAgda_WitnessCook["inv"](null))(
                d => e => z_jAgda_WitnessCook["inv"](null)(
                z_jAgda_Witness["Matrix"]["_⇛_"](d)(z_jAgda_WitnessCook["inv"](null)(e))
            ) )(z_jAgda_WitnessCook["either"](null))(z_jAgda_WitnessCook["parity"](null))
          )(z_jAgda_Cook["Formula"]["top"])(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](
              z_jAgda_WitnessCook["tab"](null)(b)(z_jAgda_Witness["Matrix"]["arg"])
            )(
              z_jAgda_Cook["map"](null)(null)(
                z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
              )(c)
    ) ) ) ) )(z_jAgda_Witness["zeros"](b))
  )(
    z_jAgda_Witness["at"](null)(z_jAgda_WitnessCook["z"](null))(z_jAgda_Witness["zeros"](b))
  )(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["at"](null)(
        z_jAgda_Cook["Interpret"]["form"](null)(
          z_jAgda_Cook["kit"](z_jAgda_WitnessCook["z"](null))(z_jAgda_WitnessCook["o"](null))(z_jAgda_WitnessCook["inv"](null))(
              d => e => z_jAgda_WitnessCook["inv"](null)(
              z_jAgda_Witness["Matrix"]["_⇛_"](d)(z_jAgda_WitnessCook["inv"](null)(e))
          ) )(z_jAgda_WitnessCook["either"](null))(z_jAgda_WitnessCook["parity"](null))
        )(z_jAgda_Cook["Formula"]["top"])(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            z_jAgda_WitnessCook["tab"](null)(b)(z_jAgda_Witness["Matrix"]["arg"])
          )(
            z_jAgda_Cook["map"](null)(null)(
              z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
            )(c)
      ) ) )(z_jAgda_Witness["zeros"](b))
    )(null)(
      z_jAgda_Witness["Der"]["_·_"](
        z_jAgda_Witness["at"](null)(
          z_jAgda_Cook["Interpret"]["form"](null)(
            z_jAgda_Cook["kit"](z_jAgda_WitnessCook["z"](null))(z_jAgda_WitnessCook["o"](null))(z_jAgda_WitnessCook["inv"](null))(
                d => e => z_jAgda_WitnessCook["inv"](null)(
                z_jAgda_Witness["Matrix"]["_⇛_"](d)(z_jAgda_WitnessCook["inv"](null)(e))
            ) )(z_jAgda_WitnessCook["either"](null))(z_jAgda_WitnessCook["parity"](null))
          )(
            z_jAgda_Cook["Formula"]["neg"](
              z_jAgda_Cook["Formula"]["lt"](
                z_jAgda_WitnessCook["liftTerm"](z_jAgda_Cook["Term"]["lit"](0n))
              )(z_jAgda_Cook["Term"]["var"](0n))
          ) )(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](
              z_jAgda_WitnessCook["tab"](null)(b)(z_jAgda_Witness["Matrix"]["arg"])
            )(
              z_jAgda_Cook["map"](null)(null)(
                z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
              )(c)
        ) ) )(z_jAgda_Witness["zeros"](b))
      )(null)(
        z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
      )(
        z_jAgda_Witness["wk"](null)(
          z_jAgda_Witness["at"](null)(
            z_jAgda_Cook["Interpret"]["form"](null)(
              z_jAgda_Cook["kit"](z_jAgda_WitnessCook["z"](null))(z_jAgda_WitnessCook["o"](null))(z_jAgda_WitnessCook["inv"](null))(
                  d => e => z_jAgda_WitnessCook["inv"](null)(
                  z_jAgda_Witness["Matrix"]["_⇛_"](d)(z_jAgda_WitnessCook["inv"](null)(e))
              ) )(z_jAgda_WitnessCook["either"](null))(z_jAgda_WitnessCook["parity"](null))
            )(
              z_jAgda_Cook["Formula"]["neg"](
                z_jAgda_Cook["Formula"]["lt"](
                  z_jAgda_WitnessCook["liftTerm"](z_jAgda_Cook["Term"]["lit"](0n))
                )(z_jAgda_Cook["Term"]["var"](0n))
            ) )(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                z_jAgda_WitnessCook["tab"](null)(b)(z_jAgda_Witness["Matrix"]["arg"])
              )(
                z_jAgda_Cook["map"](null)(null)(
                  z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
                )(c)
          ) ) )(z_jAgda_Witness["zeros"](b))
        )(null)(
          exports[
          "_NameId 372 (ModuleNameHash 18087114683510471583)"
          ]["guard"](null)(b)(null)
    ) ) )(
      z_jAgda_Witness["ident"](null)(
        z_jAgda_Witness["at"](null)(z_jAgda_WitnessCook["z"](null))(z_jAgda_Witness["zeros"](b))
  ) ) );
exports[
"_NameId 372 (ModuleNameHash 18087114683510471583)"
] = {};
exports[
"_NameId 372 (ModuleNameHash 18087114683510471583)"
]["guard"] = a => b => c => exports["Bits"]["borrowNegative"](null)(null)(b)(z_jAgda_Witness["Matrix"]["arg"])(z_jAgda_WitnessCook["z"](null))(z_jAgda_Witness["zeros"](b))(exports["zeroNegative"](null)(b))(
    z_jAgda_Witness["ident"](null)(
      z_jAgda_Witness["at"](null)(z_jAgda_WitnessCook["z"](null))(z_jAgda_Witness["zeros"](b))
  ) );
exports["zeroPadded"] = a => b => c => (d => e => agdaRTS.primSeq(d,e))(b)(exports["zeroCase"](null)(b)(c));
exports["translate"] = a => b => c => d => e => f => (e[0] == "K") ? (b[0] == "_⊃_") ? (g => h => agdaRTS.primSeq(g,h))(b[2])(
    z_jAgda_WitnessSource["Proof"]["K'"](null)(null)
  )
  : undefined
  : (e[0] == "S") ? (b[0] == "_⊃_") ? (b[1][0] == "_⊃_") ? (g => h => agdaRTS.primSeq(g,h))(b[1][2])(
    z_jAgda_WitnessSource["Proof"]["S'"](null)(null)(null)
  )
  : undefined
  : undefined
  : (e[0] == "DN") ? (b[0] == "_⊃_") ? (b[1][0] == "_⊃_") ? (g => h => agdaRTS.primSeq(g,h))(b[1][1])(
    z_jAgda_WitnessSource["Proof"]["DN'"](null)
  )
  : undefined
  : undefined
  : (e[0] == "MP") ? z_jAgda_WitnessSource["Proof"]["MP"](exports["meaning"](c)(e[1])(f))(null)(
    exports["translate"](null)(exports["Form"]["_⊃_"](e[1])(b))(c)(d)(e[3])(f)
  )(
    exports["translate"](null)(e[1])(c)(d)(e[4])(f)
  )
  : (e[0] == "gen") ? (b[0] == "all") ? z_jAgda_WitnessSource["Proof"]["generalise"](null)(null)(
      g => exports["translate"](null)(b[1])(c)(d)(e[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(f)
  ) )
  : undefined
  : (e[0] == "ui") ? (b[0] == "_⊃_") ? (g => h => agdaRTS.primSeq(g,h))(b[1])(
    (b[2][0] == "inst") ? z_jAgda_WitnessSource["Proof"]["instantiate"](null)(null)(
      z_jAgda_Cook["Interpret"]["term"](null)(exports["symOps"])(b[2][1])(f)
    )
    : undefined
  )
  : undefined
  : (e[0] == "dist") ? (b[0] == "_⊃_") ? (b[1][0] == "all") ? (b[1][1][0] == "_⊃_") ? (g => h => agdaRTS.primSeq(g,h))(b[1][1][1])(
    z_jAgda_WitnessSource["Proof"]["dist"](null)(null)(null)
  )
  : undefined
  : undefined
  : undefined
  : (e[0] == "pind") ? (b[0] == "_⊃_") ? (b[1][0] == "inst") ? (b[1][2][0] == "exists≤") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      g => exports["npInd"](c)(b[1][2][1])(b[1][2][2])(f)(null)
  )
  : undefined
  : undefined
  : undefined
  : (e[0] == "truth") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      g => z_jAgda_WitnessSource["up"](
      z_jAgda_Witness["ident"](null)(z_jAgda_Witness["F"]["bot"])
  ) )
  : (e[0] == "zeroEq") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      g => z_jAgda_WitnessSource["up"](
      z_jAgda_Witness["ident"](null)(
        z_jAgda_Cook["Word"]["any"](null)(
          z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
          )(
              h => z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["F"]["bot"])
          )(
              h => i => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["neg"](i))
          ) )(
              h => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](h))
          )(
              h => i => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](h))(i)
              )(
                z_jAgda_Witness["neg"](
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["neg"](
                      z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["neg"](i))
        ) ) ) ) ) ) )(
          z_jAgda_Cook["Interpret"]["term"](null)(
            z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
              z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
            )(
                h => z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["F"]["bot"])
            )(
                h => i => z_jAgda_Witness["neg"](
                z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["neg"](i))
            ) )(
                h => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](h))
            )(
                h => i => z_jAgda_Witness["neg"](
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](h))(i)
                )(
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["neg"](
                      z_jAgda_Witness["neg"](
                        z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["neg"](i))
          ) ) ) ) ) ) )(z_jAgda_Cook["Term"]["lit"](0n))(f)
  ) ) ) )
  : (e[0] == "witnessIntro") ? (b[0] == "_⊃_") ? (b[1][0] == "matrixAt") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      g => h => i => j => z_jAgda_WitnessSource["upNP"](null)(null)(null)(
      z_jAgda_WitnessReal["reflectExists"](null)(null)(
        exports[
        "_NameId 506 (ModuleNameHash 18087114683510471583)"
        ]["m"](null)(c)(null)(b[1][1])(b[1][2])(null)(f)
      )(
        z_jAgda_Agda_Builtin_Sigma["_,_"](
          exports["padded"](c)(
            z_jAgda_Cook["Interpret"]["term"](null)(exports["symOps"])(b[1][3])(f)
        ) )(
          z_jAgda_WitnessSource["Up"]["down"](j)
  ) ) ) )
  : undefined
  : undefined
  : (e[0] == "zeroMatrix") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      g => z_jAgda_WitnessSource["up"](exports["zeroPadded"](null)(c)(f))
  )
  : (e[0] == "extra") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(d(b)(e[2])(f))
  : undefined;
exports[
"_NameId 506 (ModuleNameHash 18087114683510471583)"
] = {};
exports[
"_NameId 506 (ModuleNameHash 18087114683510471583)"
]["m"] = a => b => c => d => e => f => g => z_jAgda_WitnessCook["compileMatrix"](b)(
    z_jAgda_WitnessCook["boundedBody"](d)(e)
  )(g);
exports["witness"] = a => b => c => d => e => f => g => z_jAgda_WitnessCook["arithmeticWitness"](null)(b)(c)(d)(
      h => z_jAgda_Agda_Builtin_List["List"]["_∷_"](h)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(
    exports["translate"](null)(
      exports["Form"]["all"](exports["Form"]["exists≤"](c)(d))
    )(b)(e)(f)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(g);
exports["pureWitness"] = a => b => c => exports["witness"](null)(a)(b)(c)(null);
exports["exampleAt"] = a => exports["pureWitness"](a)(z_jAgda_Cook["Term"]["lit"](0n))(z_jAgda_Cook["Formula"]["top"])(exports["closedExample"]);
exports["external"] = a => z_jAgda_WitnessCompile["Port"]["external"](z_jAgda_WitnessNet["Pin"]["pin"](a));
exports["emptyWires"] = a => undefined;
exports["dagWitness"] = a => b => c => d => e => f => g => (
    h => (
    i => z_jAgda_Agda_Builtin_Sigma["_,_"](
    z_jAgda_WitnessCompile["wordNet"](null)(b)(exports["external"])(h)
  )(i)
  )(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(
            z_jAgda_WitnessCook["compileMatrix"](b)(
              z_jAgda_WitnessCook["boundedBody"](c)(d)
            )(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
          ) ) )(
            z_jAgda_Witness["select"](b)(
              z_jAgda_WitnessCook["compileMatrix"](b)(
                z_jAgda_WitnessCook["boundedBody"](c)(d)
              )(
                z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) ) )(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(
                z_jAgda_WitnessReal["probe"](null)(null)(
                  z_jAgda_WitnessCook["compileMatrix"](b)(
                    z_jAgda_WitnessCook["boundedBody"](c)(d)
                  )(
                    z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                      z_jAgda_Agda_Builtin_List["List"]["[]"]
                ) ) )(
                  z_jAgda_WitnessSource["downNP"](null)(null)(null)(
                    z_jAgda_WitnessSource["interpret"](
                      z_jAgda_WitnessSource["Ty"]["every"](null)(
                          i => z_jAgda_WitnessSource["NP"](null)(
                          z_jAgda_WitnessCook["compileMatrix"](b)(
                            z_jAgda_WitnessCook["boundedBody"](c)(d)
                          )(
                            z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(
                              z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) ) ) ) )(
                      exports["translate"](null)(
                        exports["Form"]["all"](exports["Form"]["exists≤"](c)(d))
                      )(b)(e)(f)(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) )(null)(null)(i => j => j)(g)
    ) ) ) ) ) ) ) )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(
            z_jAgda_WitnessCook["compileMatrix"](b)(
              z_jAgda_WitnessCook["boundedBody"](c)(d)
            )(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
          ) ) )(
            z_jAgda_Witness["select"](b)(
              z_jAgda_WitnessCook["compileMatrix"](b)(
                z_jAgda_WitnessCook["boundedBody"](c)(d)
              )(
                z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) ) )(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(
                z_jAgda_WitnessReal["probe"](null)(null)(
                  z_jAgda_WitnessCook["compileMatrix"](b)(
                    z_jAgda_WitnessCook["boundedBody"](c)(d)
                  )(
                    z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                      z_jAgda_Agda_Builtin_List["List"]["[]"]
                ) ) )(
                  z_jAgda_WitnessSource["downNP"](null)(null)(null)(
                    z_jAgda_WitnessSource["interpret"](
                      z_jAgda_WitnessSource["Ty"]["every"](null)(
                          i => z_jAgda_WitnessSource["NP"](null)(
                          z_jAgda_WitnessCook["compileMatrix"](b)(
                            z_jAgda_WitnessCook["boundedBody"](c)(d)
                          )(
                            z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(
                              z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) ) ) ) )(
                      exports["translate"](null)(
                        exports["Form"]["all"](exports["Form"]["exists≤"](c)(d))
                      )(b)(e)(f)(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) )(null)(null)(i => j => j)(g)
      ) ) ) ) ) ) )(z_jAgda_Witness["F"]["bot"])(
        z_jAgda_Witness["replay"](null)(null)(null)(
          z_jAgda_WitnessCook["compileMatrix"](b)(
            z_jAgda_WitnessCook["boundedBody"](c)(d)
          )(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
              z_jAgda_Agda_Builtin_List["List"]["[]"]
        ) ) )(z_jAgda_Witness["F"]["bot"])(
          z_jAgda_WitnessReal["probe"](null)(null)(
            z_jAgda_WitnessCook["compileMatrix"](b)(
              z_jAgda_WitnessCook["boundedBody"](c)(d)
            )(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
          ) ) )(
            z_jAgda_WitnessSource["downNP"](null)(null)(null)(
              z_jAgda_WitnessSource["interpret"](
                z_jAgda_WitnessSource["Ty"]["every"](null)(
                    i => z_jAgda_WitnessSource["NP"](null)(
                    z_jAgda_WitnessCook["compileMatrix"](b)(
                      z_jAgda_WitnessCook["boundedBody"](c)(d)
                    )(
                      z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
              ) ) ) ) )(
                exports["translate"](null)(
                  exports["Form"]["all"](exports["Form"]["exists≤"](c)(d))
                )(b)(e)(f)(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
              ) )(null)(null)(i => j => j)(g)
        ) ) )(z_jAgda_Witness["Extend"]["old"])(
          z_jAgda_Witness["refuteCandidate"](b)(null)(
            z_jAgda_WitnessCook["compileMatrix"](b)(
              z_jAgda_WitnessCook["boundedBody"](c)(d)
            )(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
          ) ) )(
            z_jAgda_Witness["uses"](null)(null)(null)(null)(
              z_jAgda_WitnessReal["probe"](null)(null)(
                z_jAgda_WitnessCook["compileMatrix"](b)(
                  z_jAgda_WitnessCook["boundedBody"](c)(d)
                )(
                  z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
                    z_jAgda_Agda_Builtin_List["List"]["[]"]
              ) ) )(
                z_jAgda_WitnessSource["downNP"](null)(null)(null)(
                  z_jAgda_WitnessSource["interpret"](
                    z_jAgda_WitnessSource["Ty"]["every"](null)(
                        i => z_jAgda_WitnessSource["NP"](null)(
                        z_jAgda_WitnessCook["compileMatrix"](b)(
                          z_jAgda_WitnessCook["boundedBody"](c)(d)
                        )(
                          z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(
                            z_jAgda_Agda_Builtin_List["List"]["[]"]
                  ) ) ) ) )(
                    exports["translate"](null)(
                      exports["Form"]["all"](exports["Form"]["exists≤"](c)(d))
                    )(b)(e)(f)(
                      z_jAgda_Agda_Builtin_List["List"]["[]"]
                  ) )(null)(null)(i => j => j)(g)
  ) ) ) ) ) ) ) )
  )(
    z_jAgda_Witness["select"](b)(
      z_jAgda_WitnessCook["compileMatrix"](b)(
        z_jAgda_WitnessCook["boundedBody"](c)(d)
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
    ) ) )(
      z_jAgda_Witness["uses"](null)(null)(null)(null)(
        z_jAgda_WitnessReal["probe"](null)(null)(
          z_jAgda_WitnessCook["compileMatrix"](b)(
            z_jAgda_WitnessCook["boundedBody"](c)(d)
          )(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(
              z_jAgda_Agda_Builtin_List["List"]["[]"]
        ) ) )(
          z_jAgda_WitnessSource["downNP"](null)(null)(null)(
            z_jAgda_WitnessSource["interpret"](
              z_jAgda_WitnessSource["Ty"]["every"](null)(
                  h => z_jAgda_WitnessSource["NP"](null)(
                  z_jAgda_WitnessCook["compileMatrix"](b)(
                    z_jAgda_WitnessCook["boundedBody"](c)(d)
                  )(
                    z_jAgda_Agda_Builtin_List["List"]["_∷_"](h)(
                      z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) ) ) ) )(
              exports["translate"](null)(
                exports["Form"]["all"](exports["Form"]["exists≤"](c)(d))
              )(b)(e)(f)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) )(null)(null)(h => i => i)(g)
  ) ) ) ) );
exports[
"_NameId 718 (ModuleNameHash 18087114683510471583)"
] = {};
exports[
"_NameId 718 (ModuleNameHash 18087114683510471583)"
]["cast"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => n;
exports["boundWidth"] = a => b => z_jAgda_Cook["len"](null)(
    z_jAgda_Cook["Interpret"]["term"](null)(exports["symOps"])(a)(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](b)(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) );
exports["compileWitness"] = a => b => c => d => e => f => exports["dagWitness"](null)(exports["boundWidth"](b)(f))(b)(c)(d(exports["boundWidth"](b)(f)))(e)(f);
exports["Form"]["falsum"] = ["falsum"];
exports["Proof"]["truth"] = ["truth"];
exports["Proof"]["zeroEq"] = ["zeroEq"];
exports["Proof"]["zeroMatrix"] = ["zeroMatrix"];
exports["symOps"] = z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
    z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
  )(z_jAgda_Witness["neg"])(
      a => b => z_jAgda_Witness["neg"](
      z_jAgda_Witness["F"]["_⇒_"](a)(z_jAgda_Witness["neg"](b))
  ) )(
      a => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](a))
  )(
      a => b => z_jAgda_Witness["neg"](
      z_jAgda_Witness["F"]["_⇒_"](
        z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](a))(b)
      )(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["neg"](
            z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](a)(z_jAgda_Witness["neg"](b))
  ) ) ) ) ) );
exports["Sym"] = {};
exports["Sym"]["fold"] = z_jAgda_Cook["Interpret"]["fold"](null)(exports["symOps"]);
exports["Sym"]["form"] = z_jAgda_Cook["Interpret"]["form"](null)(exports["symOps"]);
exports["Sym"]["fromBit"] = z_jAgda_Cook["Interpret"]["fromBit"](null)(exports["symOps"]);
exports["Sym"]["guarded"] = z_jAgda_Cook["Interpret"]["guarded"](null)(exports["symOps"]);
exports["Sym"]["join"] = z_jAgda_Cook["Interpret"]["join"](null)(exports["symOps"]);
exports["Sym"]["neutral"] = z_jAgda_Cook["Interpret"]["neutral"](null)(exports["symOps"]);
exports["Sym"]["number"] = z_jAgda_Cook["Interpret"]["number"](null)(exports["symOps"]);
exports["Sym"]["term"] = z_jAgda_Cook["Interpret"]["term"](null)(exports["symOps"]);
exports["closedExample"] = exports["Proof"]["gen"](null)(
    exports["Proof"]["MP"](
      exports["Form"]["matrixAt"](z_jAgda_Cook["Term"]["lit"](0n))(z_jAgda_Cook["Formula"]["top"])(z_jAgda_Cook["Term"]["lit"](0n))
    )(null)(
      exports["Proof"]["witnessIntro"](null)(null)(null)
    )(exports["Proof"]["zeroMatrix"])
);
;export default exports;

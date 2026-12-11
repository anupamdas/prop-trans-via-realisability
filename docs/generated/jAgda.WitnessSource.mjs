import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessReal  from "./jAgda.WitnessReal.mjs";

const exports = {};

exports["Ty"] = {};
exports["Proof"] = {};
exports["Ty"]["ground"] = a => ["ground",a];
exports["Ty"]["_⊃_"] = a => b => ["_⊃_",a,b];
exports["Ty"]["every"] = a => b => ["every",a,b];
exports["¬'_"] = a => exports["Ty"]["_⊃_"](a)(exports["⊥'"]);
exports["Up"] = {};
exports["Up"]["down"] = a => (a[0] == "up") ? a[1]
  : undefined;
exports["up"] = a => ["up",a];
exports["weaken"] = a => b => c => d => e => (a[0] == "ground") ? (e[0] == "up") ? exports["up"](
    z_jAgda_Witness["rename"](null)(null)(a[1])(d)(e[1])
  )
  : undefined
  : (a[0] == "_⊃_") ? (
    f => g => h => e(f)(i => j => g(i)(d(i)(j)))(h)
  )
  : (a[0] == "every") ? (
    f => g => h => e(f)(i => j => g(i)(d(i)(j)))(h)
  )
  : undefined;
exports["stability"] = a => b => c => (a[0] == "ground") ? exports["up"](
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](z_jAgda_Witness["neg"](a[1]))
    )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(z_jAgda_Witness["neg"](a[1]))(z_jAgda_Witness["F"]["bot"])(
        exports["Up"]["down"](
          c(null)(z_jAgda_Witness["Extend"]["old"])(
              d => e => f => exports["up"](
              z_jAgda_Witness["Der"]["_·_"](a[1])(null)(
                z_jAgda_Witness["Der"]["hyp"](null)(
                  e(
                    z_jAgda_Witness["F"]["_⇒_"](a[1])(z_jAgda_Witness["F"]["bot"])
                  )(z_jAgda_Witness["Extend"]["here"])
              ) )(exports["Up"]["down"](f))
  ) ) ) ) ) )
  : (a[0] == "_⊃_") ? (
    d => e => f => exports["stability"](a[2])(null)(
      g => h => i => c(g)(j => k => h(j)(e(j)(k)))(
        j => k => l => i(j)(k)(
        l(j)(m => n => n)(
          exports["weaken"](a[1])(null)(null)(m => n => k(m)(h(m)(n)))(f)
  ) ) ) )
  )
  : (a[0] == "every") ? (
    d => e => f => exports["stability"](a[2](f))(null)(
      g => h => i => c(g)(j => k => h(j)(e(j)(k)))(
        j => k => l => i(j)(k)(l(j)(m => n => n)(f))
  ) )
  )
  : undefined;
exports["NP"] = a => b => exports["¬'_"](
    exports["Ty"]["every"](null)(
        c => exports["¬'_"](
        exports["Ty"]["ground"](z_jAgda_Witness["at"](null)(b)(c))
  ) ) );
exports["downNP"] = a => b => c => d => e => f => g => exports["Up"]["down"](
    d(e)(f)(
        h => i => j => k => l => m => exports["up"](
        g(h)(i)(j)(k)(l)(exports["Up"]["down"](m))
  ) ) );
exports["upNP"] = a => b => c => d => e => f => g => exports["up"](
    d(e)(f)(
        h => i => j => k => l => m => exports["Up"]["down"](g(h)(i)(j)(k)(l)(exports["up"](m)))
  ) );
exports["PIND"] = a => b => exports["Ty"]["_⊃_"](
    exports["NP"](null)(
      b(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )(
    exports["Ty"]["_⊃_"](
      exports["Ty"]["every"](null)(
          c => exports["Ty"]["every"](null)(
            d => exports["Ty"]["_⊃_"](exports["NP"](null)(b(d)))(
            exports["NP"](null)(
              b(
                z_jAgda_Agda_Builtin_List["List"]["_∷_"](c)(d)
    ) ) ) ) ) )(
      exports["Ty"]["every"](null)(c => exports["NP"](null)(b(c)))
  ) );
exports["pind"] = a => b => c => d => e => f => g => h => i => j => k => l => m => exports["upNP"](null)(null)(null)(
    z_jAgda_WitnessReal["inductionRealiser"](a)(null)(c)(
      exports["downNP"](null)(null)(null)(
        exports["weaken"](
          exports["NP"](null)(
            c(
              z_jAgda_Agda_Builtin_List["List"]["[]"]
        ) ) )(null)(null)(n => o => k(n)(h(n)(o)))(f)
    ) )(
        n => o => p => q => r => exports["downNP"](null)(null)(null)(
        i(p)(s => t => q(s)(k(s)(t)))(n)(p)(s => t => t)(o)(p)(s => t => t)(exports["upNP"](null)(null)(null)(r))
    ) )(l)
  )(null);
exports["Proof"]["K'"] = a => b => ["K'",a,b];
exports["Proof"]["S'"] = a => b => c => ["S'",a,b,c];
exports["Proof"]["DN'"] = a => ["DN'",a];
exports["Proof"]["MP"] = a => b => c => d => ["MP",a,b,c,d];
exports["Proof"]["generalise"] = a => b => c => ["generalise",a,b,c];
exports["Proof"]["instantiate"] = a => b => c => ["instantiate",a,b,c];
exports["Proof"]["dist"] = a => b => c => ["dist",a,b,c];
exports["Proof"]["binaryInduction"] = a => b => ["binaryInduction",a,b];
exports["Proof"]["interpretedAxiom"] = a => b => ["interpretedAxiom",a,b];
exports["interpret"] = a => b => c => (b[0] == "K'") ? (a[0] == "_⊃_") ? (d => e => agdaRTS.primSeq(d,e))(a[2])(
      d => e => f => g => h => i => exports["weaken"](a[1])(null)(null)(h)(f)
  )
  : undefined
  : (b[0] == "S'") ? (a[0] == "_⊃_") ? (a[1][0] == "_⊃_") ? (d => e => agdaRTS.primSeq(d,e))(a[1][2])(
      d => e => f => g => h => i => j => k => l => f(j)(m => n => k(m)(h(m)(n)))(l)(j)(m => n => n)(i(j)(k)(l))
  )
  : undefined
  : undefined
  : (b[0] == "DN'") ? (a[0] == "_⊃_") ? (a[1][0] == "_⊃_") ? (a[1][1][0] == "_⊃_") ? (
    d => e => f => exports["stability"](a[1][1][1])(null)(f)
  )
  : undefined
  : undefined
  : undefined
  : (b[0] == "MP") ? exports["interpret"](exports["Ty"]["_⊃_"](b[1])(a))(b[3])(null)(c)(d => e => e)(
    exports["interpret"](b[1])(b[4])(null)
  )
  : (b[0] == "generalise") ? (a[0] == "every") ? (
    d => e => f => exports["interpret"](a[2](f))(b[3](f))(null)
  )
  : undefined
  : (b[0] == "instantiate") ? (a[0] == "_⊃_") ? (d => e => agdaRTS.primSeq(d,e))(a[1])(
      d => e => f => f(d)(g => h => h)(b[3])
  )
  : undefined
  : (b[0] == "dist") ? (a[0] == "_⊃_") ? (d => e => agdaRTS.primSeq(d,e))(a[1])(
    (a[2][0] == "_⊃_") ? (d => e => agdaRTS.primSeq(d,e))(a[2][2])(
        d => e => f => g => h => i => j => k => l => f(j)(m => n => k(m)(h(m)(n)))(l)(j)(m => n => n)(
        exports["weaken"](a[2][1])(null)(null)(k)(i)
    ) )
    : undefined
  )
  : undefined
  : (b[0] == "binaryInduction") ? (
    d => exports["pind"](b[1])(null)(b[2])(null)
  )
  : (b[0] == "interpretedAxiom") ? b[2](c)
  : undefined;
exports["witnessTheorem"] = a => b => c => d => e => z_jAgda_WitnessReal["readExists"](b)(null)(c(e))(
    exports["downNP"](null)(null)(null)(
      exports["interpret"](
        exports["Ty"]["every"](null)(f => exports["NP"](null)(c(f)))
      )(d)(null)(null)(f => g => g)(e)
  ) );
exports["⊥'"] = exports["Ty"]["ground"](z_jAgda_Witness["F"]["bot"]);

;export default exports;

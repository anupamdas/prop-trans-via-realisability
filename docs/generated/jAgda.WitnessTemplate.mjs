import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessNet  from "./jAgda.WitnessNet.mjs";
import z_jAgda_WitnessReal  from "./jAgda.WitnessReal.mjs";

const exports = {};

exports["sub"] = a => b => (b[0] == "bot") ? b
  : (b[0] == "letter") ? a(b[1])
  : (b[0] == "_⇒_") ? z_jAgda_Witness["F"]["_⇒_"](exports["sub"](a)(b[1]))(exports["sub"](a)(b[2]))
  : (b[0] == "mux") ? z_jAgda_Witness["F"]["mux"](exports["sub"](a)(b[1]))(exports["sub"](a)(b[2]))(exports["sub"](a)(b[3]))
  : undefined;
exports["subWord"] = a => b => c => (c[0] == "ε") ? c
  : (c[0] == "_▸_") ? z_jAgda_Witness["Word"]["_▸_"](null)(exports["sub"](b)(c[2]))(exports["subWord"](null)(b)(c[3]))
  : undefined;
exports["subAx"] = a => b => c => (c[0] == "K") ? (a[0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[2])(
    z_jAgda_Witness["Axiom"]["K"](null)(null)
  )
  : undefined
  : (c[0] == "S") ? (a[0] == "_⇒_") ? (a[1][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[1][2])(
    z_jAgda_Witness["Axiom"]["S"](null)(null)(null)
  )
  : undefined
  : undefined
  : (c[0] == "DN") ? (a[0] == "_⇒_") ? (a[1][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[1][1])(z_jAgda_Witness["Axiom"]["DN"](null))
  : undefined
  : undefined
  : (c[0] == "cases") ? (a[0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[1])(
    z_jAgda_Witness["Axiom"]["cases"](null)(null)
  )
  : undefined
  : (c[0] == "zipImp") ? (a[0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[1])(
    (a[2][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[2][1])(
      z_jAgda_Witness["Axiom"]["zipImp"](null)(null)(null)(null)
    )
    : undefined
  )
  : undefined
  : (c[0] == "yes₁") ? (a[0] == "_⇒_") ? (a[2][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[2][1])(
    z_jAgda_Witness["Axiom"]["yes₁"](null)(null)(null)
  )
  : undefined
  : undefined
  : (c[0] == "yes₂") ? (a[0] == "_⇒_") ? (a[2][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[2][2])(
    z_jAgda_Witness["Axiom"]["yes₂"](null)(null)(null)
  )
  : undefined
  : undefined
  : (c[0] == "no₁") ? (a[0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[1])(
    (a[2][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[2][1])(
      z_jAgda_Witness["Axiom"]["no₁"](null)(null)(null)
    )
    : undefined
  )
  : undefined
  : (c[0] == "no₂") ? (a[0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[1])(
    (a[2][0] == "_⇒_") ? (d => e => agdaRTS.primSeq(d,e))(a[2][2])(
      z_jAgda_Witness["Axiom"]["no₂"](null)(null)(null)
    )
    : undefined
  )
  : undefined
  : undefined;
exports["subProof"] = a => b => c => d => e => f => (f[0] == "hyp") ? z_jAgda_Witness["Der"]["hyp"](null)(e(c)(f[2]))
  : (f[0] == "ax") ? z_jAgda_Witness["Der"]["ax"](null)(exports["subAx"](c)(null)(f[2]))
  : (f[0] == "_·_") ? z_jAgda_Witness["Der"]["_·_"](exports["sub"](d)(f[1]))(null)(
    exports["subProof"](null)(null)(z_jAgda_Witness["F"]["_⇒_"](f[1])(c))(d)(e)(f[3])
  )(
    exports["subProof"](null)(null)(f[1])(d)(e)(f[4])
  )
  : (f[0] == "name") ? z_jAgda_Witness["Der"]["name"](exports["sub"](d)(f[1]))(null)(
    exports["subProof"](null)(null)(f[1])(d)(e)(f[3])
  )(
    exports["subProof"](null)(null)(c)(d)(
      exports[
      "_NameId 110 (ModuleNameHash 14748656386266363850)"
      ]["ext"](null)(null)(null)(null)(e)(null)(null)(null)
    )(f[4])
  )
  : undefined;
exports[
"_NameId 110 (ModuleNameHash 14748656386266363850)"
] = {};
exports[
"_NameId 110 (ModuleNameHash 14748656386266363850)"
]["ext"] = a => b => c => d => e => f => g => h => i => j => (j[0] == "here") ? j
  : (j[0] == "old") ? z_jAgda_Witness["Extend"]["old"](null)(e(i)(j[2]))
  : undefined;
exports["Template"] = {};
exports["Template"]["premise"] = a => (a[0] == "record") ? a[1]
  : undefined;
exports["Template"]["conclusion"] = a => (a[0] == "record") ? a[2]
  : undefined;
exports["Template"]["certificate"] = a => (a[0] == "record") ? a[3]
  : undefined;
exports["Template"]["fill"] = a => (a[0] == "record") ? a[4]
  : undefined;
exports["Template"]["fixesContext"] = a => (a[0] == "record") ? a[5]
  : undefined;
exports["Template"]["record"] = a => b => c => d => e => f => g => ["record",a,b,c,d,e,f,g];
exports["specialise"] = a => b => c => d => e => f => g => h => exports["subProof"](null)(null)(
    z_jAgda_Witness["F"]["_⇒_"](exports["Template"]["premise"](e))(exports["Template"]["conclusion"](e))
  )(
    exports["Template"]["fill"](e)(f)(g)(h)
  )(
    exports["Template"]["fixesContext"](e)(f)(g)(h)
  )(exports["Template"]["certificate"](e));
exports["certifyTemplate"] = a => b => c => d => e => f => g => h => i => z_jAgda_WitnessNet["certify"](null)(b)(null)(d)(e)(f)(g)(h)(
    exports["specialise"](null)(null)(null)(null)(i)
  );
exports["genericStep"] = a => b => c => d => e => (
    f => (
    g => z_jAgda_Agda_Builtin_Sigma["_,_"](f)(
    z_jAgda_Witness["ded"](null)(c)(z_jAgda_Witness["at"](null)(d)(f))(g)
  )
  )(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(d)(
            z_jAgda_Witness["select"](a)(d)(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(
                z_jAgda_WitnessReal["probe"](null)(null)(d)(e)
    ) ) ) ) ) )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(d)(
            z_jAgda_Witness["select"](a)(d)(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(
                z_jAgda_WitnessReal["probe"](null)(null)(d)(e)
      ) ) ) ) )(z_jAgda_Witness["F"]["bot"])(
        z_jAgda_Witness["replay"](null)(null)(null)(d)(z_jAgda_Witness["F"]["bot"])(
          z_jAgda_WitnessReal["probe"](null)(null)(d)(e)
        )(z_jAgda_Witness["Extend"]["old"])(
          z_jAgda_Witness["refuteCandidate"](a)(null)(d)(
            z_jAgda_Witness["uses"](null)(null)(null)(null)(
              z_jAgda_WitnessReal["probe"](null)(null)(d)(e)
  ) ) ) ) ) )
  )(
    z_jAgda_Witness["select"](a)(d)(
      z_jAgda_Witness["uses"](null)(null)(null)(null)(
        z_jAgda_WitnessReal["probe"](null)(null)(d)(e)
) ) );
;export default exports;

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
import z_jAgda_WitnessFinite  from "./jAgda.WitnessFinite.mjs";
import z_jAgda_WitnessNet  from "./jAgda.WitnessNet.mjs";
import z_jAgda_WitnessReal  from "./jAgda.WitnessReal.mjs";
import z_jAgda_WitnessSource  from "./jAgda.WitnessSource.mjs";

const exports = {};

exports["induct"] = a => b => c => d => e => f => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    f,
    {
      "[]": () => z_jAgda_WitnessReal["readExists"](a(f))(null)(b(f))(d),
      "_∷_": (g,h) => (
        i => (i[0] == "_,_") ? (
        j => (
        k => z_jAgda_Agda_Builtin_Sigma["_,_"](j)(
        z_jAgda_Witness["Der"]["name"](
          z_jAgda_Witness["at"](null)(b(h))(i[1])
        )(null)(i[2])(k)
      )
      )(
        z_jAgda_Witness["Der"]["_·_"](
          z_jAgda_Witness["neg"](
            z_jAgda_Witness["neg"](
              z_jAgda_Witness["at"](null)(b(f))(
                z_jAgda_Witness["select"](a(f))(b(f))(
                  z_jAgda_Witness["uses"](null)(null)(null)(null)(
                    z_jAgda_WitnessReal["probe"](null)(null)(b(f))(
                      e(g)(h)(null)(z_jAgda_Witness["Extend"]["old"])(
                        z_jAgda_WitnessReal["reflectExists"](null)(null)(b(h))(
                          z_jAgda_Agda_Builtin_Sigma["_,_"](i[1])(
                            z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
        ) ) ) ) ) ) ) ) ) )(null)(
          z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
        )(
          z_jAgda_Witness["ded"](null)(
            z_jAgda_Witness["neg"](
              z_jAgda_Witness["at"](null)(b(f))(
                z_jAgda_Witness["select"](a(f))(b(f))(
                  z_jAgda_Witness["uses"](null)(null)(null)(null)(
                    z_jAgda_WitnessReal["probe"](null)(null)(b(f))(
                      e(g)(h)(null)(z_jAgda_Witness["Extend"]["old"])(
                        z_jAgda_WitnessReal["reflectExists"](null)(null)(b(h))(
                          z_jAgda_Agda_Builtin_Sigma["_,_"](i[1])(
                            z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
          ) ) ) ) ) ) ) ) )(z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["replay"](null)(null)(null)(b(f))(z_jAgda_Witness["F"]["bot"])(
              z_jAgda_WitnessReal["probe"](null)(null)(b(f))(
                e(g)(h)(null)(z_jAgda_Witness["Extend"]["old"])(
                  z_jAgda_WitnessReal["reflectExists"](null)(null)(b(h))(
                    z_jAgda_Agda_Builtin_Sigma["_,_"](i[1])(
                      z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
            ) ) ) ) )(z_jAgda_Witness["Extend"]["old"])(
              z_jAgda_Witness["refuteCandidate"](a(f))(null)(b(f))(
                z_jAgda_Witness["uses"](null)(null)(null)(null)(
                  z_jAgda_WitnessReal["probe"](null)(null)(b(f))(
                    e(g)(h)(null)(z_jAgda_Witness["Extend"]["old"])(
                      z_jAgda_WitnessReal["reflectExists"](null)(null)(b(h))(
                        z_jAgda_Agda_Builtin_Sigma["_,_"](i[1])(
                          z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
      ) ) ) ) ) ) ) ) ) )
      )(
        z_jAgda_Witness["select"](a(f))(b(f))(
          z_jAgda_Witness["uses"](null)(null)(null)(null)(
            z_jAgda_WitnessReal["probe"](null)(null)(b(f))(
              e(g)(h)(null)(z_jAgda_Witness["Extend"]["old"])(
                z_jAgda_WitnessReal["reflectExists"](null)(null)(b(h))(
                  z_jAgda_Agda_Builtin_Sigma["_,_"](i[1])(
                    z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
      ) ) ) ) ) ) )
      : undefined
      )(
        exports["induct"](a)(b)(null)(d)(e)(h)
  ) } );
exports["width"] = a => b => z_jAgda_Cook["len"](null)(
    z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_WitnessFinite["symOps"])(a)(b)
  );
exports["meaning"] = a => b => (a[0] == "falsum") ? z_jAgda_WitnessSource["Ty"]["ground"](z_jAgda_Witness["F"]["bot"])
  : (a[0] == "closedTest") ? z_jAgda_WitnessSource["Ty"]["ground"](
    z_jAgda_Cook["Interpret"]["form"](null)(z_jAgda_WitnessFinite["symOps"])(a[1])(b)
  )
  : (a[0] == "_⊃_") ? z_jAgda_WitnessSource["Ty"]["_⊃_"](exports["meaning"](a[1])(b))(exports["meaning"](a[2])(b))
  : (a[0] == "all") ? z_jAgda_WitnessSource["Ty"]["every"](null)(
      c => exports["meaning"](a[1])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](c)(b)
  ) )
  : (a[0] == "weak") ? exports["meaning"](a[1])(z_jAgda_Cook["tail"](null)(b))
  : (a[0] == "inst") ? exports["meaning"](a[2])(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_WitnessFinite["symOps"])(a[1])(b)
    )(b)
  )
  : (a[0] == "parent") ? exports["meaning"](a[1])(z_jAgda_WitnessFinite["prev"](b))
  : (a[0] == "exists≤") ? z_jAgda_WitnessSource["NP"](null)(
    z_jAgda_WitnessCook["compileMatrix"](exports["width"](a[1])(b))(
      z_jAgda_WitnessCook["boundedBody"](a[1])(a[2])
    )(b)
  )
  : (a[0] == "matrixAt") ? z_jAgda_WitnessSource["Ty"]["ground"](
    z_jAgda_Witness["at"](null)(
      z_jAgda_WitnessCook["compileMatrix"](exports["width"](a[1])(b))(
        z_jAgda_WitnessCook["boundedBody"](a[1])(a[2])
      )(b)
    )(
      z_jAgda_WitnessFinite["padded"](exports["width"](a[1])(b))(
        z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_WitnessFinite["symOps"])(a[3])(b)
  ) ) )
  : undefined;
exports["pind"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_WitnessSource["upNP"](null)(null)(null)(
    z_jAgda_WitnessReal["reflectExists"](null)(null)(
      exports[
      "_NameId 172 (ModuleNameHash 170568126687897948)"
      ]["m"](a)(b)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(m)
    )(
      exports["induct"](
        exports[
        "_NameId 172 (ModuleNameHash 170568126687897948)"
        ]["w"](a)(null)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
      )(
        exports[
        "_NameId 172 (ModuleNameHash 170568126687897948)"
        ]["m"](a)(b)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
      )(null)(
        z_jAgda_WitnessSource["downNP"](null)(null)(null)(
          z_jAgda_WitnessSource["weaken"](
            z_jAgda_WitnessSource["NP"](null)(
              exports[
              "_NameId 172 (ModuleNameHash 170568126687897948)"
              ]["m"](a)(b)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
          ) ) )(null)(null)(o => p => l(o)(i(o)(p)))(g)
      ) )(
          o => p => q => r => s => z_jAgda_WitnessSource["downNP"](null)(null)(null)(
          j(q)(t => u => r(t)(l(t)(u)))(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](o)(p)
          )(q)(t => u => u)(
            z_jAgda_WitnessSource["upNP"](null)(null)(null)(s)
      ) ) )(m)
  ) )(null);
exports[
"_NameId 172 (ModuleNameHash 170568126687897948)"
] = {};
exports[
"_NameId 172 (ModuleNameHash 170568126687897948)"
]["w"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => exports["width"](a)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](o)(c)
  );
exports[
"_NameId 172 (ModuleNameHash 170568126687897948)"
]["m"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => z_jAgda_WitnessCook["compileMatrix"](
    exports[
    "_NameId 172 (ModuleNameHash 170568126687897948)"
    ]["w"](a)(null)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(o)
  )(
    z_jAgda_WitnessCook["boundedBody"](a)(b)
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](o)(c)
  );
exports["interpret"] = a => b => c => d => e => (d[0] == "K") ? (b[0] == "_⊃_") ? (f => g => agdaRTS.primSeq(f,g))(b[2])(
    z_jAgda_WitnessSource["Proof"]["K'"](null)(null)
  )
  : undefined
  : (d[0] == "S") ? (b[0] == "_⊃_") ? (b[1][0] == "_⊃_") ? (f => g => agdaRTS.primSeq(f,g))(b[1][2])(
    z_jAgda_WitnessSource["Proof"]["S'"](null)(null)(null)
  )
  : undefined
  : undefined
  : (d[0] == "DN") ? (b[0] == "_⊃_") ? (b[1][0] == "_⊃_") ? (f => g => agdaRTS.primSeq(f,g))(b[1][1])(
    z_jAgda_WitnessSource["Proof"]["DN'"](null)
  )
  : undefined
  : undefined
  : (d[0] == "MP") ? z_jAgda_WitnessSource["Proof"]["MP"](exports["meaning"](d[1])(e))(null)(
    exports["interpret"](null)(
      z_jAgda_WitnessFinite["Form"]["_⊃_"](d[1])(b)
    )(c)(d[3])(e)
  )(
    exports["interpret"](null)(d[1])(c)(d[4])(e)
  )
  : (d[0] == "gen") ? (b[0] == "all") ? z_jAgda_WitnessSource["Proof"]["generalise"](null)(null)(
      f => exports["interpret"](null)(b[1])(c)(d[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(e)
  ) )
  : undefined
  : (d[0] == "ui") ? (b[0] == "_⊃_") ? (f => g => agdaRTS.primSeq(f,g))(b[1])(
    (b[2][0] == "inst") ? z_jAgda_WitnessSource["Proof"]["instantiate"](null)(null)(
      z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_WitnessFinite["symOps"])(b[2][1])(e)
    )
    : undefined
  )
  : undefined
  : (d[0] == "dist") ? (b[0] == "_⊃_") ? (b[1][0] == "all") ? (b[1][1][0] == "_⊃_") ? (f => g => agdaRTS.primSeq(f,g))(b[1][1][1])(
    z_jAgda_WitnessSource["Proof"]["dist"](null)(null)(null)
  )
  : undefined
  : undefined
  : undefined
  : (d[0] == "pind") ? (b[0] == "_⊃_") ? (b[1][0] == "inst") ? (b[1][2][0] == "exists≤") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      f => exports["pind"](b[1][2][1])(b[1][2][2])(e)(null)
  )
  : undefined
  : undefined
  : undefined
  : (d[0] == "truth") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      f => z_jAgda_WitnessSource["up"](
      z_jAgda_Witness["ident"](null)(z_jAgda_Witness["F"]["bot"])
  ) )
  : (d[0] == "zeroEq") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      f => z_jAgda_WitnessSource["up"](
      z_jAgda_Witness["ident"](null)(
        z_jAgda_Cook["Word"]["any"](null)(
          z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
          )(
              g => z_jAgda_Witness["F"]["_⇒_"](g)(z_jAgda_Witness["F"]["bot"])
          )(
              g => h => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](g)(z_jAgda_Witness["neg"](h))
          ) )(
              g => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](g))
          )(
              g => h => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](g))(h)
              )(
                z_jAgda_Witness["neg"](
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["neg"](
                      z_jAgda_Witness["F"]["_⇒_"](g)(z_jAgda_Witness["neg"](h))
        ) ) ) ) ) ) )(
          z_jAgda_Cook["Interpret"]["term"](null)(
            z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
              z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
            )(
                g => z_jAgda_Witness["F"]["_⇒_"](g)(z_jAgda_Witness["F"]["bot"])
            )(
                g => h => z_jAgda_Witness["neg"](
                z_jAgda_Witness["F"]["_⇒_"](g)(z_jAgda_Witness["neg"](h))
            ) )(
                g => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](g))
            )(
                g => h => z_jAgda_Witness["neg"](
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](g))(h)
                )(
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["neg"](
                      z_jAgda_Witness["neg"](
                        z_jAgda_Witness["F"]["_⇒_"](g)(z_jAgda_Witness["neg"](h))
          ) ) ) ) ) ) )(z_jAgda_Cook["Term"]["lit"](0n))(e)
  ) ) ) )
  : (d[0] == "witnessIntro") ? (b[0] == "_⊃_") ? (b[1][0] == "matrixAt") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      f => g => h => i => z_jAgda_WitnessSource["upNP"](null)(null)(null)(
      z_jAgda_WitnessReal["reflectExists"](null)(null)(
        exports[
        "_NameId 290 (ModuleNameHash 170568126687897948)"
        ]["m"](null)(null)(b[1][1])(b[1][2])(null)(e)
      )(
        z_jAgda_Agda_Builtin_Sigma["_,_"](
          z_jAgda_WitnessFinite["padded"](exports["width"](b[1][1])(e))(
            z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_WitnessFinite["symOps"])(b[1][3])(e)
        ) )(
          z_jAgda_WitnessSource["Up"]["down"](i)
  ) ) ) )
  : undefined
  : undefined
  : (d[0] == "zeroMatrix") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(
      f => z_jAgda_WitnessSource["up"](
      z_jAgda_WitnessFinite["zeroPadded"](null)(
        exports["width"](z_jAgda_Cook["Term"]["lit"](0n))(e)
      )(e)
  ) )
  : (d[0] == "extra") ? z_jAgda_WitnessSource["Proof"]["interpretedAxiom"](null)(c(b)(d[2])(e))
  : undefined;
exports[
"_NameId 290 (ModuleNameHash 170568126687897948)"
] = {};
exports[
"_NameId 290 (ModuleNameHash 170568126687897948)"
]["m"] = a => b => c => d => e => f => z_jAgda_WitnessCook["compileMatrix"](exports["width"](c)(f))(
    z_jAgda_WitnessCook["boundedBody"](c)(d)
  )(f);
exports["compile"] = a => b => c => d => e => f => (
    g => (
    h => z_jAgda_Agda_Builtin_Sigma["_,_"](
    z_jAgda_WitnessCompile["wordNet"](null)(
      z_jAgda_Cook["len"](null)(
        z_jAgda_Cook["Interpret"]["term"](null)(
          z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
          )(
              i => z_jAgda_Witness["F"]["_⇒_"](i)(z_jAgda_Witness["F"]["bot"])
          )(
              i => j => z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](i)(
                z_jAgda_Witness["F"]["_⇒_"](j)(z_jAgda_Witness["F"]["bot"])
            ) )(z_jAgda_Witness["F"]["bot"])
          )(
              i => z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](i)(z_jAgda_Witness["F"]["bot"])
          ) )(
              i => j => z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](i)(z_jAgda_Witness["F"]["bot"])
                )(j)
              )(
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](
                    z_jAgda_Witness["F"]["_⇒_"](
                      z_jAgda_Witness["F"]["_⇒_"](i)(
                        z_jAgda_Witness["F"]["_⇒_"](j)(z_jAgda_Witness["F"]["bot"])
                    ) )(z_jAgda_Witness["F"]["bot"])
                  )(z_jAgda_Witness["F"]["bot"])
                )(z_jAgda_Witness["F"]["bot"])
            ) )(z_jAgda_Witness["F"]["bot"])
        ) )(b)(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
            z_jAgda_Agda_Builtin_List["List"]["[]"]
    ) ) ) )(z_jAgda_WitnessFinite["external"])(g)
  )(h)
  )(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(
            exports[
            "_NameId 338 (ModuleNameHash 170568126687897948)"
            ]["m"](null)(b)(c)(null)(null)(f)
          )(
            z_jAgda_Witness["select"](
              exports["width"](b)(
                z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) ) )(
              exports[
              "_NameId 338 (ModuleNameHash 170568126687897948)"
              ]["m"](null)(b)(c)(null)(null)(f)
            )(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(
                z_jAgda_WitnessReal["probe"](null)(null)(
                  exports[
                  "_NameId 338 (ModuleNameHash 170568126687897948)"
                  ]["m"](null)(b)(c)(null)(null)(f)
                )(
                  z_jAgda_WitnessSource["downNP"](null)(null)(null)(
                    z_jAgda_WitnessSource["interpret"](
                      exports["meaning"](
                        z_jAgda_WitnessFinite["Form"]["all"](
                          z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                      ) )(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) )(
                      exports["interpret"](null)(
                        z_jAgda_WitnessFinite["Form"]["all"](
                          z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                      ) )(d)(e)(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) )(null)(null)(h => i => i)(f)
    ) ) ) ) ) ) ) )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(
            exports[
            "_NameId 338 (ModuleNameHash 170568126687897948)"
            ]["m"](null)(b)(c)(null)(null)(f)
          )(
            z_jAgda_Witness["select"](
              exports["width"](b)(
                z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) ) )(
              exports[
              "_NameId 338 (ModuleNameHash 170568126687897948)"
              ]["m"](null)(b)(c)(null)(null)(f)
            )(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(
                z_jAgda_WitnessReal["probe"](null)(null)(
                  exports[
                  "_NameId 338 (ModuleNameHash 170568126687897948)"
                  ]["m"](null)(b)(c)(null)(null)(f)
                )(
                  z_jAgda_WitnessSource["downNP"](null)(null)(null)(
                    z_jAgda_WitnessSource["interpret"](
                      exports["meaning"](
                        z_jAgda_WitnessFinite["Form"]["all"](
                          z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                      ) )(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) )(
                      exports["interpret"](null)(
                        z_jAgda_WitnessFinite["Form"]["all"](
                          z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                      ) )(d)(e)(
                        z_jAgda_Agda_Builtin_List["List"]["[]"]
                    ) )(null)(null)(h => i => i)(f)
      ) ) ) ) ) ) )(z_jAgda_Witness["F"]["bot"])(
        z_jAgda_Witness["replay"](null)(null)(null)(
          exports[
          "_NameId 338 (ModuleNameHash 170568126687897948)"
          ]["m"](null)(b)(c)(null)(null)(f)
        )(z_jAgda_Witness["F"]["bot"])(
          z_jAgda_WitnessReal["probe"](null)(null)(
            exports[
            "_NameId 338 (ModuleNameHash 170568126687897948)"
            ]["m"](null)(b)(c)(null)(null)(f)
          )(
            z_jAgda_WitnessSource["downNP"](null)(null)(null)(
              z_jAgda_WitnessSource["interpret"](
                exports["meaning"](
                  z_jAgda_WitnessFinite["Form"]["all"](
                    z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                ) )(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
              ) )(
                exports["interpret"](null)(
                  z_jAgda_WitnessFinite["Form"]["all"](
                    z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                ) )(d)(e)(
                  z_jAgda_Agda_Builtin_List["List"]["[]"]
              ) )(null)(null)(h => i => i)(f)
        ) ) )(z_jAgda_Witness["Extend"]["old"])(
          z_jAgda_Witness["refuteCandidate"](
            exports["width"](b)(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
          ) ) )(null)(
            exports[
            "_NameId 338 (ModuleNameHash 170568126687897948)"
            ]["m"](null)(b)(c)(null)(null)(f)
          )(
            z_jAgda_Witness["uses"](null)(null)(null)(null)(
              z_jAgda_WitnessReal["probe"](null)(null)(
                exports[
                "_NameId 338 (ModuleNameHash 170568126687897948)"
                ]["m"](null)(b)(c)(null)(null)(f)
              )(
                z_jAgda_WitnessSource["downNP"](null)(null)(null)(
                  z_jAgda_WitnessSource["interpret"](
                    exports["meaning"](
                      z_jAgda_WitnessFinite["Form"]["all"](
                        z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                    ) )(
                      z_jAgda_Agda_Builtin_List["List"]["[]"]
                  ) )(
                    exports["interpret"](null)(
                      z_jAgda_WitnessFinite["Form"]["all"](
                        z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
                    ) )(d)(e)(
                      z_jAgda_Agda_Builtin_List["List"]["[]"]
                  ) )(null)(null)(h => i => i)(f)
  ) ) ) ) ) ) ) )
  )(
    z_jAgda_Witness["select"](
      exports["width"](b)(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
    ) ) )(
      exports[
      "_NameId 338 (ModuleNameHash 170568126687897948)"
      ]["m"](null)(b)(c)(null)(null)(f)
    )(
      z_jAgda_Witness["uses"](null)(null)(null)(null)(
        z_jAgda_WitnessReal["probe"](null)(null)(
          exports[
          "_NameId 338 (ModuleNameHash 170568126687897948)"
          ]["m"](null)(b)(c)(null)(null)(f)
        )(
          z_jAgda_WitnessSource["downNP"](null)(null)(null)(
            z_jAgda_WitnessSource["interpret"](
              exports["meaning"](
                z_jAgda_WitnessFinite["Form"]["all"](
                  z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
              ) )(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) )(
              exports["interpret"](null)(
                z_jAgda_WitnessFinite["Form"]["all"](
                  z_jAgda_WitnessFinite["Form"]["exists≤"](b)(c)
              ) )(d)(e)(
                z_jAgda_Agda_Builtin_List["List"]["[]"]
            ) )(null)(null)(g => h => h)(f)
  ) ) ) ) );
exports[
"_NameId 338 (ModuleNameHash 170568126687897948)"
] = {};
exports[
"_NameId 338 (ModuleNameHash 170568126687897948)"
]["m"] = a => b => c => d => e => f => z_jAgda_WitnessCook["compileMatrix"](
    exports["width"](b)(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )(
    z_jAgda_WitnessCook["boundedBody"](b)(c)
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) );
exports[
"_NameId 364 (ModuleNameHash 170568126687897948)"
] = {};
exports[
"_NameId 364 (ModuleNameHash 170568126687897948)"
]["e"] = a => b => c => d => e => f => g => h => z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  );
exports[
"_NameId 364 (ModuleNameHash 170568126687897948)"
]["m"] = a => b => c => d => e => f => g => h => z_jAgda_WitnessCook["compileMatrix"](
    exports["width"](b)(
      exports[
      "_NameId 364 (ModuleNameHash 170568126687897948)"
      ]["e"](null)(null)(null)(null)(null)(f)(null)(null)
  ) )(
    z_jAgda_WitnessCook["boundedBody"](b)(c)
  )(
    exports[
    "_NameId 364 (ModuleNameHash 170568126687897948)"
    ]["e"](null)(null)(null)(null)(null)(f)(null)(null)
  );
exports[
"_NameId 364 (ModuleNameHash 170568126687897948)"
]["cast"] = a => b => c => d => e => f => g => h => i => j => k => l => l;

;export default exports;

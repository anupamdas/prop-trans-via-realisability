import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Adapter  from "./jAgda.Adapter.mjs";
import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Maybe  from "./jAgda.Agda.Builtin.Maybe.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";
import z_jAgda_ProofInput  from "./jAgda.ProofInput.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessCook  from "./jAgda.WitnessCook.mjs";
import z_jAgda_WitnessDemo  from "./jAgda.WitnessDemo.mjs";
import z_jAgda_WitnessReal  from "./jAgda.WitnessReal.mjs";

const exports = {};

exports["Raw"] = {};
exports["Command"] = {};
exports["Verdict"] = {};
exports["Raw"]["input"] = a => ["input",a];
exports["Raw"]["witness"] = a => ["witness",a];
exports["Raw"]["arr"] = a => b => ["arr",a,b];
exports["Command"]["tagLine"] = a => ["tagLine",a];
exports["Command"]["certify"] = a => ["certify",a];
exports["Command"]["K"] = a => b => ["K",a,b];
exports["Command"]["CASES"] = a => b => ["CASES",a,b];
exports["Command"]["S"] = a => b => c => ["S",a,b,c];
exports["Command"]["DNE"] = a => ["DNE",a];
exports["Command"]["ID"] = a => ["ID",a];
exports["Command"]["MP"] = a => b => ["MP",a,b];
exports["fin"] = a => b => (a == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  : (
    c => (b == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](z_jAgda_Witness["Fin"]["first"](null))
  : (
    d => (
    e => (e[0] == "just") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Witness["Fin"]["next"](null)(e[1])
  )
  : (e[0] == "nothing") ? e
  : undefined
  )(exports["fin"](c)(d))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["_>>=_"] = a => b => c => d => (c[0] == "good") ? d(c[1])
  : (c[0] == "bad") ? c
  : undefined;
exports["parameter"] = a => b => (
    c => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    c,
    {
      "false": () => z_jAgda_ProofInput["Result"]["bad"](
        "input-bit index outside the selected width"
      ),
      "true": () => z_jAgda_ProofInput["Result"]["good"](z_jAgda_Witness["F"]["letter"](b))
  } )
  )( (
      c => d => agdaRTS.uprimIntegerLessThan(c,d)
    )(b)(a)
  );
exports["ground"] = a => b => (b[0] == "fals") ? z_jAgda_ProofInput["Result"]["good"](z_jAgda_Witness["F"]["bot"])
  : (b[0] == "input") ? exports["parameter"](a)(b[1])
  : (b[0] == "witness") ? z_jAgda_ProofInput["Result"]["bad"](
    "witness bits may occur only in the matrix"
  )
  : (b[0] == "arr") ? exports["_>>=_"](null)(null)(exports["ground"](a)(b[1]))(
      c => exports["_>>=_"](null)(null)(exports["ground"](a)(b[2]))(
        d => z_jAgda_ProofInput["Result"]["good"](z_jAgda_Witness["F"]["_⇒_"](c)(d))
  ) )
  : undefined;
exports["matrix"] = a => b => c => (c[0] == "fals") ? z_jAgda_ProofInput["Result"]["good"](
    z_jAgda_Witness["Matrix"]["fixed"](z_jAgda_Witness["F"]["bot"])
  )
  : (c[0] == "input") ? exports["_>>=_"](null)(null)(exports["parameter"](a)(c[1]))(
      d => z_jAgda_ProofInput["Result"]["good"](z_jAgda_Witness["Matrix"]["fixed"](d))
  )
  : (c[0] == "witness") ? (
    d => (d[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](
    z_jAgda_Witness["Matrix"]["arg"](d[1])
  )
  : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    "witness-bit index outside witnessBits"
  )
  : undefined
  )(exports["fin"](b)(c[1]))
  : (c[0] == "arr") ? exports["_>>=_"](null)(null)(exports["matrix"](a)(b)(c[1]))(
      d => exports["_>>=_"](null)(null)(exports["matrix"](a)(b)(c[2]))(
        e => z_jAgda_ProofInput["Result"]["good"](
        z_jAgda_Witness["Matrix"]["_⇛_"](d)(e)
  ) ) )
  : undefined;
exports["word"] = a => b => c => (
    d => (b == 0n) ? (
    e => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => z_jAgda_ProofInput["Result"]["good"](z_jAgda_Witness["Word"]["ε"]),
      "_∷_": (f,g) => e()
  } )
  )(() => d())
  : (
    e => (
    f => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => f(),
      "_∷_": (g,h) => exports["_>>=_"](null)(null)(exports["ground"](a)(g))(
          i => exports["_>>=_"](null)(null)(exports["word"](a)(e)(h))(
            j => z_jAgda_ProofInput["Result"]["good"](
            z_jAgda_Witness["Word"]["_▸_"](null)(i)(j)
  ) ) ) } )
  )(() => d())
  )( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(b)(1n)
  )
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "tagged word length must equal witnessBits"
  ) );
exports["same3"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => (
    o => (l[0] == "just") ? (m[0] == "just") ? (n[0] == "just") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : o()
  : o()
  : o()
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["sameF"] = a => b => (
    c => (a[0] == "bot") ? (b[0] == "bot") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (a[0] == "letter") ? (b[0] == "letter") ? z_jAgda_Input["sameNat"](a[1])(b[1])
  : c()
  : (a[0] == "_⇒_") ? (b[0] == "_⇒_") ? z_jAgda_Input["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameF"](a[1])(b[1]))(exports["sameF"](a[2])(b[2]))
  : c()
  : (a[0] == "mux") ? (b[0] == "mux") ? exports["same3"](null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(exports["sameF"](a[1])(b[1]))(exports["sameF"](a[2])(b[2]))(exports["sameF"](a[3])(b[3]))
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["entry"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => z_jAgda_ProofInput["Result"]["bad"]("invalid line reference"),
      "_∷_": (d,e) => (c == 0n) ? z_jAgda_ProofInput["Result"]["good"](d)
      : (f => exports["entry"](null)(e)(f))( (
          f => g => agdaRTS.uprimIntegerMinus(f,g)
        )(c)(1n)
  ) } );
exports["get"] = a => b => c => d => (
    e => (e[0] == "just") ? exports["entry"](null)(c)(e[1])
  : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    "references must name earlier lines, starting at 1"
  )
  : undefined
  )(z_jAgda_ProofInput["position"](b)(d));
exports["extendAll"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => c,
      "_∷_": (d,e) => (d[0] == "_,_") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        z_jAgda_Agda_Builtin_Sigma["_,_"](d[1])(
          z_jAgda_Witness["Extend"]["old"](null)(d[2])
      ) )(exports["extendAll"](null)(null)(e))
      : undefined
  } );
exports["applyEntries"] = a => b => c => d => e => (d[0] == "_,_") ? (
    f => (d[1][0] == "_⇒_") ? (e[0] == "_,_") ? (
    g => (g[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](d[1][2])(
      z_jAgda_Witness["Tagged"]["apply"](d[1][1])(null)(
        z_jAgda_Witness["Tagged"]["ordinary"](null)(d[2])
      )(
        z_jAgda_Witness["Tagged"]["ordinary"](null)(e[2])
  ) ) )
  : (g[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"]("modus ponens antecedents differ")
  : undefined
  )(exports["sameF"](d[1][1])(e[1]))
  : undefined
  : f()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "first reference must prove an implication"
  ) )
  : undefined;
exports["Verdict"]["yes"] = a => ["yes",a];
exports["Verdict"]["no"] = a => ["no",a];
exports["from-bot"] = a => z_jAgda_Witness["ded"](null)(z_jAgda_Witness["F"]["bot"])(a)(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](z_jAgda_Witness["neg"](a))
    )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(z_jAgda_Witness["neg"](a))(z_jAgda_Witness["F"]["bot"])(
        z_jAgda_Witness["Der"]["hyp"](null)(
          z_jAgda_Witness["Extend"]["old"](null)(z_jAgda_Witness["Extend"]["here"])
  ) ) ) );
exports["decImp"] = a => b => c => d => (
    e => (d[0] == "yes") ? exports["Verdict"]["yes"](
    z_jAgda_Witness["under"](null)(b)(null)(d[1])
  )
  : (d[0] == "no") ? (c[0] == "yes") ? exports["Verdict"]["no"](
    z_jAgda_Witness["ded"](null)(z_jAgda_Witness["F"]["_⇒_"](a)(b))(z_jAgda_Witness["F"]["bot"])(
      z_jAgda_Witness["Der"]["_·_"](b)(null)(
        z_jAgda_Witness["wk"](null)(
          z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["F"]["bot"])
        )(null)(d[1])
      )(
        z_jAgda_Witness["Der"]["_·_"](a)(null)(
          z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
        )(
          z_jAgda_Witness["wk"](null)(a)(null)(c[1])
  ) ) ) )
  : (c[0] == "no") ? exports["Verdict"]["yes"](
    z_jAgda_Witness["compose"](null)(a)(z_jAgda_Witness["F"]["bot"])(b)(c[1])(exports["from-bot"](b))
  )
  : e()
  : e()
  )(
    () => (
      e => (c[0] == "no") ? exports["Verdict"]["yes"](
      z_jAgda_Witness["compose"](null)(a)(z_jAgda_Witness["F"]["bot"])(b)(c[1])(exports["from-bot"](b))
    )
    : e()
    )(
      () => (
        e => (e[0] == "just") ? exports["Verdict"]["yes"](z_jAgda_Witness["ident"](null)(a))
      : (e[0] == "nothing") ? exports["Verdict"]["unknown"]
      : undefined
      )(exports["sameF"](a)(b))
  ) );
exports["decide"] = a => (a[0] == "bot") ? exports["Verdict"]["no"](z_jAgda_Witness["ident"](null)(a))
  : (a[0] == "letter") ? exports["Verdict"]["unknown"]
  : (a[0] == "_⇒_") ? exports["decImp"](a[1])(a[2])(exports["decide"](a[1]))(exports["decide"](a[2]))
  : (a[0] == "mux") ? exports["Verdict"]["unknown"]
  : undefined;
exports["certificate"] = a => b => c => d => (
    e => (e[0] == "yes") ? z_jAgda_ProofInput["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](z_jAgda_Witness["at"](null)(c)(d))(
      z_jAgda_WitnessReal["tagLines"](null)(null)(null)(z_jAgda_Witness["at"](null)(c)(d))(null)(null)(e[1])
  ) )
  : (e[0] == "no") ? z_jAgda_ProofInput["Result"]["bad"](
    "the candidate's instantiated matrix is false"
  )
  : (e[0] == "unknown") ? z_jAgda_ProofInput["Result"]["bad"](
    "constant propagation could not prove this matrix instance; supply Hilbert lines instead"
  )
  : undefined
  )(
    exports["decide"](z_jAgda_Witness["at"](null)(c)(d))
  );
exports["step"] = a => b => c => d => e => f => g => (g[0] == "tagLine") ? exports["_>>=_"](null)(null)(exports["word"](d)(a)(g[1]))(
      h => z_jAgda_ProofInput["Result"]["good"](
      z_jAgda_Agda_Builtin_Sigma["_,_"](
        z_jAgda_Witness["neg"](z_jAgda_Witness["at"](null)(c)(h))
      )(z_jAgda_Witness["Tagged"]["tag"](h))
  ) )
  : (g[0] == "certify") ? exports["_>>=_"](null)(null)(exports["word"](d)(a)(g[1]))(exports["certificate"](null)(null)(c))
  : (g[0] == "K") ? exports["_>>=_"](null)(null)(exports["ground"](d)(g[1]))(
      h => exports["_>>=_"](null)(null)(exports["ground"](d)(g[2]))(
        i => z_jAgda_ProofInput["Result"]["good"](
        z_jAgda_Agda_Builtin_Sigma["_,_"](
          z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["F"]["_⇒_"](i)(h))
        )(
          z_jAgda_Witness["Tagged"]["schema"](null)(
            z_jAgda_Witness["Axiom"]["K"](null)(null)
  ) ) ) ) )
  : (g[0] == "CASES") ? exports["_>>=_"](null)(null)(exports["ground"](d)(g[1]))(
      h => exports["_>>=_"](null)(null)(exports["ground"](d)(g[2]))(
        i => z_jAgda_ProofInput["Result"]["good"](
        z_jAgda_Agda_Builtin_Sigma["_,_"](
          z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["_⇒_"](h)(i))(
            z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](h))(i)
            )(i)
        ) )(
          z_jAgda_Witness["Tagged"]["schema"](null)(
            z_jAgda_Witness["Axiom"]["cases"](null)(null)
  ) ) ) ) )
  : (g[0] == "S") ? exports["_>>=_"](null)(null)(exports["ground"](d)(g[1]))(
      h => exports["_>>=_"](null)(null)(exports["ground"](d)(g[2]))(
        i => exports["_>>=_"](null)(null)(exports["ground"](d)(g[3]))(
          j => z_jAgda_ProofInput["Result"]["good"](
          z_jAgda_Agda_Builtin_Sigma["_,_"](
            z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](h)(z_jAgda_Witness["F"]["_⇒_"](i)(j))
            )(
              z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["_⇒_"](h)(i))(z_jAgda_Witness["F"]["_⇒_"](h)(j))
          ) )(
            z_jAgda_Witness["Tagged"]["schema"](null)(
              z_jAgda_Witness["Axiom"]["S"](null)(null)(null)
  ) ) ) ) ) )
  : (g[0] == "DNE") ? exports["_>>=_"](null)(null)(exports["ground"](d)(g[1]))(
      h => z_jAgda_ProofInput["Result"]["good"](
      z_jAgda_Agda_Builtin_Sigma["_,_"](
        z_jAgda_Witness["F"]["_⇒_"](
          z_jAgda_Witness["neg"](z_jAgda_Witness["neg"](h))
        )(h)
      )(
        z_jAgda_Witness["Tagged"]["schema"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
  ) ) )
  : (g[0] == "ID") ? exports["_>>=_"](null)(null)(exports["ground"](d)(g[1]))(
      h => z_jAgda_ProofInput["Result"]["good"](
      z_jAgda_Agda_Builtin_Sigma["_,_"](z_jAgda_Witness["F"]["_⇒_"](h)(h))(
        z_jAgda_WitnessReal["tagLines"](null)(null)(null)(z_jAgda_Witness["F"]["_⇒_"](h)(h))(null)(null)(z_jAgda_Witness["ident"](null)(h))
  ) ) )
  : (g[0] == "MP") ? exports["_>>=_"](null)(null)(exports["get"](null)(e)(f)(g[1]))(
      h => exports["_>>=_"](null)(null)(exports["get"](null)(e)(f)(g[2]))(
      exports["applyEntries"](null)(null)(null)(h)
  ) )
  : undefined;
exports["check"] = a => b => c => d => e => f => g => (
    h => (
    i => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    f,
    {
      "[]": () => i(),
      "_∷_": (j,k) => (j[0] == "_,_") ? (
        l => (j[1][0] == "bot") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        g,
        {
          "[]": () => z_jAgda_ProofInput["Result"]["good"](
            z_jAgda_Witness["Tagged"]["ordinary"](null)(j[2])
          ),
          "_∷_": (m,n) => (
            o => (o[0] == "good") ? (o[1][0] == "_,_") ? exports["_>>=_"](null)(null)(
            exports["check"](a)(null)(c)(d)( (
                p => q => agdaRTS.uprimIntegerPlus(p,q)
              )(1n)(e)
            )(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                z_jAgda_Agda_Builtin_Sigma["_,_"](o[1][1])(z_jAgda_Witness["Extend"]["here"])
              )(exports["extendAll"](null)(null)(f))
            )(n)
          )(
              p => z_jAgda_ProofInput["Result"]["good"](
              z_jAgda_Witness["Tagged"]["letLine"](o[1][1])(null)(o[1][2])(p)
          ) )
          : undefined
          : (o[0] == "bad") ? z_jAgda_ProofInput["Result"]["bad"](
            z_jAgda_ProofInput["_++_"]("Line ")(
              z_jAgda_ProofInput["_++_"](
                z_jAgda_Agda_Builtin_String["primShowNat"]( (
                    p => q => agdaRTS.uprimIntegerPlus(p,q)
                  )(1n)(e)
              ) )(
                z_jAgda_ProofInput["_++_"](": ")(o[1])
          ) ) )
          : undefined
          )(
            exports["step"](a)(null)(c)(d)(e)(f)(m)
      ) } )
      : (j[1][0] == "letter") ? l()
      : (j[1][0] == "_⇒_") ? l()
      : (j[1][0] == "mux") ? l()
      : undefined
      )(() => h())
      : undefined
  } )
  )(() => h())
  )(
    () => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
      g,
      {
        "[]": () => z_jAgda_ProofInput["Result"]["bad"]("the last line must derive falsum"),
        "_∷_": (h,i) => (
          j => (j[0] == "good") ? (j[1][0] == "_,_") ? exports["_>>=_"](null)(null)(
          exports["check"](a)(null)(c)(d)( (
              k => l => agdaRTS.uprimIntegerPlus(k,l)
            )(1n)(e)
          )(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](
              z_jAgda_Agda_Builtin_Sigma["_,_"](j[1][1])(z_jAgda_Witness["Extend"]["here"])
            )(exports["extendAll"](null)(null)(f))
          )(i)
        )(
            k => z_jAgda_ProofInput["Result"]["good"](
            z_jAgda_Witness["Tagged"]["letLine"](j[1][1])(null)(j[1][2])(k)
        ) )
        : undefined
        : (j[0] == "bad") ? z_jAgda_ProofInput["Result"]["bad"](
          z_jAgda_ProofInput["_++_"]("Line ")(
            z_jAgda_ProofInput["_++_"](
              z_jAgda_Agda_Builtin_String["primShowNat"]( (
                  k => l => agdaRTS.uprimIntegerPlus(k,l)
                )(1n)(e)
            ) )(
              z_jAgda_ProofInput["_++_"](": ")(j[1])
        ) ) )
        : undefined
        )(
          exports["step"](a)(null)(c)(d)(e)(f)(h)
  ) } ) );
exports["describe"] = a => b => c => (
    d => (
    e => (
    f => z_jAgda_ProofInput["_++_"](
    "Recorded candidate words (least significant bit first)\n"
  )(
    z_jAgda_ProofInput["_++_"](
      z_jAgda_WitnessDemo["showUses"](null)(
        z_jAgda_Witness["uses"](null)(null)(null)(null)(c)
    ) )(
      z_jAgda_ProofInput["_++_"]("\nExtracted selector\nW = [")(
        z_jAgda_ProofInput["_++_"](
          z_jAgda_WitnessDemo["showWord"](null)(d)
        )(
          z_jAgda_ProofInput["_++_"]("]\n")(
            z_jAgda_ProofInput["_++_"]("\nCertified matrix instance\n")(
              z_jAgda_ProofInput["_++_"](
                z_jAgda_WitnessDemo["showF"](z_jAgda_Witness["at"](null)(b)(d))
              )(
                z_jAgda_ProofInput["_++_"]("\n\nFrege proof, ")(
                  z_jAgda_ProofInput["_++_"](
                    z_jAgda_Agda_Builtin_String["primShowNat"](
                      z_jAgda_WitnessDemo["Trace"]["lastLine"](f)
                  ) )(
                    z_jAgda_ProofInput["_++_"](" lines\n")(
                      z_jAgda_ProofInput["_++_"](
                        z_jAgda_WitnessDemo["joinReverse"](
                          z_jAgda_WitnessDemo["Trace"]["lines"](f)
                        )("")
                      )(
                        z_jAgda_ProofInput["_++_"]("Conclusion: line ")(
                          z_jAgda_Agda_Builtin_String["primShowNat"](
                            z_jAgda_WitnessDemo["Trace"]["resultLine"](f)
  ) ) ) ) ) ) ) ) ) ) ) ) )
  )(
    z_jAgda_WitnessDemo["lineFor"](null)(z_jAgda_Witness["at"](null)(b)(d))(e)(null)(
      z_jAgda_WitnessDemo["trace"](0n)(0n)(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )
  )(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(b)(
            z_jAgda_Witness["select"](a)(b)(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(c)
    ) ) ) ) )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(b)(
            z_jAgda_Witness["select"](a)(b)(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(c)
      ) ) ) )(z_jAgda_Witness["F"]["bot"])(
        z_jAgda_Witness["replay"](null)(null)(null)(b)(z_jAgda_Witness["F"]["bot"])(c)(z_jAgda_Witness["Extend"]["old"])(
          z_jAgda_Witness["refuteCandidate"](a)(null)(b)(
            z_jAgda_Witness["uses"](null)(null)(null)(null)(c)
  ) ) ) ) )
  )(
    z_jAgda_Witness["select"](a)(b)(
      z_jAgda_Witness["uses"](null)(null)(null)(null)(c)
  ) );
exports["runMatrix"] = a => b => c => d => exports["_>>=_"](null)(null)(
    exports["check"](a)(null)(c)(b)(0n)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(d)
  )(
      e => z_jAgda_ProofInput["Result"]["good"](exports["describe"](a)(c)(e))
  );
exports["run"] = a => b => c => d => exports["_>>=_"](null)(null)(exports["matrix"](a)(b)(c))(e => exports["runMatrix"](b)(a)(e)(d));
exports["runArithmetic"] = a => b => c => d => (
    e => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    e,
    {
      "false": () => z_jAgda_ProofInput["Result"]["bad"](
        "arithmetic matrix uses a symbol outside Cook's language"
      ),
      "true": () => exports["runMatrix"](b)(a)(
        z_jAgda_WitnessCook["compileMatrix"](b)(z_jAgda_Adapter["cookFormula"](c))(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["F"]["letter"])(z_jAgda_Cook["indices"](0n)(a))
          )(
            z_jAgda_Agda_Builtin_List["List"]["[]"]
      ) ) )(d)
  } )
  )(
    z_jAgda_Adapter["allowed"](z_jAgda_Adapter["Mode"]["cook"])(c)
  );
exports["Raw"]["fals"] = ["fals"];
exports["Verdict"]["unknown"] = ["unknown"];

;export default exports;

import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Maybe  from "./jAgda.Agda.Builtin.Maybe.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertTrace  from "./jAgda.HilbertTrace.mjs";
import z_jAgda_NumericAxioms  from "./jAgda.NumericAxioms.mjs";
import z_jAgda_NumericSyntax  from "./jAgda.NumericSyntax.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWBridge  from "./jAgda.PWBridge.mjs";
import z_jAgda_PWTheory  from "./jAgda.PWTheory.mjs";
import z_jAgda_PWUniformProofs  from "./jAgda.PWUniformProofs.mjs";
import z_jAgda_ProofInput  from "./jAgda.ProofInput.mjs";

const exports = {};

exports["Command"] = {};
exports["eqN"] = a => b => (
    c => (a == 0n) ? (b == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (
    d => (
    e => f => agdaRTS.uprimIntegerGreaterOrEqualThan(e,f)
  )(b)(1n) ? (e => exports["eqN"](d)(e))( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(b)(1n)
  )
  : c()
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(a)(1n)
  )
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["one"] = a => b => c => d => e => f => f;
exports["two"] = a => b => c => d => e => f => g => h => i => j => (
    k => (i[0] == "just") ? (j[0] == "just") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : k()
  : k()
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["eqT"] = a => b => (
    c => (a[0] == "lit") ? (b[0] == "lit") ? exports["eqN"](a[1])(b[1])
  : c()
  : (a[0] == "var") ? (b[0] == "var") ? exports["eqN"](a[1])(b[1])
  : c()
  : (a[0] == "add") ? (b[0] == "add") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqT"](a[1])(b[1]))(exports["eqT"](a[2])(b[2]))
  : c()
  : (a[0] == "mul") ? (b[0] == "mul") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqT"](a[1])(b[1]))(exports["eqT"](a[2])(b[2]))
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["eqB"] = a => b => (
    c => (a[0] == "top") ? (b[0] == "top") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (a[0] == "bot") ? (b[0] == "bot") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (a[0] == "eq") ? (b[0] == "eq") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqT"](a[1])(b[1]))(exports["eqT"](a[2])(b[2]))
  : c()
  : (a[0] == "lt") ? (b[0] == "lt") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqT"](a[1])(b[1]))(exports["eqT"](a[2])(b[2]))
  : c()
  : (a[0] == "rel") ? (b[0] == "rel") ? exports["eqT"](a[1])(b[1])
  : c()
  : (a[0] == "neg") ? (b[0] == "neg") ? exports["eqB"](a[1])(b[1])
  : c()
  : (a[0] == "conj") ? (b[0] == "conj") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqB"](a[1])(b[1]))(exports["eqB"](a[2])(b[2]))
  : c()
  : (a[0] == "disj") ? (b[0] == "disj") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqB"](a[1])(b[1]))(exports["eqB"](a[2])(b[2]))
  : c()
  : (a[0] == "imp") ? (b[0] == "imp") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqB"](a[1])(b[1]))(exports["eqB"](a[2])(b[2]))
  : c()
  : (a[0] == "allB") ? (b[0] == "allB") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqT"](a[1])(b[1]))(exports["eqB"](a[2])(b[2]))
  : c()
  : (a[0] == "exB") ? (b[0] == "exB") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqT"](a[1])(b[1]))(exports["eqB"](a[2])(b[2]))
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["eqF"] = a => b => (
    c => (a[0] == "bounded") ? (b[0] == "bounded") ? exports["eqB"](a[1])(b[1])
  : c()
  : (a[0] == "arr") ? (b[0] == "arr") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["eqF"](a[1])(b[1]))(exports["eqF"](a[2])(b[2]))
  : c()
  : (a[0] == "all") ? (b[0] == "all") ? exports["eqF"](a[1])(b[1])
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["Command"]["idL"] = a => ["idL",a];
exports["Command"]["dneL"] = a => ["dneL",a];
exports["Command"]["kL"] = a => b => ["kL",a,b];
exports["Command"]["sL"] = a => b => c => ["sL",a,b,c];
exports["Command"]["mpL"] = a => b => ["mpL",a,b];
exports["Command"]["genL"] = a => ["genL",a];
exports["Command"]["foldImpL"] = a => ["foldImpL",a];
exports["Command"]["unfoldImpL"] = a => ["unfoldImpL",a];
exports["Command"]["specL"] = a => b => ["specL",a,b];
exports["Command"]["indL"] = a => ["indL",a];
exports["Command"]["reflL"] = a => ["reflL",a];
exports["Command"]["plusZeroL"] = a => ["plusZeroL",a];
exports["Command"]["timesZeroL"] = a => ["timesZeroL",a];
exports["Command"]["eqSubL"] = a => b => c => ["eqSubL",a,b,c];
exports["Command"]["distL"] = a => b => ["distL",a,b];
exports["Command"]["instAxL"] = a => b => ["instAxL",a,b];
exports["Command"]["unfoldL"] = a => ["unfoldL",a];
exports["Command"]["numeralL"] = a => ["numeralL",a];
exports["Command"]["foldL"] = a => b => ["foldL",a,b];
exports["Command"]["succNonzeroL"] = a => ["succNonzeroL",a];
exports["Command"]["belowZeroL"] = a => ["belowZeroL",a];
exports["Command"]["zeroBelowSuccL"] = a => ["zeroBelowSuccL",a];
exports["Command"]["succInjectiveL"] = a => b => ["succInjectiveL",a,b];
exports["Command"]["plusSuccL"] = a => b => ["plusSuccL",a,b];
exports["Command"]["timesSuccL"] = a => b => ["timesSuccL",a,b];
exports["Command"]["ltSuccElimL"] = a => b => ["ltSuccElimL",a,b];
exports["Command"]["ltSuccIntroL"] = a => b => ["ltSuccIntroL",a,b];
exports["Entry"] = {};
exports["Entry"]["conclusion"] = a => (a[0] == "proved") ? a[1]
  : undefined;
exports["Entry"]["evidence"] = a => (a[0] == "proved") ? a[2]
  : undefined;
exports["proved"] = a => b => ["proved",a,b];
exports["at"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"],
      "_∷_": (c,d) => (b == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](c)
      : (e => exports["at"](d)(e))( (
          e => f => agdaRTS.uprimIntegerMinus(e,f)
        )(b)(1n)
  ) } );
exports["refer"] = a => b => c => (
    d => (d[0] == "just") ? (
    e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
  : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    exports["_++_"]("no earlier line ")(
      z_jAgda_Agda_Builtin_String["primShowNat"](c)
  ) )
  : undefined
  )(exports["at"](a)(d[1]))
  : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    exports["_++_"]("no earlier line ")(
      z_jAgda_Agda_Builtin_String["primShowNat"](c)
  ) )
  : undefined
  )(z_jAgda_ProofInput["position"](b)(c));
exports["apply"] = a => b => (a[0] == "proved") ? (
    c => (a[1][0] == "arr") ? (b[0] == "proved") ? (
    d => (d[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](a[1][2])(
      z_jAgda_PWBridge["Derivation"]["mpS"](a[1][1])(null)(a[2])(b[2])
  ) )
  : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    "the second line does not match the implication antecedent"
  )
  : undefined
  )(exports["eqF"](a[1][1])(b[1]))
  : undefined
  : c()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "the first MP line must be an implication (use unfoldImp for a bounded implication)"
  ) )
  : undefined;
exports["unpack"] = a => (
    b => (a[0] == "neg") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_PWBridge["notF"](
        z_jAgda_PWBridge["First"]["bounded"](a[1])
    ) )(
      z_jAgda_PWBridge["Spelling"]["not-form"](null)
  ) )
  : (a[0] == "conj") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_PWBridge["notF"](
        z_jAgda_PWBridge["First"]["arr"](
          z_jAgda_PWBridge["First"]["bounded"](a[1])
        )(
          z_jAgda_PWBridge["notF"](
            z_jAgda_PWBridge["First"]["bounded"](a[2])
    ) ) ) )(
      z_jAgda_PWBridge["Spelling"]["and-form"](null)(null)
  ) )
  : (a[0] == "disj") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["notF"](
          z_jAgda_PWBridge["First"]["bounded"](a[1])
      ) )(
        z_jAgda_PWBridge["First"]["bounded"](a[2])
    ) )(
      z_jAgda_PWBridge["Spelling"]["or-form"](null)(null)
  ) )
  : (a[0] == "imp") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["First"]["bounded"](a[1])
      )(
        z_jAgda_PWBridge["First"]["bounded"](a[2])
    ) )(
      z_jAgda_PWBridge["Spelling"]["implies-form"](null)(null)
  ) )
  : (a[0] == "allB") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_PWBridge["asGuard"](a[1])(a[2])
    )(
      z_jAgda_PWBridge["Spelling"]["all-form"](null)(null)
  ) )
  : (a[0] == "exB") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_PWBridge["notF"](
        z_jAgda_PWBridge["asGuard"](a[1])(z_jAgda_PW["Formula"]["neg"](a[2]))
    ) )(
      z_jAgda_PWBridge["Spelling"]["ex-form"](null)(null)
  ) )
  : b()
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["foldInto"] = a => b => (b[0] == "proved") ? (
    c => (c[0] == "just") ? (c[1][0] == "_,_") ? (
    d => (d[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](a)
    )(
      z_jAgda_PWBridge["Derivation"]["foldS"](null)(c[1][1])(c[1][2])(b[2])
  ) )
  : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    "the premise differs from the expanded formula"
  )
  : undefined
  )(exports["eqF"](c[1][1])(b[1]))
  : undefined
  : (c[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    "FOLD needs a connective or a bounded quantifier"
  )
  : undefined
  )(exports["unpack"](a))
  : undefined;
exports["expand"] = a => b => (
    c => (c[0] == "just") ? (c[1][0] == "_,_") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](c[1][1])(
      z_jAgda_PWBridge["Derivation"]["unfoldS"](
        z_jAgda_PWBridge["First"]["bounded"](a)
      )(null)(c[1][2])(b)
  ) )
  : undefined
  : (c[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
    "an atomic formula has no connective to unfold"
  )
  : undefined
  )(exports["unpack"](a));
exports["command"] = a => b => c => (c[0] == "idL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](c[1])(c[1])
    )(
      z_jAgda_PWBridge["identity"](null)(c[1])
  ) )
  : (c[0] == "dneL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["notF"](z_jAgda_PWBridge["notF"](c[1]))
      )(c[1])
    )(
      z_jAgda_PWBridge["Derivation"]["dneS"](null)
  ) )
  : (c[0] == "kL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](c[1])(
        z_jAgda_PWBridge["First"]["arr"](c[2])(c[1])
    ) )(
      z_jAgda_PWBridge["Derivation"]["kS"](null)(null)
  ) )
  : (c[0] == "sL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["First"]["arr"](c[1])(
          z_jAgda_PWBridge["First"]["arr"](c[2])(c[3])
      ) )(
        z_jAgda_PWBridge["First"]["arr"](
          z_jAgda_PWBridge["First"]["arr"](c[1])(c[2])
        )(
          z_jAgda_PWBridge["First"]["arr"](c[1])(c[3])
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["sS"](null)(null)(null)
  ) )
  : (c[0] == "mpL") ? (
    d => (
    e => (d[0] == "good") ? (e[0] == "good") ? exports["apply"](d[1])(e[1])
  : (e[0] == "bad") ? e
  : undefined
  : (d[0] == "bad") ? d
  : undefined
  )( (
      e => (e[0] == "just") ? (
      f => (f[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](f[1])
    : (f[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[2])
    ) )
    : undefined
    )(exports["at"](a)(e[1]))
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[2])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[2])
  ) )
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[1])
  ) )
  : (c[0] == "genL") ? (
    d => (d[0] == "good") ? (d[1][0] == "proved") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["all"](d[1][1])
    )(
      z_jAgda_PWBridge["Derivation"]["genS"](null)(d[1][2])
  ) )
  : undefined
  : (d[0] == "bad") ? d
  : undefined
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[1])
  ) )
  : (c[0] == "foldImpL") ? (
    d => (d[0] == "good") ? (d[1][0] == "proved") ? (
    e => (d[1][1][0] == "arr") ? (d[1][1][1][0] == "bounded") ? (d[1][1][2][0] == "bounded") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["imp"](d[1][1][1][1])(d[1][1][2][1])
    ) )(
      z_jAgda_PWBridge["Derivation"]["foldS"](null)(d[1][1])(
        z_jAgda_PWBridge["Spelling"]["implies-form"](null)(null)
      )(d[1][2])
  ) )
  : e()
  : e()
  : e()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "foldImp needs an implication between two bounded formulas"
  ) )
  : undefined
  : (d[0] == "bad") ? d
  : undefined
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[1])
  ) )
  : (c[0] == "unfoldImpL") ? (
    d => (d[0] == "good") ? (d[1][0] == "proved") ? (
    e => (d[1][1][0] == "bounded") ? (d[1][1][1][0] == "imp") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["First"]["bounded"](d[1][1][1][1])
      )(
        z_jAgda_PWBridge["First"]["bounded"](d[1][1][1][2])
    ) )(
      z_jAgda_PWBridge["Derivation"]["unfoldS"](d[1][1])(null)(
        z_jAgda_PWBridge["Spelling"]["implies-form"](null)(null)
      )(d[1][2])
  ) )
  : e()
  : e()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "unfoldImp needs a bounded implication"
  ) )
  : undefined
  : (d[0] == "bad") ? d
  : undefined
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[1])
  ) )
  : (c[0] == "specL") ? (
    d => (d[0] == "good") ? (d[1][0] == "proved") ? (
    e => (d[1][1][0] == "all") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["inst"](d[1][1][1])(c[2])
    )(
      z_jAgda_PWBridge["Derivation"]["mpS"](d[1][1])(null)(
        z_jAgda_PWBridge["Derivation"]["instS"](null)(c[2])
      )(d[1][2])
  ) )
  : e()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "SPEC requires a universally quantified line"
  ) )
  : undefined
  : (d[0] == "bad") ? d
  : undefined
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[1])
  ) )
  : (c[0] == "indL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["inductionFormula"](c[1])
    )(
      z_jAgda_PWBridge["Derivation"]["indS"](null)
  ) )
  : (c[0] == "reflL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["eq"](c[1])(c[1])
    ) )(
      z_jAgda_PWBridge["Derivation"]["reflS"](null)
  ) )
  : (c[0] == "plusZeroL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["eq"](
          z_jAgda_PW["Term"]["add"](c[1])(z_jAgda_PW["Term"]["lit"](0n))
        )(c[1])
    ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["add-zero"](null)
  ) ) )
  : (c[0] == "timesZeroL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["eq"](
          z_jAgda_PW["Term"]["mul"](c[1])(z_jAgda_PW["Term"]["lit"](0n))
        )(z_jAgda_PW["Term"]["lit"](0n))
    ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["mul-zero"](null)
  ) ) )
  : (c[0] == "eqSubL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["First"]["bounded"](
          z_jAgda_PW["Formula"]["eq"](c[2])(c[3])
      ) )(
        z_jAgda_PWBridge["First"]["arr"](z_jAgda_PWBridge["inst"](c[1])(c[2]))(z_jAgda_PWBridge["inst"](c[1])(c[3]))
    ) )(
      z_jAgda_PWBridge["Derivation"]["equalityS"](c[1])(null)(null)
  ) )
  : (c[0] == "predL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](z_jAgda_NumericAxioms["predecessor"])
    )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["pred"]
  ) ) )
  : (c[0] == "distL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["First"]["all"](
          z_jAgda_PWBridge["First"]["arr"](
            z_jAgda_PWBridge["sub"](z_jAgda_PWBridge["shiftSub"])(c[1])
          )(c[2])
      ) )(
        z_jAgda_PWBridge["First"]["arr"](c[1])(
          z_jAgda_PWBridge["First"]["all"](c[2])
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["distS"](null)(null)
  ) )
  : (c[0] == "instAxL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["First"]["all"](c[1])
      )(z_jAgda_PWBridge["inst"](c[1])(c[2]))
    )(
      z_jAgda_PWBridge["Derivation"]["instS"](null)(c[2])
  ) )
  : (c[0] == "unfoldL") ? (
    d => (d[0] == "good") ? (d[1][0] == "proved") ? (
    e => (d[1][1][0] == "bounded") ? exports["expand"](d[1][1][1])(d[1][2])
  : e()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"]("UNFOLD needs a bounded formula")
  )
  : undefined
  : (d[0] == "bad") ? d
  : undefined
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[1])
  ) )
  : (c[0] == "numeralL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["eq"](
          z_jAgda_PW["Term"]["lit"]( (
              d => e => agdaRTS.uprimIntegerPlus(d,e)
            )(1n)(c[1])
        ) )(
          z_jAgda_PWBridge["successor"](z_jAgda_PW["Term"]["lit"](c[1]))
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numeralS"](null)
  ) )
  : (c[0] == "foldL") ? (
    d => (d[0] == "good") ? exports["foldInto"](c[1])(d[1])
  : (d[0] == "bad") ? d
  : undefined
  )( (
      d => (d[0] == "just") ? (
      e => (e[0] == "just") ? z_jAgda_ProofInput["Result"]["good"](e[1])
    : (e[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[2])
    ) )
    : undefined
    )(exports["at"](a)(d[1]))
    : (d[0] == "nothing") ? z_jAgda_ProofInput["Result"]["bad"](
      exports["_++_"]("no earlier line ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](c[2])
    ) )
    : undefined
    )(
      z_jAgda_ProofInput["position"](b)(c[2])
  ) )
  : (c[0] == "succNonzeroL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["neg"](
          z_jAgda_PW["Formula"]["eq"](z_jAgda_PWBridge["successor"](c[1]))(z_jAgda_PW["Term"]["lit"](0n))
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["nonzero"](null)
  ) ) )
  : (c[0] == "belowZeroL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["neg"](
          z_jAgda_PW["Formula"]["lt"](c[1])(z_jAgda_PW["Term"]["lit"](0n))
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["below-zero"](null)
  ) ) )
  : (c[0] == "zeroBelowSuccL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["lt"](z_jAgda_PW["Term"]["lit"](0n))(z_jAgda_PWBridge["successor"](c[1]))
    ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["zero-below-succ"](null)
  ) ) )
  : (c[0] == "succInjectiveL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["imp"](
          z_jAgda_PW["Formula"]["eq"](z_jAgda_PWBridge["successor"](c[1]))(z_jAgda_PWBridge["successor"](c[2]))
        )(
          z_jAgda_PW["Formula"]["eq"](c[1])(c[2])
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["injective"](null)(null)
  ) ) )
  : (c[0] == "plusSuccL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["eq"](
          z_jAgda_PW["Term"]["add"](c[1])(z_jAgda_PWBridge["successor"](c[2]))
        )(
          z_jAgda_PWBridge["successor"](z_jAgda_PW["Term"]["add"](c[1])(c[2]))
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["add-succ"](null)(null)
  ) ) )
  : (c[0] == "timesSuccL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["eq"](
          z_jAgda_PW["Term"]["mul"](c[1])(z_jAgda_PWBridge["successor"](c[2]))
        )(
          z_jAgda_PW["Term"]["add"](z_jAgda_PW["Term"]["mul"](c[1])(c[2]))(c[1])
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["mul-succ"](null)(null)
  ) ) )
  : (c[0] == "ltSuccElimL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["imp"](
          z_jAgda_PW["Formula"]["lt"](z_jAgda_PWBridge["successor"](c[1]))(z_jAgda_PWBridge["successor"](c[2]))
        )(
          z_jAgda_PW["Formula"]["lt"](c[1])(c[2])
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["lt-succ-elim"](null)(null)
  ) ) )
  : (c[0] == "ltSuccIntroL") ? z_jAgda_ProofInput["Result"]["good"](
    exports["proved"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["imp"](
          z_jAgda_PW["Formula"]["lt"](c[1])(c[2])
        )(
          z_jAgda_PW["Formula"]["lt"](z_jAgda_PWBridge["successor"](c[1]))(z_jAgda_PWBridge["successor"](c[2]))
    ) ) )(
      z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
        z_jAgda_NumericSyntax["Numeric"]["lt-succ-intro"](null)(null)
  ) ) )
  : undefined;
exports["from"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        c,
        {
          "[]": () => z_jAgda_ProofInput["Result"]["bad"](
            "Enter at least one source proof line."
          ),
          "_∷_": (d,e) => (
            f => (f[0] == "good") ? exports["from"](
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](f[1])(a)
          )( (
              g => h => agdaRTS.uprimIntegerPlus(g,h)
            )(1n)(b)
          )(e)
          : (f[0] == "bad") ? z_jAgda_ProofInput["Result"]["bad"](
            exports["_++_"]("Line ")(
              exports["_++_"](
                z_jAgda_Agda_Builtin_String["primShowNat"]( (
                    g => h => agdaRTS.uprimIntegerPlus(g,h)
                  )(1n)(b)
              ) )(exports["_++_"](": ")(f[1]))
          ) )
          : undefined
          )(exports["command"](a)(b)(d))
      } ),
      "_∷_": (d,e) => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        c,
        {
          "[]": () => z_jAgda_ProofInput["Result"]["good"](d),
          "_∷_": (f,g) => (
            h => (h[0] == "good") ? exports["from"](
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](h[1])(a)
          )( (
              i => j => agdaRTS.uprimIntegerPlus(i,j)
            )(1n)(b)
          )(g)
          : (h[0] == "bad") ? z_jAgda_ProofInput["Result"]["bad"](
            exports["_++_"]("Line ")(
              exports["_++_"](
                z_jAgda_Agda_Builtin_String["primShowNat"]( (
                    i => j => agdaRTS.uprimIntegerPlus(i,j)
                  )(1n)(b)
              ) )(exports["_++_"](": ")(h[1]))
          ) )
          : undefined
          )(exports["command"](a)(b)(f))
  } ) } );
exports["certifiedProof"] = a => b => z_jAgda_PWUniformProofs["Translation"]["proof"](
    z_jAgda_PWUniformProofs["paris-wilkie"](a)(b)
  );
exports["emit"] = a => b => (b[0] == "proved") ? (
    c => (b[1][0] == "bounded") ? z_jAgda_ProofInput["Result"]["good"](
    z_jAgda_HilbertTrace["renderProof"](
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(z_jAgda_PW["run"](b[1][1])(a))(
      exports["certifiedProof"](b[1][1])(
        z_jAgda_PWBridge["Derivation"]["genS"](null)(b[2])
      )(a)
  ) )
  : (b[1][0] == "all") ? (b[1][1][0] == "bounded") ? z_jAgda_ProofInput["Result"]["good"](
    z_jAgda_HilbertTrace["renderProof"](
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(z_jAgda_PW["run"](b[1][1][1])(a))(
      exports["certifiedProof"](b[1][1][1])(b[2])(a)
  ) )
  : c()
  : c()
  )(
    () => z_jAgda_ProofInput["Result"]["bad"](
      "End with a bounded formula or its universal closure. Use foldImp when needed."
  ) )
  : undefined;
exports["run"] = a => b => (
    c => (c[0] == "good") ? exports["emit"](a)(c[1])
  : (c[0] == "bad") ? c
  : undefined
  )(
    exports["from"](
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(0n)(b)
  );
exports["_++_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];
exports["Command"]["predL"] = ["predL"];

;export default exports;

import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";

const exports = {};

exports["showF"] = a => (a[0] == "bot") ? "⊥"
  : (a[0] == "letter") ? exports["_&_"]("p_")(
    z_jAgda_Agda_Builtin_String["primShowNat"](a[1])
  )
  : (a[0] == "_⇒_") ? (
    b => (a[2][0] == "bot") ? exports["_&_"]("¬(")(
    exports["_&_"](exports["showF"](a[1]))(")")
  )
  : b()
  )(
    () => exports["_&_"]("(")(
      exports["_&_"](exports["showF"](a[1]))(
        exports["_&_"](" → ")(
          exports["_&_"](exports["showF"](a[2]))(")")
  ) ) ) )
  : (a[0] == "mux") ? exports["_&_"]("if(")(
    exports["_&_"](exports["showF"](a[1]))(
      exports["_&_"](", ")(
        exports["_&_"](exports["showF"](a[2]))(
          exports["_&_"](", ")(
            exports["_&_"](exports["showF"](a[3]))(")")
  ) ) ) ) )
  : undefined;
exports["showWord"] = a => b => (b[0] == "ε") ? ""
  : (b[0] == "_▸_") ? (b[3][0] == "ε") ? exports["showF"](b[2])
  : (b[3][0] == "_▸_") ? exports["_&_"](exports["showF"](b[2]))(
    exports["_&_"](", ")(
      exports["showWord"](null)(
        z_jAgda_Witness["Word"]["_▸_"](null)(b[3][2])(b[3][3])
  ) ) )
  : undefined
  : undefined;
exports["showUses"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => "",
      "_∷_": (c,d) => exports["_&_"]("  [")(
        exports["_&_"](exports["showWord"](null)(c))(
          exports["_&_"]("]\n")(exports["showUses"](null)(d))
  ) ) } );
exports["Trace"] = {};
exports["Trace"]["lastLine"] = a => (a[0] == "trace") ? a[1]
  : undefined;
exports["Trace"]["resultLine"] = a => (a[0] == "trace") ? a[2]
  : undefined;
exports["Trace"]["lines"] = a => (a[0] == "trace") ? a[3]
  : undefined;
exports["trace"] = a => b => c => ["trace",a,b,c];
exports["emit"] = a => b => (b[0] == "trace") ? exports["trace"]( (
      c => d => agdaRTS.uprimIntegerPlus(c,d)
    )(1n)(b[1])
  )( (
      c => d => agdaRTS.uprimIntegerPlus(c,d)
    )(1n)(b[1])
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      exports["_&_"](
        z_jAgda_Agda_Builtin_String["primShowNat"]( (
            c => d => agdaRTS.uprimIntegerPlus(c,d)
          )(1n)(b[1])
      ) )(
        exports["_&_"](". ")(exports["_&_"](a)("\n"))
    ) )(b[3])
  )
  : undefined;
exports["label"] = a => b => (b[0] == "K") ? (a[0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[2])("K")
  : undefined
  : (b[0] == "S") ? (a[0] == "_⇒_") ? (a[1][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[1][2])("S")
  : undefined
  : undefined
  : (b[0] == "DN") ? (a[0] == "_⇒_") ? (a[1][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[1][1])("DNE")
  : undefined
  : undefined
  : (b[0] == "cases") ? (a[0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[1])("CASES")
  : undefined
  : (b[0] == "zipImp") ? (a[0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[1])(
    (a[2][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[2][1])("IMPLICATION CONGRUENCE")
    : undefined
  )
  : undefined
  : (b[0] == "yes₁") ? (a[0] == "_⇒_") ? (a[2][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[2][1])("MUX YES ELIM")
  : undefined
  : undefined
  : (b[0] == "yes₂") ? (a[0] == "_⇒_") ? (a[2][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[2][2])("MUX YES INTRO")
  : undefined
  : undefined
  : (b[0] == "no₁") ? (a[0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[1])(
    (a[2][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[2][1])("MUX NO ELIM")
    : undefined
  )
  : undefined
  : (b[0] == "no₂") ? (a[0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[1])(
    (a[2][0] == "_⇒_") ? (c => d => agdaRTS.primSeq(c,d))(a[2][2])("MUX NO INTRO")
    : undefined
  )
  : undefined
  : undefined;
exports["lineFor"] = a => b => c => d => e => (c[0] == "hyp") ? (e[0] == "trace") ? exports["trace"](e[1])(d(b)(c[2]))(e[3])
  : undefined
  : (c[0] == "ax") ? exports["emit"](
    exports["_&_"](exports["label"](b)(c[2]))(
      exports["_&_"]("  ")(exports["showF"](b))
  ) )(e)
  : (c[0] == "_·_") ? (
    f => (
    g => exports["emit"](
    exports["_&_"]("MP ")(
      exports["_&_"](
        z_jAgda_Agda_Builtin_String["primShowNat"](exports["Trace"]["resultLine"](f))
      )(
        exports["_&_"](" ")(
          exports["_&_"](
            z_jAgda_Agda_Builtin_String["primShowNat"](exports["Trace"]["resultLine"](g))
          )(
            exports["_&_"]("  ")(exports["showF"](b))
  ) ) ) ) )(g)
  )(
    exports["lineFor"](null)(c[1])(c[4])(d)(f)
  )
  )(
    exports["lineFor"](null)(z_jAgda_Witness["F"]["_⇒_"](c[1])(b))(c[3])(d)(e)
  )
  : (c[0] == "name") ? (
    f => exports["lineFor"](null)(b)(c[4])(
    exports[
    "_NameId 172 (ModuleNameHash 2005054952512786092)"
    ]["ext"](null)(null)(null)(d)(null)(f)(null)(null)
  )(f)
  )(
    exports["lineFor"](null)(c[1])(c[3])(d)(e)
  )
  : undefined;
exports[
"_NameId 172 (ModuleNameHash 2005054952512786092)"
] = {};
exports[
"_NameId 172 (ModuleNameHash 2005054952512786092)"
]["ext"] = a => b => c => d => e => f => g => h => i => j => (j[0] == "here") ? exports["Trace"]["resultLine"](f)
  : (j[0] == "old") ? d(i)(j[2])
  : undefined;
exports["joinReverse"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => b,
      "_∷_": (c,d) => exports["joinReverse"](d)(exports["_&_"](c)(b))
  } );
exports["lastFew"] = a => b => (a == 0n) ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (
    c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => b,
      "_∷_": (d,e) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](d)(exports["lastFew"](c)(e))
  } )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["bool"] = a => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => "false",
      "true": () => "true"
  } );
exports["run"] = a => (
    b => (
    c => (
    d => exports["_&_"](
    "Matrix: R(y) = y₀, with y a one-bit word.\n\n"
  )(
    exports["_&_"]("Tagged refutation: take ¬R([¬p_")(
      exports["_&_"](
        z_jAgda_Agda_Builtin_String["primShowNat"](a)
      )(
        exports["_&_"]("]) and ¬R([p_")(
          exports["_&_"](
            z_jAgda_Agda_Builtin_String["primShowNat"](a)
          )(
            exports["_&_"]("]); modus ponens yields ⊥.\n\n")(
              exports["_&_"]("Recorded candidate words\n")(
                exports["_&_"](
                  exports["showUses"](null)(
                    z_jAgda_Witness["uses"](null)(null)(null)(null)(z_jAgda_Witness["complements"](a))
                ) )(
                  exports["_&_"]("\n")(
                    exports["_&_"]("Extracted selector\n  W = [")(
                      exports["_&_"](exports["showWord"](null)(b))(
                        exports["_&_"]("]\n\n")(
                          exports["_&_"]("Evaluation of R(W)\n  p_")(
                            exports["_&_"](
                              z_jAgda_Agda_Builtin_String["primShowNat"](a)
                            )(
                              exports["_&_"](" = 0: ")(
                                exports["_&_"](
                                  exports["bool"](
                                    z_jAgda_Witness["eval"](
                                        e => z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
                                    )(
                                      z_jAgda_Witness["at"](null)(z_jAgda_Witness["oneBit"])(b)
                                ) ) )(
                                  exports["_&_"]("\n  p_")(
                                    exports["_&_"](
                                      z_jAgda_Agda_Builtin_String["primShowNat"](a)
                                    )(
                                      exports["_&_"](" = 1: ")(
                                        exports["_&_"](
                                          exports["bool"](
                                            z_jAgda_Witness["eval"](
                                                e => z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
                                            )(
                                              z_jAgda_Witness["at"](null)(z_jAgda_Witness["oneBit"])(b)
                                        ) ) )(
                                          exports["_&_"]("\n\n")(
                                            exports["_&_"]("Frege certificate: ")(
                                              exports["_&_"](
                                                z_jAgda_Agda_Builtin_String["primShowNat"](exports["Trace"]["lastLine"](d))
                                              )(
                                                exports["_&_"](" lines; conclusion on line ")(
                                                  exports["_&_"](
                                                    z_jAgda_Agda_Builtin_String["primShowNat"](exports["Trace"]["resultLine"](d))
                                                  )(
                                                    exports["_&_"](". Final six lines:\n")(
                                                      exports["joinReverse"](
                                                        exports["lastFew"](6n)(exports["Trace"]["lines"](d))
                                                      )("")
  ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
  )(
    exports["lineFor"](null)(
      z_jAgda_Witness["bit"](null)(b)(z_jAgda_Witness["Fin"]["first"](null))
    )(c)(null)(
      exports["trace"](0n)(0n)(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )
  )(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(z_jAgda_Witness["oneBit"])(
            z_jAgda_Witness["select"](z_jAgda_Witness["one"])(z_jAgda_Witness["oneBit"])(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(z_jAgda_Witness["complements"](a))
    ) ) ) ) )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(z_jAgda_Witness["Axiom"]["DN"](null))
    )(
      z_jAgda_Witness["ded"](null)(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["at"](null)(z_jAgda_Witness["oneBit"])(
            z_jAgda_Witness["select"](z_jAgda_Witness["one"])(z_jAgda_Witness["oneBit"])(
              z_jAgda_Witness["uses"](null)(null)(null)(null)(z_jAgda_Witness["complements"](a))
      ) ) ) )(z_jAgda_Witness["F"]["bot"])(
        z_jAgda_Witness["replay"](null)(null)(null)(z_jAgda_Witness["oneBit"])(z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["complements"](a))(z_jAgda_Witness["Extend"]["old"])(
          z_jAgda_Witness["refuteCandidate"](z_jAgda_Witness["one"])(null)(z_jAgda_Witness["oneBit"])(
            z_jAgda_Witness["uses"](null)(null)(null)(null)(z_jAgda_Witness["complements"](a))
  ) ) ) ) )
  )(
    z_jAgda_Witness["select"](z_jAgda_Witness["one"])(z_jAgda_Witness["oneBit"])(
      z_jAgda_Witness["uses"](null)(null)(null)(null)(z_jAgda_Witness["complements"](a))
  ) );
exports["_&_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];

;export default exports;

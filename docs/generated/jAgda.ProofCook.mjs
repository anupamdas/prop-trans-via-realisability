import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Adapter  from "./jAgda.Adapter.mjs";
import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookCache  from "./jAgda.CookCache.mjs";
import z_jAgda_CookDAG  from "./jAgda.CookDAG.mjs";
import z_jAgda_CookShared  from "./jAgda.CookShared.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";
import z_jAgda_ProofInput  from "./jAgda.ProofInput.mjs";
import z_jAgda_ProofModel  from "./jAgda.ProofModel.mjs";

const exports = {};

exports["Ax"] = {};
exports["Proof"] = {};
exports["Positions"] = {};
exports["_⇒_"] = a => b => z_jAgda_CookShared["orF"](z_jAgda_CookShared["notF"](a))(b);
exports["Ax"]["k"] = a => b => ["k",a,b];
exports["Ax"]["s"] = a => b => c => ["s",a,b,c];
exports["Ax"]["ident"] = a => ["ident",a];
exports["Ax"]["dne"] = a => ["dne",a];
exports["Ax"]["xor-self"] = a => ["xor-self",a];
exports["Ax"]["and-intro"] = a => b => ["and-intro",a,b];
exports["Proof"]["ax"] = a => b => ["ax",a,b];
exports["Proof"]["mp"] = a => b => c => d => ["mp",a,b,c,d];
exports["word-refl"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => exports["Proof"]["ax"](
        z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_CookShared["operations"])(a)(a)
      )(exports["Ax"]["one"]),
      "_∷_": (b,c) => exports["Proof"]["mp"](
        exports[
        "_NameId 66 (ModuleNameHash 5265996358080432148)"
        ]["tail"](null)(c)
      )(
        exports[
        "_NameId 66 (ModuleNameHash 5265996358080432148)"
        ]["both"](b)(c)
      )(
        exports["Proof"]["mp"](
          exports[
          "_NameId 66 (ModuleNameHash 5265996358080432148)"
          ]["head"](b)(null)
        )(
          exports["_⇒_"](
            exports[
            "_NameId 66 (ModuleNameHash 5265996358080432148)"
            ]["tail"](null)(c)
          )(
            exports[
            "_NameId 66 (ModuleNameHash 5265996358080432148)"
            ]["both"](b)(c)
        ) )(
          exports["Proof"]["ax"](
            exports["_⇒_"](
              exports[
              "_NameId 66 (ModuleNameHash 5265996358080432148)"
              ]["head"](b)(null)
            )(
              exports["_⇒_"](
                exports[
                "_NameId 66 (ModuleNameHash 5265996358080432148)"
                ]["tail"](null)(c)
              )(
                exports[
                "_NameId 66 (ModuleNameHash 5265996358080432148)"
                ]["both"](b)(c)
          ) ) )(
            exports["Ax"]["and-intro"](
              exports[
              "_NameId 66 (ModuleNameHash 5265996358080432148)"
              ]["head"](b)(null)
            )(
              exports[
              "_NameId 66 (ModuleNameHash 5265996358080432148)"
              ]["tail"](null)(c)
        ) ) )(
          exports["Proof"]["ax"](
            exports[
            "_NameId 66 (ModuleNameHash 5265996358080432148)"
            ]["head"](b)(null)
          )(exports["Ax"]["xor-self"](b))
      ) )(exports["word-refl"](c))
  } );
exports[
"_NameId 66 (ModuleNameHash 5265996358080432148)"
] = {};
exports[
"_NameId 66 (ModuleNameHash 5265996358080432148)"
]["head"] = a => b => z_jAgda_CookShared["notF"](z_jAgda_CookShared["xorF"](a)(a));
exports[
"_NameId 66 (ModuleNameHash 5265996358080432148)"
]["tail"] = a => b => z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_CookShared["operations"])(b)(b);
exports[
"_NameId 66 (ModuleNameHash 5265996358080432148)"
]["both"] = a => b => z_jAgda_CookShared["andF"](
    exports[
    "_NameId 66 (ModuleNameHash 5265996358080432148)"
    ]["head"](a)(null)
  )(
    exports[
    "_NameId 66 (ModuleNameHash 5265996358080432148)"
    ]["tail"](null)(b)
  );
exports["AtWidth"] = {};
exports["AtWidth"]["E"] = a => b => z_jAgda_Cook["Interpret"]["form"](null)(z_jAgda_CookShared["operations"])(z_jAgda_Adapter["cookFormula"](b))(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      z_jAgda_Cook["map"](null)(null)(z_jAgda_CookShared["variableBit"])(z_jAgda_Cook["indices"](0n)(a))
    )(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) );
exports["AtWidth"]["rr"] = a => b => c => d => e => (d[0] == "axK") ? (c[0] == "imp") ? (c[2][0] == "imp") ? exports["Proof"]["ax"](
    exports["AtWidth"]["E"](a)(
      z_jAgda_Input["Form"]["imp"](c[1])(
        z_jAgda_Input["Form"]["imp"](c[2][1])(c[1])
  ) ) )(
    exports["Ax"]["k"](exports["AtWidth"]["E"](a)(c[1]))(exports["AtWidth"]["E"](a)(c[2][1]))
  )
  : undefined
  : undefined
  : (d[0] == "axS") ? (c[0] == "imp") ? (c[1][0] == "imp") ? (c[1][2][0] == "imp") ? exports["Proof"]["ax"](
    exports["AtWidth"]["E"](a)(
      z_jAgda_Input["Form"]["imp"](c[1])(
        z_jAgda_Input["Form"]["imp"](
          z_jAgda_Input["Form"]["imp"](c[1][1])(c[1][2][1])
        )(
          z_jAgda_Input["Form"]["imp"](c[1][1])(c[1][2][2])
  ) ) ) )(
    exports["Ax"]["s"](exports["AtWidth"]["E"](a)(c[1][1]))(
      exports["AtWidth"]["E"](a)(c[1][2][1])
    )(
      exports["AtWidth"]["E"](a)(c[1][2][2])
  ) )
  : undefined
  : undefined
  : undefined
  : (d[0] == "identity") ? (c[0] == "imp") ? exports["Proof"]["ax"](
    exports["AtWidth"]["E"](a)(
      z_jAgda_Input["Form"]["imp"](c[1])(c[1])
  ) )(
    exports["Ax"]["ident"](exports["AtWidth"]["E"](a)(c[1]))
  )
  : undefined
  : (d[0] == "doubleNegation") ? (c[0] == "imp") ? (c[1][0] == "neg") ? (c[1][1][0] == "neg") ? exports["Proof"]["ax"](
    exports["AtWidth"]["E"](a)(
      z_jAgda_Input["Form"]["imp"](c[1])(c[1][1][1])
  ) )(
    exports["Ax"]["dne"](
      exports["AtWidth"]["E"](a)(c[1][1][1])
  ) )
  : undefined
  : undefined
  : undefined
  : (d[0] == "reflexivity") ? (c[0] == "eq") ? exports["word-refl"](
    z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_CookShared["operations"])(z_jAgda_Adapter["cookTerm"](c[1]))(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        z_jAgda_Cook["map"](null)(null)(z_jAgda_CookShared["variableBit"])(z_jAgda_Cook["indices"](0n)(a))
      )(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )
  : undefined
  : (d[0] == "apply") ? exports["Proof"]["mp"](exports["AtWidth"]["E"](a)(d[1]))(exports["AtWidth"]["E"](a)(c))(
    e(z_jAgda_Input["Form"]["imp"](d[1])(c))(d[3])
  )(e(d[1])(d[4]))
  : undefined;
exports["AtWidth"]["line"] = a => b => c => d => e => (d[0] == "extend") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "_∷_": (f,g) => (e[0] == "here") ? exports["AtWidth"]["rr"](a)(null)(c)(d[4])(
          h => exports["AtWidth"]["line"](a)(g)(h)(d[3])
      )
      : (e[0] == "there") ? exports["AtWidth"]["line"](a)(g)(c)(d[3])(e[3])
      : undefined
  } )
  : undefined;
exports["compile"] = a => b => c => d => exports["AtWidth"]["line"](a)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](b)(c)
  )(b)(d)(
    z_jAgda_ProofInput["At"]["here"](null)
  );
exports["Sound"] = {};
exports["Sound"]["h"] = a => z_jAgda_CookShared["read"](a);
exports["axName"] = a => b => (b[0] == "k") ? "K"
  : (b[0] == "s") ? "S"
  : (b[0] == "ident") ? "ID"
  : (b[0] == "dne") ? "DNE"
  : (b[0] == "one") ? "TRUE"
  : (b[0] == "xor-self") ? "NOT-XOR-SELF"
  : (b[0] == "and-intro") ? "AND-INTRO"
  : undefined;
exports["params"] = a => b => (b[0] == "k") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[2])(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )
  : (b[0] == "s") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[3])(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )
  : (b[0] == "ident") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )
  : (b[0] == "dne") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )
  : (b[0] == "one") ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (b[0] == "xor-self") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )
  : (b[0] == "and-intro") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[2])(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )
  : undefined;
exports["Trace"] = {};
exports["Trace"]["heap"] = a => (a[0] == "trace") ? a[1]
  : undefined;
exports["Trace"]["last"] = a => (a[0] == "trace") ? a[2]
  : undefined;
exports["Trace"]["newest"] = a => (a[0] == "trace") ? a[3]
  : undefined;
exports["trace"] = a => b => c => ["trace",a,b,c];
exports["NodeList"] = {};
exports["NodeList"]["heap'"] = a => (a[0] == "nodes") ? a[1]
  : undefined;
exports["NodeList"]["args"] = a => (a[0] == "nodes") ? a[2]
  : undefined;
exports["nodes"] = a => b => ["nodes",a,b];
exports["Placed"] = {};
exports["Placed"]["target"] = a => (a[0] == "placed") ? a[1]
  : undefined;
exports["Placed"]["label"] = a => (a[0] == "placed") ? a[2]
  : undefined;
exports["placed"] = a => b => ["placed",a,b];
exports["placeNet"] = a => b => (
    c => exports["placed"](
    z_jAgda_CookShared["Import"]["destination"](c)
  )(
    z_jAgda_CookShared["ren"](c)(z_jAgda_CookShared["Net"]["pinN"](a))
  )
  )(
    z_jAgda_CookShared["transfer"](b)(
      z_jAgda_Cook["Store"]["newest"](
        z_jAgda_CookCache["Indexed"]["raw"](
          z_jAgda_CookShared["Net"]["indexN"](a)
  ) ) ) );
exports["place"] = a => exports["placeNet"](z_jAgda_CookShared["unwrap"](a));
exports["intern-list"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => exports["nodes"](b)(a),
      "_∷_": (c,d) => (
        e => (
        f => (
        g => (g[0] == "nodes") ? exports["nodes"](g[1])(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(g[2])
      )
      : undefined
      )(exports["intern-list"](d)(e))
      )(
        z_jAgda_CookShared["ren"](
          z_jAgda_CookShared["transfer"](b)(
            z_jAgda_Cook["Store"]["newest"](
              z_jAgda_CookCache["Indexed"]["raw"](
                z_jAgda_CookShared["Net"]["indexN"](z_jAgda_CookShared["unwrap"](c))
        ) ) ) )(
          z_jAgda_CookShared["Net"]["pinN"](z_jAgda_CookShared["unwrap"](c))
      ) )
      )(
        z_jAgda_CookShared["Import"]["destination"](
          z_jAgda_CookShared["transfer"](b)(
            z_jAgda_Cook["Store"]["newest"](
              z_jAgda_CookCache["Indexed"]["raw"](
                z_jAgda_CookShared["Net"]["indexN"](z_jAgda_CookShared["unwrap"](c))
  ) ) ) ) ) } );
exports["wire-names"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => "",
      "_∷_": (b,c) => z_jAgda_ProofInput["_++_"](" ")(
        z_jAgda_ProofInput["_++_"](z_jAgda_Cook["ref"](b))(exports["wire-names"](c))
  ) } );
exports["put"] = a => b => c => d => (d[0] == "trace") ? (
    e => (e[0] == "nodes") ? (
    f => (
    g => exports["trace"](f)( (
      h => i => agdaRTS.uprimIntegerPlus(h,i)
    )(1n)(d[2])
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      z_jAgda_ProofInput["_++_"]("L")(
        z_jAgda_ProofInput["_++_"](
          z_jAgda_Agda_Builtin_String["primShowNat"]( (
              h => i => agdaRTS.uprimIntegerPlus(h,i)
            )(1n)(d[2])
        ) )(
          z_jAgda_ProofInput["_++_"]("  ")(
            z_jAgda_ProofInput["_++_"](z_jAgda_Cook["ref"](g))(
              z_jAgda_ProofInput["_++_"]("    ")(
                z_jAgda_ProofInput["_++_"](b)(exports["wire-names"](e[2]))
    ) ) ) ) ) )(d[3])
  )
  )(
    z_jAgda_CookShared["ren"](
      z_jAgda_CookShared["transfer"](e[1])(
        z_jAgda_Cook["Store"]["newest"](
          z_jAgda_CookCache["Indexed"]["raw"](
            z_jAgda_CookShared["Net"]["indexN"](z_jAgda_CookShared["unwrap"](a))
    ) ) ) )(
      z_jAgda_CookShared["Net"]["pinN"](z_jAgda_CookShared["unwrap"](a))
  ) )
  )(
    z_jAgda_CookShared["Import"]["destination"](
      z_jAgda_CookShared["transfer"](e[1])(
        z_jAgda_Cook["Store"]["newest"](
          z_jAgda_CookCache["Indexed"]["raw"](
            z_jAgda_CookShared["Net"]["indexN"](z_jAgda_CookShared["unwrap"](a))
  ) ) ) ) )
  : undefined
  )(exports["intern-list"](c)(d[1]))
  : undefined;
exports["mp-label"] = a => b => z_jAgda_ProofInput["_++_"]("MP L")(
    z_jAgda_ProofInput["_++_"](
      z_jAgda_Agda_Builtin_String["primShowNat"](a)
    )(
      z_jAgda_ProofInput["_++_"](" L")(
        z_jAgda_Agda_Builtin_String["primShowNat"](b)
  ) ) );
exports["write"] = a => b => c => (b[0] == "ax") ? exports["put"](a)(exports["axName"](null)(b[2]))(exports["params"](null)(b[2]))(c)
  : (b[0] == "mp") ? (
    d => (
    e => exports["put"](b[2])(
    exports["mp-label"](exports["Trace"]["last"](d))(exports["Trace"]["last"](e))
  )(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(e)
  )(exports["write"](b[1])(b[4])(d))
  )(
    exports["write"](exports["_⇒_"](b[1])(b[2]))(b[3])(c)
  )
  : undefined;
exports["concat-lines"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => "",
      "_∷_": (b,c) => z_jAgda_ProofInput["_++_"](b)(
        z_jAgda_ProofInput["_++_"]("\n")(exports["concat-lines"](c))
  ) } );
exports["show-trace"] = a => (a[0] == "trace") ? z_jAgda_ProofInput["_++_"]("Circuit gates\n")(
    z_jAgda_ProofInput["_++_"](
      z_jAgda_Cook["renderFrom"](0n)(
        z_jAgda_Cook["revOn"](null)(
          z_jAgda_Cook["Store"]["newest"](
            z_jAgda_CookCache["Indexed"]["raw"](a[1])
        ) )(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
    ) ) )(
      z_jAgda_ProofInput["_++_"]("\nCircuit Frege proof\n")(
        z_jAgda_ProofInput["_++_"](
          exports["concat-lines"](
            z_jAgda_Cook["revOn"](null)(a[3])(
              z_jAgda_Agda_Builtin_List["List"]["[]"]
        ) ) )(
          z_jAgda_ProofInput["_++_"]("Conclusion: L")(
            z_jAgda_Agda_Builtin_String["primShowNat"](a[2])
  ) ) ) ) )
  : undefined;
exports["Positions"]["cons"] = a => b => c => d => ["cons",a,b,c,d];
exports["prior"] = a => b => c => d => (c[0] == "here") ? (e => f => agdaRTS.primSeq(e,f))(a)((d[0] == "cons") ? d[3]: undefined)
  : (c[0] == "there") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "_∷_": (e,f) => (d[0] == "cons") ? exports["prior"](f)(null)(c[3])(d[4])
      : undefined
  } )
  : undefined;
exports["Compilation"] = {};
exports["Compilation"]["program"] = a => (a[0] == "compiled") ? a[1]
  : undefined;
exports["Compilation"]["positions"] = a => (a[0] == "compiled") ? a[2]
  : undefined;
exports["compiled"] = a => b => ["compiled",a,b];
exports["Print"] = {};
exports["Print"][
"_NameId 686 (ModuleNameHash 5265996358080432148)"
] = {};
exports["Print"][
"_NameId 686 (ModuleNameHash 5265996358080432148)"
]["E"] = a => exports["AtWidth"]["E"](a);
exports["Print"]["addRule"] = a => b => c => d => e => (d[0] == "axK") ? (c[0] == "imp") ? (c[2][0] == "imp") ? exports["write"](
    exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1]))(
      exports["_⇒_"](exports["AtWidth"]["E"](a)(c[2][1]))(exports["AtWidth"]["E"](a)(c[1]))
  ) )(
    exports["Proof"]["ax"](
      exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1]))(
        exports["_⇒_"](exports["AtWidth"]["E"](a)(c[2][1]))(exports["AtWidth"]["E"](a)(c[1]))
    ) )(
      exports["Ax"]["k"](exports["AtWidth"]["E"](a)(c[1]))(exports["AtWidth"]["E"](a)(c[2][1]))
  ) )
  : undefined
  : undefined
  : (d[0] == "axS") ? (c[0] == "imp") ? (c[1][0] == "imp") ? (c[1][2][0] == "imp") ? exports["write"](
    exports["_⇒_"](
      exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1][1]))(
        exports["_⇒_"](
          exports["AtWidth"]["E"](a)(c[1][2][1])
        )(
          exports["AtWidth"]["E"](a)(c[1][2][2])
    ) ) )(
      exports["_⇒_"](
        exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1][1]))(
          exports["AtWidth"]["E"](a)(c[1][2][1])
      ) )(
        exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1][1]))(
          exports["AtWidth"]["E"](a)(c[1][2][2])
  ) ) ) )(
    exports["Proof"]["ax"](
      exports["_⇒_"](
        exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1][1]))(
          exports["_⇒_"](
            exports["AtWidth"]["E"](a)(c[1][2][1])
          )(
            exports["AtWidth"]["E"](a)(c[1][2][2])
      ) ) )(
        exports["_⇒_"](
          exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1][1]))(
            exports["AtWidth"]["E"](a)(c[1][2][1])
        ) )(
          exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1][1]))(
            exports["AtWidth"]["E"](a)(c[1][2][2])
    ) ) ) )(
      exports["Ax"]["s"](exports["AtWidth"]["E"](a)(c[1][1]))(
        exports["AtWidth"]["E"](a)(c[1][2][1])
      )(
        exports["AtWidth"]["E"](a)(c[1][2][2])
  ) ) )
  : undefined
  : undefined
  : undefined
  : (d[0] == "identity") ? (c[0] == "imp") ? exports["write"](
    exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1]))(exports["AtWidth"]["E"](a)(c[1]))
  )(
    exports["Proof"]["ax"](
      exports["_⇒_"](exports["AtWidth"]["E"](a)(c[1]))(exports["AtWidth"]["E"](a)(c[1]))
    )(
      exports["Ax"]["ident"](exports["AtWidth"]["E"](a)(c[1]))
  ) )
  : undefined
  : (d[0] == "doubleNegation") ? (c[0] == "imp") ? (c[1][0] == "neg") ? (c[1][1][0] == "neg") ? exports["write"](
    exports["_⇒_"](
      z_jAgda_CookShared["notF"](
        z_jAgda_CookShared["notF"](
          exports["AtWidth"]["E"](a)(c[1][1][1])
    ) ) )(
      exports["AtWidth"]["E"](a)(c[1][1][1])
  ) )(
    exports["Proof"]["ax"](
      exports["_⇒_"](
        z_jAgda_CookShared["notF"](
          z_jAgda_CookShared["notF"](
            exports["AtWidth"]["E"](a)(c[1][1][1])
      ) ) )(
        exports["AtWidth"]["E"](a)(c[1][1][1])
    ) )(
      exports["Ax"]["dne"](
        exports["AtWidth"]["E"](a)(c[1][1][1])
  ) ) )
  : undefined
  : undefined
  : undefined
  : (d[0] == "reflexivity") ? (c[0] == "eq") ? exports["write"](
    z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_CookShared["operations"])(
      z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_CookShared["operations"])(z_jAgda_Adapter["cookTerm"](c[1]))(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          z_jAgda_Cook["map"](null)(null)(z_jAgda_CookShared["variableBit"])(z_jAgda_Cook["indices"](0n)(a))
        )(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
    ) ) )(
      z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_CookShared["operations"])(z_jAgda_Adapter["cookTerm"](c[1]))(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          z_jAgda_Cook["map"](null)(null)(z_jAgda_CookShared["variableBit"])(z_jAgda_Cook["indices"](0n)(a))
        )(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) ) )(
    exports["word-refl"](
      z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_CookShared["operations"])(z_jAgda_Adapter["cookTerm"](c[1]))(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          z_jAgda_Cook["map"](null)(null)(z_jAgda_CookShared["variableBit"])(z_jAgda_Cook["indices"](0n)(a))
        )(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) ) )
  : undefined
  : (d[0] == "apply") ? exports["put"](exports["AtWidth"]["E"](a)(c))(
    exports["mp-label"](exports["prior"](b)(null)(d[3])(e))(exports["prior"](b)(null)(d[4])(e))
  )(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )
  : undefined;
exports["Print"]["lines"] = a => b => c => (c[0] == "empty") ? exports["compiled"](
    exports["trace"](z_jAgda_CookCache["emptyIndex"])(0n)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(exports["Positions"]["nil"])
  : (c[0] == "extend") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "_∷_": (d,e) => (
        f => (f[0] == "compiled") ? (
        g => exports["compiled"](g)(
        exports["Positions"]["cons"](d)(e)(exports["Trace"]["last"](g))(f[2])
      )
      )(
        exports["Print"]["addRule"](a)(e)(d)(c[4])(f[2])(f[1])
      )
      : undefined
      )(exports["Print"]["lines"](a)(e)(c[3]))
  } )
  : undefined;
exports["render"] = a => b => c => exports["show-trace"](
    exports["Compilation"]["program"](exports["Print"]["lines"](a)(b)(c))
  );
exports["Ax"]["one"] = ["one"];
exports["Positions"]["nil"] = ["nil"];

;export default exports;

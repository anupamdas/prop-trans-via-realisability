import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Maybe  from "./jAgda.Agda.Builtin.Maybe.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";

const exports = {};

exports["Command"] = {};
exports["At"] = {};
exports["Rule"] = {};
exports["Derivation"] = {};
exports["Result"] = {};
exports["Command"]["K"] = a => b => ["K",a,b];
exports["Command"]["S"] = a => b => c => ["S",a,b,c];
exports["Command"]["ID"] = a => ["ID",a];
exports["Command"]["DNE"] = a => ["DNE",a];
exports["Command"]["REFL"] = a => ["REFL",a];
exports["Command"]["MP"] = a => b => ["MP",a,b];
exports["At"]["here"] = a => ["here",a];
exports["At"]["there"] = a => b => c => ["there",a,b,c];
exports["kForm"] = a => b => z_jAgda_Input["Form"]["imp"](a)(z_jAgda_Input["Form"]["imp"](b)(a));
exports["sForm"] = a => b => c => z_jAgda_Input["Form"]["imp"](
    z_jAgda_Input["Form"]["imp"](a)(z_jAgda_Input["Form"]["imp"](b)(c))
  )(
    z_jAgda_Input["Form"]["imp"](z_jAgda_Input["Form"]["imp"](a)(b))(z_jAgda_Input["Form"]["imp"](a)(c))
  );
exports["Rule"]["axK"] = a => b => ["axK",a,b];
exports["Rule"]["axS"] = a => b => c => ["axS",a,b,c];
exports["Rule"]["identity"] = a => ["identity",a];
exports["Rule"]["doubleNegation"] = a => ["doubleNegation",a];
exports["Rule"]["reflexivity"] = a => ["reflexivity",a];
exports["Rule"]["apply"] = a => b => c => d => ["apply",a,b,c,d];
exports["Derivation"]["extend"] = a => b => c => d => ["extend",a,b,c,d];
exports["lookup"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"],
      "_∷_": (c,d) => (b == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
        z_jAgda_Agda_Builtin_Sigma["_,_"](c)(exports["At"]["here"](null))
      )
      : (
        e => (
        f => (f[0] == "just") ? (f[1][0] == "_,_") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](
        z_jAgda_Agda_Builtin_Sigma["_,_"](f[1][1])(
          exports["At"]["there"](null)(null)(f[1][2])
      ) )
      : undefined
      : (f[0] == "nothing") ? f
      : undefined
      )(exports["lookup"](d)(e))
      )( (
          e => f => agdaRTS.uprimIntegerMinus(e,f)
        )(b)(1n)
  ) } );
exports["position"] = a => b => (b == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  : (a == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  : (
    c => (b == 1n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](c)
  : exports["position"](c)( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["get"] = a => b => c => (
    d => (d[0] == "just") ? exports["lookup"](a)(d[1])
  : (d[0] == "nothing") ? d
  : undefined
  )(exports["position"](b)(c));
exports["Result"]["good"] = a => ["good",a];
exports["Result"]["bad"] = a => ["bad",a];
exports["step"] = a => b => c => (c[0] == "K") ? exports["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](exports["kForm"](c[1])(c[2]))(exports["Rule"]["axK"](null)(null))
  )
  : (c[0] == "S") ? exports["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](exports["sForm"](c[1])(c[2])(c[3]))(
      exports["Rule"]["axS"](null)(null)(null)
  ) )
  : (c[0] == "ID") ? exports["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_Input["Form"]["imp"](c[1])(c[1])
    )(exports["Rule"]["identity"](null))
  )
  : (c[0] == "DNE") ? exports["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_Input["Form"]["imp"](
        z_jAgda_Input["Form"]["neg"](z_jAgda_Input["Form"]["neg"](c[1]))
      )(c[1])
    )(
      exports["Rule"]["doubleNegation"](null)
  ) )
  : (c[0] == "REFL") ? exports["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](
      z_jAgda_Input["Form"]["eq"](c[1])(c[1])
    )(exports["Rule"]["reflexivity"](null))
  )
  : (c[0] == "MP") ? (
    d => (
    e => (d[0] == "just") ? (e[0] == "just") ? (d[1][0] == "_,_") ? (
    f => (d[1][1][0] == "imp") ? (e[1][0] == "_,_") ? (
    g => (g[0] == "just") ? exports["Result"]["good"](
    z_jAgda_Agda_Builtin_Sigma["_,_"](d[1][1][2])(
      exports["Rule"]["apply"](d[1][1][1])(null)(d[1][2])(e[1][2])
  ) )
  : (g[0] == "nothing") ? exports["Result"]["bad"]("modus ponens antecedents differ")
  : undefined
  )(
    z_jAgda_Input["same"](d[1][1][1])(e[1][1])
  )
  : undefined
  : f()
  )(
    () => exports["Result"]["bad"](
      "first reference must prove an implication"
  ) )
  : undefined
  : (e[0] == "nothing") ? exports["Result"]["bad"](
    exports["_++_"]("invalid antecedent reference ")(
      z_jAgda_Agda_Builtin_String["primShowNat"](c[2])
  ) )
  : undefined
  : (d[0] == "nothing") ? exports["Result"]["bad"](
    exports["_++_"]("invalid implication reference ")(
      z_jAgda_Agda_Builtin_String["primShowNat"](c[1])
  ) )
  : undefined
  )( (
      e => (e[0] == "just") ? exports["lookup"](a)(e[1])
    : (e[0] == "nothing") ? e
    : undefined
    )(exports["position"](b)(c[2]))
  )
  )( (
      d => (d[0] == "just") ? exports["lookup"](a)(d[1])
    : (d[0] == "nothing") ? d
    : undefined
    )(exports["position"](b)(c[1]))
  )
  : undefined;
exports["Checked"] = {};
exports["Checked"]["conclusions"] = a => (a[0] == "checked") ? a[1]
  : undefined;
exports["Checked"]["derivation"] = a => (a[0] == "checked") ? a[2]
  : undefined;
exports["checked"] = a => b => ["checked",a,b];
exports["checkFrom"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    d,
    {
      "[]": () => exports["Result"]["good"](exports["checked"](a)(b)),
      "_∷_": (e,f) => (
        g => (g[0] == "good") ? (g[1][0] == "_,_") ? exports["checkFrom"](
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](g[1][1])(a)
      )(
        exports["Derivation"]["extend"](null)(null)(b)(g[1][2])
      )( (
          h => i => agdaRTS.uprimIntegerPlus(h,i)
        )(1n)(c)
      )(f)
      : undefined
      : (g[0] == "bad") ? exports["Result"]["bad"](
        exports["_++_"]("Line ")(
          exports["_++_"](
            z_jAgda_Agda_Builtin_String["primShowNat"]( (
                h => i => agdaRTS.uprimIntegerPlus(h,i)
              )(1n)(c)
          ) )(exports["_++_"](": ")(g[1]))
      ) )
      : undefined
      )(exports["step"](a)(c)(e))
  } );
exports["check"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => exports["Result"]["bad"]("Enter at least one proof line."),
      "_∷_": (b,c) => exports["checkFrom"](
        z_jAgda_Agda_Builtin_List["List"]["[]"]
      )(exports["Derivation"]["empty"])(0n)(a)
  } );
exports["Derivation"]["empty"] = ["empty"];
exports["_++_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];

;export default exports;

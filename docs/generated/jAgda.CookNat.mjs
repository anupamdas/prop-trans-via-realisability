import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookArithmetic  from "./jAgda.CookArithmetic.mjs";
import z_jAgda_CookDAG  from "./jAgda.CookDAG.mjs";
import z_jAgda_CookSharp  from "./jAgda.CookSharp.mjs";

const exports = {};

exports["formNat"] = a => b => (a[0] == "bot") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (a[0] == "top") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (a[0] == "eq") ? (
    c => d => agdaRTS.uprimIntegerEqual(c,d)
  )(
    z_jAgda_CookArithmetic["termNat"](a[1])(b)
  )(
    z_jAgda_CookArithmetic["termNat"](a[2])(b)
  )
  : (a[0] == "lt") ? (
    c => d => agdaRTS.uprimIntegerLessThan(c,d)
  )(
    z_jAgda_CookArithmetic["termNat"](a[1])(b)
  )(
    z_jAgda_CookArithmetic["termNat"](a[2])(b)
  )
  : (a[0] == "neg") ? z_jAgda_Cook["notB"](exports["formNat"](a[1])(b))
  : (a[0] == "conj") ? z_jAgda_Cook["andB"](exports["formNat"](a[1])(b))(exports["formNat"](a[2])(b))
  : (a[0] == "disj") ? z_jAgda_Cook["orB"](exports["formNat"](a[1])(b))(exports["formNat"](a[2])(b))
  : (a[0] == "imp") ? z_jAgda_Cook["orB"](
    z_jAgda_Cook["notB"](exports["formNat"](a[1])(b))
  )(exports["formNat"](a[2])(b))
  : (a[0] == "allLen") ? z_jAgda_CookSharp["upto"](z_jAgda_Cook["Mode"]["universal"])(
    z_jAgda_CookSharp["bitLength"](
      z_jAgda_CookArithmetic["termNat"](a[1])(b)
  ) )(
      c => exports["formNat"](a[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](c)(b)
  ) )
  : (a[0] == "exLen") ? z_jAgda_CookSharp["upto"](z_jAgda_Cook["Mode"]["existential"])(
    z_jAgda_CookSharp["bitLength"](
      z_jAgda_CookArithmetic["termNat"](a[1])(b)
  ) )(
      c => exports["formNat"](a[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](c)(b)
  ) )
  : undefined;
exports[
"_NameId 142 (ModuleNameHash 16352941769548622629)"
] = {};
exports[
"_NameId 142 (ModuleNameHash 16352941769548622629)"
]["w"] = a => b => c => d => e => z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_Cook["boolean"])(b)(d);
exports[
"_NameId 142 (ModuleNameHash 16352941769548622629)"
]["F"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["form"](null)(z_jAgda_Cook["boolean"])(c)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      z_jAgda_Cook["Interpret"]["number"](null)(z_jAgda_Cook["boolean"])(f)
    )(d)
  );
exports[
"_NameId 142 (ModuleNameHash 16352941769548622629)"
]["G"] = a => b => c => d => e => f => exports["formNat"](c)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(
      z_jAgda_Cook["map"](null)(null)(z_jAgda_CookArithmetic["value"])(d)
  ) );
exports["Bits"] = {};
exports["Bits"]["fold"] = z_jAgda_Cook["Interpret"]["fold"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["form"] = z_jAgda_Cook["Interpret"]["form"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["fromBit"] = z_jAgda_Cook["Interpret"]["fromBit"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["guarded"] = z_jAgda_Cook["Interpret"]["guarded"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["join"] = z_jAgda_Cook["Interpret"]["join"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["neutral"] = z_jAgda_Cook["Interpret"]["neutral"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["number"] = z_jAgda_Cook["Interpret"]["number"](null)(z_jAgda_Cook["boolean"]);
exports["Bits"]["term"] = z_jAgda_Cook["Interpret"]["term"](null)(z_jAgda_Cook["boolean"]);

;export default exports;

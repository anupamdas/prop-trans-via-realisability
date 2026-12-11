import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookCorrect  from "./jAgda.CookCorrect.mjs";

const exports = {};

exports["double"] = a => (a == 0n) ? 0n
  : (
    b => (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(2n)(exports["double"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["digit"] = a => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {"false": () => 0n,"true": () => 1n}
  );
exports["value"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => 0n,
      "_∷_": (b,c) => (
        d => e => agdaRTS.uprimIntegerPlus(d,e)
      )(exports["digit"](b))(
        exports["double"](exports["value"](c))
  ) } );
exports["carry"] = a => b => c => z_jAgda_Cook["orB"](z_jAgda_Cook["andB"](b)(c))(
    z_jAgda_Cook["andB"](z_jAgda_Cook["xorB"](b)(c))(a)
  );
exports["lessCarry"] = a => b => c => (b == 0n) ? (c == 0n) ? a
  : z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (
    d => (c == 0n) ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (e => exports["lessCarry"](a)(d)(e))( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(c)(1n)
  )
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["low"] = a => b => c => z_jAgda_Cook["orB"](
    z_jAgda_Cook["andB"](z_jAgda_Cook["notB"](b))(c)
  )(
    z_jAgda_Cook["andB"](
      z_jAgda_Cook["notB"](z_jAgda_Cook["xorB"](b)(c))
    )(a)
  );
exports["nonzero"] = a => (a == 0n) ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : z_jAgda_Agda_Builtin_Bool["Bool"]["true"];
exports["halfNat"] = a => (a == 0n) ? 0n
  : (a == 1n) ? 0n
  : (
    b => (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(1n)(exports["halfNat"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(2n)
  );
exports["termNat"] = a => b => (a[0] == "var") ? z_jAgda_Cook["get"](null)(0n)(b)(a[1])
  : (a[0] == "lit") ? a[1]
  : (a[0] == "succ") ? (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(1n)(exports["termNat"](a[1])(b))
  : (a[0] == "half") ? exports["halfNat"](exports["termNat"](a[1])(b))
  : (a[0] == "dbl") ? exports["double"](exports["termNat"](a[1])(b))
  : (a[0] == "plus") ? (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(exports["termNat"](a[1])(b))(exports["termNat"](a[2])(b))
  : (a[0] == "times") ? (
    c => d => agdaRTS.uprimIntegerMultiply(c,d)
  )(exports["termNat"](a[1])(b))(exports["termNat"](a[2])(b))
  : undefined;
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
] = {};
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["addCarry"] = z_jAgda_Cook["Word"]["addCarry"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["any"] = z_jAgda_Cook["Word"]["any"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["borrow"] = z_jAgda_Cook["Word"]["borrow"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["eqW"] = z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["guard"] = z_jAgda_Cook["Word"]["guard"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["mulW"] = z_jAgda_Cook["Word"]["mulW"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 5863512339088626160)"
]["plusW"] = z_jAgda_Cook["Word"]["plusW"](null)(z_jAgda_Cook["boolean"]);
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

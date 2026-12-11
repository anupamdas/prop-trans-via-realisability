import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookArithmetic  from "./jAgda.CookArithmetic.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Cut"] = {};
exports["next"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => (b == 0n) ? 0n
      : (
        c => d => agdaRTS.uprimIntegerPlus(c,d)
      )(1n)(b),
      "true": () => (
        c => d => agdaRTS.uprimIntegerPlus(c,d)
      )(1n)(b)
  } );
exports["actual"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => 0n,
      "_∷_": (b,c) => exports["next"](b)(exports["actual"](c))
  } );
exports["bitLength"] = a => exports["actual"](z_jAgda_Cook["bits"](a));
exports["fits"] = a => b => (a == 0n) ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (
    c => (b == 0n) ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (d => exports["fits"](c)(d))( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["upto"] = a => b => c => (b == 0n) ? c(0n)
  : (
    d => z_jAgda_Cook["Interpret"]["join"](null)(z_jAgda_Cook["boolean"])(a)(c(b))(exports["upto"](a)(d)(c))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["short"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => (b == 0n) ? z_jAgda_PW["_≤_"]["z≤"](null)
      : z_jAgda_PW["≤refl"](exports["next"](a)(b)),
      "true": () => z_jAgda_PW["≤refl"](exports["next"](a)(b))
  } );
exports["width"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_PW["_≤_"]["z≤"](null),
      "_∷_": (b,c) => z_jAgda_PW["≤trans"](null)(null)(null)(
        exports["short"](b)(exports["actual"](c))
      )(
        z_jAgda_PW["_≤_"]["s≤"](null)(null)(exports["width"](c))
  ) } );
exports["Cut"]["inside"] = a => ["inside",a];
exports["Cut"]["outside"] = a => ["outside",a];
exports["cut"] = a => b => (a == 0n) ? exports["Cut"]["inside"](z_jAgda_PW["_≤_"]["z≤"](null))
  : (
    c => (b == 0n) ? exports["Cut"]["outside"](
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  )
  : (
    d => (
    e => (e[0] == "inside") ? exports["Cut"]["inside"](
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(e[1])
  )
  : (e[0] == "outside") ? exports["Cut"]["outside"](
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(e[1])
  )
  : undefined
  )(exports["cut"](c)(d))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["min"] = a => b => (a == 0n) ? 0n
  : (
    c => (b == 0n) ? 0n
  : (
    d => (
    e => f => agdaRTS.uprimIntegerPlus(e,f)
  )(1n)(exports["min"](c)(d))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["pred≤"] = a => b => c => (c[0] == "s≤") ? c[3]
  : undefined;
exports["guard-only"] = a => b => c => (
    d => (d[0] == "inside") ? d[1]
  : undefined
  )(
    exports["cut"](a)(exports["actual"](b))
  );
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
] = {};
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["addCarry"] = z_jAgda_Cook["Word"]["addCarry"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["any"] = z_jAgda_Cook["Word"]["any"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["borrow"] = z_jAgda_Cook["Word"]["borrow"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["eqW"] = z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["guard"] = z_jAgda_Cook["Word"]["guard"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["mulW"] = z_jAgda_Cook["Word"]["mulW"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 2 (ModuleNameHash 9990156694491720812)"
]["plusW"] = z_jAgda_Cook["Word"]["plusW"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 18 (ModuleNameHash 9990156694491720812)"
] = {};
exports[
"_NameId 18 (ModuleNameHash 9990156694491720812)"
]["fold"] = z_jAgda_Cook["Interpret"]["fold"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 18 (ModuleNameHash 9990156694491720812)"
]["guarded"] = z_jAgda_Cook["Interpret"]["guarded"](null)(z_jAgda_Cook["boolean"]);
exports[
"_NameId 18 (ModuleNameHash 9990156694491720812)"
]["join"] = z_jAgda_Cook["Interpret"]["join"](null)(z_jAgda_Cook["boolean"]);
exports["storage-bound"] = exports["width"];

;export default exports;

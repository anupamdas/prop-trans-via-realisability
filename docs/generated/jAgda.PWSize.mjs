import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Poly"] = {};
exports["Poly"]["K"] = a => ["K",a];
exports["Poly"]["plus"] = a => b => ["plus",a,b];
exports["Poly"]["times"] = a => b => ["times",a,b];
exports["value"] = a => b => (a[0] == "K") ? a[1]
  : (a[0] == "X") ? b
  : (a[0] == "plus") ? (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(exports["value"](a[1])(b))(exports["value"](a[2])(b))
  : (a[0] == "times") ? (
    c => d => agdaRTS.uprimIntegerMultiply(c,d)
  )(exports["value"](a[1])(b))(exports["value"](a[2])(b))
  : undefined;
exports["compose"] = a => b => (a[0] == "K") ? a
  : (a[0] == "X") ? b
  : (a[0] == "plus") ? exports["Poly"]["plus"](exports["compose"](a[1])(b))(exports["compose"](a[2])(b))
  : (a[0] == "times") ? exports["Poly"]["times"](exports["compose"](a[1])(b))(exports["compose"](a[2])(b))
  : undefined;
exports["≤sum-right"] = a => b => (a == 0n) ? z_jAgda_PW["≤refl"](b)
  : (c => exports["≤sum-right"](c)(b))( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["≤sum-left"] = a => b => (a == 0n) ? z_jAgda_PW["_≤_"]["z≤"](null)
  : (
    c => z_jAgda_PW["_≤_"]["s≤"](null)(null)(exports["≤sum-left"](c)(null))
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["sum-mono"] = a => b => c => d => e => f => (e[0] == "z≤") ? z_jAgda_PW["≤trans"](null)(null)(null)(f)(exports["≤sum-right"](b)(d))
  : (e[0] == "s≤") ? (
    g => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    exports["sum-mono"](null)(g)(null)(d)(e[3])(f)
  )
  )( (
      g => h => agdaRTS.uprimIntegerMinus(g,h)
    )(b)(1n)
  )
  : undefined;
exports["prod-mono"] = a => b => c => d => e => f => (e[0] == "z≤") ? z_jAgda_PW["_≤_"]["z≤"](null)
  : (e[0] == "s≤") ? (
    g => exports["sum-mono"](null)(d)(null)( (
      h => i => agdaRTS.uprimIntegerMultiply(h,i)
    )(g)(d)
  )(f)(
    exports["prod-mono"](null)(g)(null)(d)(e[3])(f)
  )
  )( (
      g => h => agdaRTS.uprimIntegerMinus(g,h)
    )(b)(1n)
  )
  : undefined;
exports["term-majorant"] = a => (a[0] == "lit") ? exports["Poly"]["K"](a[1])
  : (a[0] == "var") ? exports["Poly"]["X"]
  : (a[0] == "add") ? exports["Poly"]["plus"](exports["term-majorant"](a[1]))(exports["term-majorant"](a[2]))
  : (a[0] == "mul") ? exports["Poly"]["times"](exports["term-majorant"](a[1]))(exports["term-majorant"](a[2]))
  : undefined;
exports["bound-term"] = a => b => c => d => (a[0] == "lit") ? z_jAgda_PW["≤refl"](z_jAgda_PW["evalT"](a)(b))
  : (a[0] == "var") ? d(a[1])
  : (a[0] == "add") ? exports["sum-mono"](null)(
    exports["value"](exports["term-majorant"](a[1]))(c)
  )(null)(
    exports["value"](exports["term-majorant"](a[2]))(c)
  )(exports["bound-term"](a[1])(b)(c)(d))(exports["bound-term"](a[2])(b)(c)(d))
  : (a[0] == "mul") ? exports["prod-mono"](null)(
    exports["value"](exports["term-majorant"](a[1]))(c)
  )(null)(
    exports["value"](exports["term-majorant"](a[2]))(c)
  )(exports["bound-term"](a[1])(b)(c)(d))(exports["bound-term"](a[2])(b)(c)(d))
  : undefined;
exports["mass"] = a => (a[0] == "yesP") ? 1n
  : (a[0] == "noP") ? 1n
  : (a[0] == "atomP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(a[1])
  : (a[0] == "negP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["mass"](a[1]))
  : (a[0] == "andP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )( (
      b => c => agdaRTS.uprimIntegerPlus(b,c)
    )(1n)(exports["mass"](a[1]))
  )(exports["mass"](a[2]))
  : (a[0] == "orP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )( (
      b => c => agdaRTS.uprimIntegerPlus(b,c)
    )(1n)(exports["mass"](a[1]))
  )(exports["mass"](a[2]))
  : (a[0] == "impP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )( (
      b => c => agdaRTS.uprimIntegerPlus(b,c)
    )(1n)(exports["mass"](a[1]))
  )(exports["mass"](a[2]))
  : (a[0] == "allP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["masses"](a[1]))
  : (a[0] == "anyP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["masses"](a[1]))
  : undefined;
exports["masses"] = a => (a[0] == "nilP") ? 0n
  : (a[0] == "consP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(exports["masses"](a[2]))(exports["mass"](a[1]))
  : undefined;
exports["quantifier-majorant"] = a => b => exports["Poly"]["plus"](exports["Poly"]["K"](1n))(
    exports["Poly"]["times"](a)(
      exports["compose"](b)(
        exports["Poly"]["plus"](exports["Poly"]["X"])(a)
  ) ) );
exports["majorant"] = a => (a[0] == "top") ? exports["Poly"]["K"](1n)
  : (a[0] == "bot") ? exports["Poly"]["K"](1n)
  : (a[0] == "eq") ? exports["Poly"]["K"](1n)
  : (a[0] == "lt") ? exports["Poly"]["K"](1n)
  : (a[0] == "rel") ? exports["Poly"]["plus"](exports["Poly"]["K"](1n))(exports["term-majorant"](a[1]))
  : (a[0] == "neg") ? exports["Poly"]["plus"](exports["Poly"]["K"](1n))(exports["majorant"](a[1]))
  : (a[0] == "conj") ? exports["Poly"]["plus"](exports["Poly"]["K"](1n))(
    exports["Poly"]["plus"](exports["majorant"](a[1]))(exports["majorant"](a[2]))
  )
  : (a[0] == "disj") ? exports["Poly"]["plus"](exports["Poly"]["K"](1n))(
    exports["Poly"]["plus"](exports["majorant"](a[1]))(exports["majorant"](a[2]))
  )
  : (a[0] == "imp") ? exports["Poly"]["plus"](exports["Poly"]["K"](1n))(
    exports["Poly"]["plus"](exports["majorant"](a[1]))(exports["majorant"](a[2]))
  )
  : (a[0] == "allB") ? exports["quantifier-majorant"](exports["term-majorant"](a[1]))(exports["majorant"](a[2]))
  : (a[0] == "exB") ? exports["quantifier-majorant"](exports["term-majorant"](a[1]))(exports["majorant"](a[2]))
  : undefined;
exports["bound-extended"] = a => b => c => d => e => f => g => (g == 0n) ? z_jAgda_PW["≤trans"](null)(null)(null)(e)(exports["≤sum-right"](c)(d))
  : (
    h => z_jAgda_PW["≤trans"](null)(null)(null)(f(h))(exports["≤sum-left"](c)(null))
  )( (
      h => i => agdaRTS.uprimIntegerMinus(h,i)
    )(g)(1n)
  );
exports["advance"] = a => b => c => d => d;
exports["bound-range"] = a => b => c => d => e => f => g => (a == 0n) ? z_jAgda_PW["_≤_"]["z≤"](null)
  : (
    h => exports["sum-mono"](null)(e)(null)( (
      i => j => agdaRTS.uprimIntegerMultiply(i,j)
    )(h)(e)
  )(
    g(b)(
      z_jAgda_PW["≤trans"](null)(null)(null)(exports["≤sum-left"](b)(null))(f)
  ) )(
    exports["bound-range"](h)( (
        i => j => agdaRTS.uprimIntegerPlus(i,j)
      )(1n)(b)
    )(null)(null)(e)(f)(g)
  )
  )( (
      h => i => agdaRTS.uprimIntegerMinus(h,i)
    )(a)(1n)
  );
exports["mass-constant"] = a => (b => c => agdaRTS.primSeq(b,c))(a)(
    z_jAgda_PW["≤refl"](
      exports["mass"](z_jAgda_PW["constant"](a))
  ) );
exports["quantifier-bound"] = a => b => c => d => e => f => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["bound-range"](
        exports[
        "_NameId 430 (ModuleNameHash 8430097084832064715)"
        ]["m"](a)(null)(null)(c)(null)(null)
      )(0n)(null)(null)(
        exports[
        "_NameId 430 (ModuleNameHash 8430097084832064715)"
        ]["cost"](a)(b)(d)(null)(null)(null)
      )(
        exports[
        "_NameId 430 (ModuleNameHash 8430097084832064715)"
        ]["m≤cap"](a)(null)(d)(c)(e)(null)
      )(
          g => h => f(g)(
          exports["bound-extended"](null)(null)(d)(
            exports[
            "_NameId 430 (ModuleNameHash 8430097084832064715)"
            ]["cap"](a)(null)(d)(null)(null)(null)
          )(h)(e)
    ) ) )(
      exports["prod-mono"](null)(
        exports["value"](exports["term-majorant"](a))(d)
      )(null)(
        exports["value"](exports["majorant"](b))( (
            g => h => agdaRTS.uprimIntegerPlus(g,h)
          )(
            exports["value"](exports["term-majorant"](a))(d)
          )(d)
      ) )(
        exports[
        "_NameId 430 (ModuleNameHash 8430097084832064715)"
        ]["m≤cap"](a)(null)(d)(c)(e)(null)
      )(
        z_jAgda_PW["≤refl"](
          exports[
          "_NameId 430 (ModuleNameHash 8430097084832064715)"
          ]["cost"](a)(b)(d)(null)(null)(null)
  ) ) ) );
exports[
"_NameId 430 (ModuleNameHash 8430097084832064715)"
] = {};
exports[
"_NameId 430 (ModuleNameHash 8430097084832064715)"
]["m"] = a => b => c => d => e => f => z_jAgda_PW["evalT"](a)(d);
exports[
"_NameId 430 (ModuleNameHash 8430097084832064715)"
]["cap"] = a => b => c => d => e => f => exports["value"](exports["term-majorant"](a))(c);
exports[
"_NameId 430 (ModuleNameHash 8430097084832064715)"
]["cost"] = a => b => c => d => e => f => exports["value"](exports["majorant"](b))( (
      g => h => agdaRTS.uprimIntegerPlus(g,h)
    )(
      exports[
      "_NameId 430 (ModuleNameHash 8430097084832064715)"
      ]["cap"](a)(null)(c)(null)(null)(null)
    )(c)
  );
exports[
"_NameId 430 (ModuleNameHash 8430097084832064715)"
]["f"] = a => b => c => d => e => f => g => z_jAgda_PW["translate"](b)(z_jAgda_PW["extend"](g)(d));
exports[
"_NameId 430 (ModuleNameHash 8430097084832064715)"
]["m≤cap"] = a => b => c => d => e => f => exports["bound-term"](a)(d)(c)(e);
exports["size-bound"] = a => b => c => d => (a[0] == "top") ? z_jAgda_PW["≤refl"](
    exports["mass"](z_jAgda_PW["translate"](a)(b))
  )
  : (a[0] == "bot") ? z_jAgda_PW["≤refl"](
    exports["mass"](z_jAgda_PW["translate"](a)(b))
  )
  : (a[0] == "eq") ? exports["mass-constant"]( (
      e => f => agdaRTS.uprimIntegerEqual(e,f)
    )(z_jAgda_PW["evalT"](a[1])(b))(z_jAgda_PW["evalT"](a[2])(b))
  )
  : (a[0] == "lt") ? exports["mass-constant"]( (
      e => f => agdaRTS.uprimIntegerLessThan(e,f)
    )(z_jAgda_PW["evalT"](a[1])(b))(z_jAgda_PW["evalT"](a[2])(b))
  )
  : (a[0] == "rel") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(exports["bound-term"](a[1])(b)(c)(d))
  : (a[0] == "neg") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(exports["size-bound"](a[1])(b)(c)(d))
  : (a[0] == "conj") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    exports["sum-mono"](null)(
      exports["value"](exports["majorant"](a[1]))(c)
    )(null)(
      exports["value"](exports["majorant"](a[2]))(c)
    )(exports["size-bound"](a[1])(b)(c)(d))(exports["size-bound"](a[2])(b)(c)(d))
  )
  : (a[0] == "disj") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    exports["sum-mono"](null)(
      exports["value"](exports["majorant"](a[1]))(c)
    )(null)(
      exports["value"](exports["majorant"](a[2]))(c)
    )(exports["size-bound"](a[1])(b)(c)(d))(exports["size-bound"](a[2])(b)(c)(d))
  )
  : (a[0] == "imp") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    exports["sum-mono"](null)(
      exports["value"](exports["majorant"](a[1]))(c)
    )(null)(
      exports["value"](exports["majorant"](a[2]))(c)
    )(exports["size-bound"](a[1])(b)(c)(d))(exports["size-bound"](a[2])(b)(c)(d))
  )
  : (a[0] == "allB") ? exports["quantifier-bound"](a[1])(a[2])(b)(c)(d)(
      e => exports["size-bound"](a[2])(z_jAgda_PW["extend"](e)(b))( (
        f => g => agdaRTS.uprimIntegerPlus(f,g)
      )(
        exports["value"](exports["term-majorant"](a[1]))(c)
      )(c)
  ) )
  : (a[0] == "exB") ? exports["quantifier-bound"](a[1])(a[2])(b)(c)(d)(
      e => exports["size-bound"](a[2])(z_jAgda_PW["extend"](e)(b))( (
        f => g => agdaRTS.uprimIntegerPlus(f,g)
      )(
        exports["value"](exports["term-majorant"](a[1]))(c)
      )(c)
  ) )
  : undefined;
exports["input-bound"] = a => b => (b == 0n) ? z_jAgda_PW["≤refl"](z_jAgda_PW["input"](a)(0n))
  : z_jAgda_PW["_≤_"]["z≤"](null);
exports["run-size"] = a => b => exports["size-bound"](a)(z_jAgda_PW["input"](b))(b)(exports["input-bound"](b));
exports["Poly"]["X"] = ["X"];

;export default exports;

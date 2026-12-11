import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertBounds  from "./jAgda.HilbertBounds.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWBridge  from "./jAgda.PWBridge.mjs";
import z_jAgda_PWEncoding  from "./jAgda.PWEncoding.mjs";
import z_jAgda_PWSize  from "./jAgda.PWSize.mjs";
import z_jAgda_PWTheory  from "./jAgda.PWTheory.mjs";
import z_jAgda_PWUniform  from "./jAgda.PWUniform.mjs";
import z_jAgda_PWUniformBounded  from "./jAgda.PWUniformBounded.mjs";
import z_jAgda_PWUniformNumeric  from "./jAgda.PWUniformNumeric.mjs";

const exports = {};

exports["fundamental"] = a => b => c => d => e => f => g => (d[0] == "kS") ? (b[0] == "arr") ? (h => i => agdaRTS.primSeq(h,i))(b[2])(
    z_jAgda_PWUniform["K-preserves"](b[1])(null)(e)(null)
  )
  : undefined
  : (d[0] == "sS") ? (b[0] == "arr") ? (b[1][0] == "arr") ? (h => i => agdaRTS.primSeq(h,i))(b[1][2])(
    z_jAgda_PWUniform["S-preserves"](null)(null)(null)(null)(null)
  )
  : undefined
  : undefined
  : (d[0] == "dneS") ? (b[0] == "arr") ? (b[1][0] == "arr") ? (b[1][1][0] == "arr") ? z_jAgda_PWUniform["DNE-preserves"](b[1][1][1])(e)(null)(g)
  : undefined
  : undefined
  : undefined
  : (d[0] == "instS") ? (b[0] == "arr") ? (b[1][0] == "all") ? (
    h => i => j => k => z_jAgda_PWBridge["Both"]["backward"](
    z_jAgda_PWUniform["uniform-subst"](b[1][1])(null)(null)(null)(null)(null)
  )(
    k(z_jAgda_PWUniform["id"])(
        l => i(
        z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(l)
    ) )(l => m => n => n)(
      exports[
      "_NameId 80 (ModuleNameHash 2382406065287166314)"
      ]["v"](null)(null)(null)(d[2])(e)(null)(null)(h)(null)(null)(null)
    )(
      z_jAgda_PWUniform["term-feasible"](d[2])(
        exports[
        "_NameId 80 (ModuleNameHash 2382406065287166314)"
        ]["e"](null)(null)(null)(null)(e)(null)(null)(h)(null)(null)(null)
      )(
        z_jAgda_PWUniform["env-pull"](null)(g)(h)
  ) ) )
  )
  : undefined
  : undefined
  : (d[0] == "distS") ? (b[0] == "arr") ? (b[1][0] == "all") ? (h => i => agdaRTS.primSeq(h,i))(b[1][1])(
    (b[2][0] == "arr") ? (
      h => i => j => k => l => m => n => o => p => q => r => s => t => k(z_jAgda_PWUniform["_∘_"](l)(p))(q)(
        u => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(
        n(z_jAgda_PWUniform["Map"]["act"](p)(u))
      )(r(u))
    )(s)(t)(z_jAgda_PWUniform["id"])(
        u => q(
        z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(u)
    ) )(u => v => w => w)(
      z_jAgda_PWBridge["Both"]["backward"](
        z_jAgda_PWUniform["uniform-subst"](b[2][1])(null)(null)(null)(null)(null)
      )(
        z_jAgda_PWUniform["future"](b[2][1])(
          z_jAgda_PWUniform["atIndex"](z_jAgda_PWUniform["atIndex"](e)(h))(l)
        )(null)(null)(p)(r)(o)
    ) )
    )
    : undefined
  )
  : undefined
  : undefined
  : (d[0] == "mpS") ? exports["fundamental"](null)(
    z_jAgda_PWBridge["First"]["arr"](d[1])(b)
  )(c)(d[3])(e)(f)(g)(z_jAgda_PWUniform["id"])(
      h => f(
      z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(h)
  ) )(h => i => j => j)(
    exports["fundamental"](null)(d[1])(c)(d[4])(e)(f)(g)
  )
  : (d[0] == "genS") ? (b[0] == "all") ? (
    h => i => j => k => l => exports["fundamental"](null)(b[1])(c)(d[2])(
    z_jAgda_PWUniform["bind"](k)(z_jAgda_PWUniform["atIndex"](e)(h))
  )(i)(
    z_jAgda_PWUniform["env-bind"](null)(null)(l)(
      z_jAgda_PWUniform["env-pull"](null)(g)(h)
  ) )
  )
  : undefined
  : (d[0] == "indS") ? (b[0] == "arr") ? (b[2][0] == "arr") ? (b[2][1][0] == "all") ? (b[2][1][1][0] == "arr") ? (b[2][1][1][1][0] == "bounded") ? z_jAgda_PWUniform["U-induction"](b[2][1][1][1][1])(e)(null)(g)
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : (d[0] == "reflS") ? (b[0] == "bounded") ? (h => i => agdaRTS.primSeq(h,i))(b[1])(
    z_jAgda_PWUniform["retag"](null)(null)(null)(null)(
      z_jAgda_PWUniform["axiom"](null)(null)(0n)(h => z_jAgda_Hilbert["Ax"]["truth"])(h => z_jAgda_PW["_≤_"]["z≤"](null))(z_jAgda_PWUniform["small-true"])
  ) )
  : undefined
  : (d[0] == "numeralS") ? (b[0] == "bounded") ? (b[1][0] == "eq") ? (h => i => agdaRTS.primSeq(h,i))(b[1][1])(
    z_jAgda_PWUniform["retag"](null)(null)(null)(null)(
      z_jAgda_PWUniform["axiom"](null)(null)(0n)(h => z_jAgda_Hilbert["Ax"]["truth"])(h => z_jAgda_PW["_≤_"]["z≤"](null))(z_jAgda_PWUniform["small-true"])
  ) )
  : undefined
  : undefined
  : (d[0] == "equalityS") ? (b[0] == "arr") ? (b[1][0] == "bounded") ? (b[1][1][0] == "eq") ? z_jAgda_PWUniform["U-Leibniz"](d[1])(b[1][1][1])(b[1][1][2])(e)(null)(g)
  : undefined
  : undefined
  : undefined
  : (d[0] == "numericalS") ? c(b)(d[2])(e)(f)(g)
  : (d[0] == "unfoldS") ? z_jAgda_PWBridge["Both"]["forward"](
    z_jAgda_PWUniformBounded["spellingU"](d[1])(b)(d[3])(e)(f)(g)
  )(
    exports["fundamental"](null)(d[1])(c)(d[4])(e)(f)(g)
  )
  : (d[0] == "foldS") ? z_jAgda_PWBridge["Both"]["backward"](
    z_jAgda_PWUniformBounded["spellingU"](b)(d[2])(d[3])(e)(f)(g)
  )(
    exports["fundamental"](null)(d[2])(c)(d[4])(e)(f)(g)
  )
  : undefined;
exports[
"_NameId 80 (ModuleNameHash 2382406065287166314)"
] = {};
exports[
"_NameId 80 (ModuleNameHash 2382406065287166314)"
]["e"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_PWUniform["atIndex"](e)(h);
exports[
"_NameId 80 (ModuleNameHash 2382406065287166314)"
]["v"] = a => b => c => d => e => f => g => h => i => j => k => l => z_jAgda_PW["evalT"](d)(
    exports[
    "_NameId 80 (ModuleNameHash 2382406065287166314)"
    ]["e"](null)(null)(null)(null)(e)(null)(null)(h)(null)(null)(null)(l)
  );
exports[
"_NameId 130 (ModuleNameHash 2382406065287166314)"
] = {};
exports[
"_NameId 130 (ModuleNameHash 2382406065287166314)"
]["e"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => s => t => z_jAgda_PWUniform["atIndex"](
    z_jAgda_PWUniform["atIndex"](z_jAgda_PWUniform["atIndex"](e)(h))(l)
  )(p);
exports["Translation"] = {};
exports["Translation"]["proof"] = a => (a[0] == "record") ? a[1]
  : undefined;
exports["Translation"]["polynomial"] = a => (a[0] == "record") ? a[2]
  : undefined;
exports["Translation"]["line-count"] = a => (a[0] == "record") ? a[3]
  : undefined;
exports["Translation"]["depth"] = a => (a[0] == "record") ? a[4]
  : undefined;
exports["Translation"]["line-depth"] = a => (a[0] == "record") ? a[5]
  : undefined;
exports["Translation"]["symbolPolynomial"] = a => (a[0] == "record") ? a[6]
  : undefined;
exports["Translation"]["symbol-count"] = a => (a[0] == "record") ? a[7]
  : undefined;
exports["Translation"]["record"] = a => b => c => d => e => f => g => ["record",a,b,c,d,e,f,g];
exports["mass-bound"] = a => b => c => z_jAgda_PWUniform["by"](
    z_jAgda_PWSize["Poly"]["times"](
      exports[
      "_NameId 332 (ModuleNameHash 2382406065287166314)"
      ]["lines"](null)(null)(c)
    )(
      z_jAgda_PWSize["compose"](
        exports[
        "_NameId 332 (ModuleNameHash 2382406065287166314)"
        ]["tree"](null)(null)(c)
      )(
        exports[
        "_NameId 332 (ModuleNameHash 2382406065287166314)"
        ]["width"](null)(null)(c)
  ) ) )(
    exports[
    "_NameId 332 (ModuleNameHash 2382406065287166314)"
    ]["cost"](null)(b)(c)
  );
exports[
"_NameId 332 (ModuleNameHash 2382406065287166314)"
] = {};
exports[
"_NameId 332 (ModuleNameHash 2382406065287166314)"
]["depth"] = a => b => c => z_jAgda_PWUniform["Family"]["ceiling"](c);
exports[
"_NameId 332 (ModuleNameHash 2382406065287166314)"
]["tree"] = a => b => c => z_jAgda_PWEncoding["poly"](
    exports[
    "_NameId 332 (ModuleNameHash 2382406065287166314)"
    ]["depth"](null)(null)(c)
  );
exports[
"_NameId 332 (ModuleNameHash 2382406065287166314)"
]["width"] = a => b => c => z_jAgda_PWUniform["Family"]["width"](c);
exports[
"_NameId 332 (ModuleNameHash 2382406065287166314)"
]["lines"] = a => b => c => z_jAgda_PWUniform["Polynomial"]["expression"](
    z_jAgda_PWUniform["Family"]["lines"](c)
  );
exports[
"_NameId 332 (ModuleNameHash 2382406065287166314)"
]["cost"] = a => b => c => d => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_PWEncoding["proof-bound"](null)(b(d))(
      z_jAgda_PWSize["value"](
        z_jAgda_PWUniform["Family"]["width"](c)
      )(z_jAgda_PWUniform["norm"](d))
    )(
      z_jAgda_PWUniform["Family"]["ceiling"](c)
    )(
      z_jAgda_PWUniform["Family"]["proof"](c)(d)
    )(
      z_jAgda_PWUniform["Family"]["fits"](c)(d)
    )(
      z_jAgda_PWUniform["Family"]["labels"](c)(d)
  ) )(
    z_jAgda_PWSize["prod-mono"](null)(
      z_jAgda_PWSize["value"](
        z_jAgda_PWUniform["Polynomial"]["expression"](
          z_jAgda_PWUniform["Family"]["lines"](c)
      ) )(z_jAgda_PWUniform["norm"](d))
    )(null)(
      z_jAgda_PWSize["value"](
        z_jAgda_PWEncoding["poly"](
          z_jAgda_PWUniform["Family"]["ceiling"](c)
      ) )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Family"]["width"](c)
        )(z_jAgda_PWUniform["norm"](d))
    ) )(
      z_jAgda_PWUniform["Polynomial"]["bounds"](
        z_jAgda_PWUniform["Family"]["lines"](c)
      )(d)
    )(
      z_jAgda_PW["≤refl"](
        z_jAgda_PWEncoding["Budget"](
          z_jAgda_PWUniform["Family"]["ceiling"](c)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](c)
          )(z_jAgda_PWUniform["norm"](d))
  ) ) ) );
exports["instantiate"] = a => b => c => d => exports["Translation"]["record"](
    exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["emit"](null)(b)(c)(d)
  )(
    z_jAgda_PWSize["compose"](
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["poly"](null)(b)(c)(d)
    )(
      z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(z_jAgda_PWSize["Poly"]["X"])
  ) )(
    exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["bound"](null)(b)(c)(d)
  )(
    z_jAgda_PWUniform["Family"]["ceiling"](
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["result"](null)(b)(c)(d)
  ) )(
      e => z_jAgda_PWUniform["Family"]["fits"](
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["result"](null)(b)(c)(d)
    )(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](e)(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )(
    z_jAgda_PWSize["compose"](
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["massPoly"](null)(b)(c)(d)
    )(
      z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(z_jAgda_PWSize["Poly"]["X"])
  ) )(
    exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["massAt"](null)(b)(c)(d)
  );
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
] = {};
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["e"] = a => b => c => d => e => f => 0n;
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["Γ"] = a => b => c => d => e => z_jAgda_Agda_Builtin_List["List"]["[]"];
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["result"] = a => b => c => d => exports["fundamental"](null)(
    z_jAgda_PWBridge["First"]["all"](
      z_jAgda_PWBridge["First"]["bounded"](b)
  ) )(c)(d)(
    exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["e"](null)(null)(null)(null)
  )(
    exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["Γ"](null)(null)(null)(null)
  )(
    z_jAgda_PWUniform["bounded-by"](z_jAgda_PWSize["Poly"]["K"](0n))(
        e => f => z_jAgda_PW["_≤_"]["z≤"](null)
  ) )(z_jAgda_PWUniform["id"])(
      e => exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["Γ"](null)(null)(null)(null)(null)
  )(e => f => g => g)(z_jAgda_PWUniform["head"])(z_jAgda_PWUniform["head-bound"]);
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["emit"] = a => b => c => d => e => z_jAgda_PWUniform["Family"]["proof"](
    exports[
    "_NameId 366 (ModuleNameHash 2382406065287166314)"
    ]["result"](null)(b)(c)(d)
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](e)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) );
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["poly"] = a => b => c => d => z_jAgda_PWUniform["Polynomial"]["expression"](
    z_jAgda_PWUniform["Family"]["lines"](
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["result"](null)(b)(c)(d)
  ) );
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["massPoly"] = a => b => c => d => z_jAgda_PWUniform["Polynomial"]["expression"](
    exports["mass-bound"](null)(
        e => z_jAgda_PW["run"](b)(z_jAgda_PWUniform["head"](e))
    )(
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["result"](null)(b)(c)(d)
  ) );
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["massAt"] = a => b => c => d => e => (
    f => (
    g => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_PWEncoding["proof-bound"](null)(
      z_jAgda_PW["run"](b)(z_jAgda_PWUniform["head"](g))
    )(
      z_jAgda_PWSize["value"](
        z_jAgda_PWUniform["Family"]["width"](f)
      )(z_jAgda_PWUniform["norm"](g))
    )(
      z_jAgda_PWUniform["Family"]["ceiling"](f)
    )(
      z_jAgda_PWUniform["Family"]["proof"](f)(g)
    )(
      z_jAgda_PWUniform["Family"]["fits"](f)(g)
    )(
      z_jAgda_PWUniform["Family"]["labels"](f)(g)
  ) )(
    z_jAgda_PWSize["prod-mono"](null)(
      z_jAgda_PWSize["value"](
        z_jAgda_PWUniform["Polynomial"]["expression"](
          z_jAgda_PWUniform["Family"]["lines"](f)
      ) )(z_jAgda_PWUniform["norm"](g))
    )(null)(
      z_jAgda_PWSize["value"](
        z_jAgda_PWEncoding["poly"](
          z_jAgda_PWUniform["Family"]["ceiling"](f)
      ) )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Family"]["width"](f)
        )(z_jAgda_PWUniform["norm"](g))
    ) )(
      z_jAgda_PWUniform["Polynomial"]["bounds"](
        z_jAgda_PWUniform["Family"]["lines"](f)
      )(g)
    )(
      z_jAgda_PW["≤refl"](
        z_jAgda_PWEncoding["Budget"](
          z_jAgda_PWUniform["Family"]["ceiling"](f)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](f)
          )(z_jAgda_PWUniform["norm"](g))
  ) ) ) )
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](e)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )
  )(
    exports["fundamental"](null)(
      z_jAgda_PWBridge["First"]["all"](
        z_jAgda_PWBridge["First"]["bounded"](b)
    ) )(c)(d)(
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["e"](null)(null)(null)(null)
    )(
      exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["Γ"](null)(null)(null)(null)
    )(
      z_jAgda_PWUniform["bounded-by"](z_jAgda_PWSize["Poly"]["K"](0n))(
          f => g => z_jAgda_PW["_≤_"]["z≤"](null)
    ) )(z_jAgda_PWUniform["id"])(
        f => exports[
      "_NameId 366 (ModuleNameHash 2382406065287166314)"
      ]["Γ"](null)(null)(null)(null)(null)
    )(f => g => h => h)(z_jAgda_PWUniform["head"])(z_jAgda_PWUniform["head-bound"])
  );
exports[
"_NameId 366 (ModuleNameHash 2382406065287166314)"
]["bound"] = a => b => c => d => e => z_jAgda_PWUniform["Polynomial"]["bounds"](
    z_jAgda_PWUniform["Family"]["lines"](
      exports["fundamental"](null)(
        z_jAgda_PWBridge["First"]["all"](
          z_jAgda_PWBridge["First"]["bounded"](b)
      ) )(c)(d)(
        exports[
        "_NameId 366 (ModuleNameHash 2382406065287166314)"
        ]["e"](null)(null)(null)(null)
      )(
        exports[
        "_NameId 366 (ModuleNameHash 2382406065287166314)"
        ]["Γ"](null)(null)(null)(null)
      )(
        z_jAgda_PWUniform["bounded-by"](z_jAgda_PWSize["Poly"]["K"](0n))(
            f => g => z_jAgda_PW["_≤_"]["z≤"](null)
      ) )(z_jAgda_PWUniform["id"])(
          f => exports[
        "_NameId 366 (ModuleNameHash 2382406065287166314)"
        ]["Γ"](null)(null)(null)(null)(null)
      )(f => g => h => h)(z_jAgda_PWUniform["head"])(z_jAgda_PWUniform["head-bound"])
  ) )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](e)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) );
exports["paris-wilkie"] = a => b => exports["instantiate"](null)(a)(z_jAgda_PWUniformNumeric["numeric"])(b);

;export default exports;

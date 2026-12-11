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

const exports = {};

exports["norm"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => 0n,
      "_∷_": (b,c) => (
        d => e => agdaRTS.uprimIntegerPlus(d,e)
      )( (
          d => e => agdaRTS.uprimIntegerPlus(d,e)
        )(1n)(exports["norm"](c))
      )(b)
  } );
exports["Polynomial"] = {};
exports["Polynomial"]["expression"] = a => (a[0] == "by") ? a[1]
  : undefined;
exports["Polynomial"]["bounds"] = a => (a[0] == "by") ? a[2]
  : undefined;
exports["by"] = a => b => ["by",a,b];
exports["poly-mono"] = a => b => c => d => (a[0] == "K") ? z_jAgda_PW["≤refl"](z_jAgda_PWSize["value"](a)(b))
  : (a[0] == "X") ? d
  : (a[0] == "plus") ? z_jAgda_PWSize["sum-mono"](null)(z_jAgda_PWSize["value"](a[1])(c))(null)(z_jAgda_PWSize["value"](a[2])(c))(exports["poly-mono"](a[1])(b)(c)(d))(exports["poly-mono"](a[2])(b)(c)(d))
  : (a[0] == "times") ? z_jAgda_PWSize["prod-mono"](null)(z_jAgda_PWSize["value"](a[1])(c))(null)(z_jAgda_PWSize["value"](a[2])(c))(exports["poly-mono"](a[1])(b)(c)(d))(exports["poly-mono"](a[2])(b)(c)(d))
  : undefined;
exports["Map"] = {};
exports["Map"]["act"] = a => (a[0] == "map") ? a[1]
  : undefined;
exports["Map"]["feasible"] = a => (a[0] == "map") ? a[2]
  : undefined;
exports["map"] = a => b => ["map",a,b];
exports["pull"] = a => b => c => (b[0] == "by") ? (c[0] == "map") ? (c[2][0] == "by") ? exports["by"](
    z_jAgda_PWSize["compose"](b[1])(c[2][1])
  )(
    exports[
    "_NameId 94 (ModuleNameHash 13326278105084347014)"
    ]["cast"](null)(b[1])(b[2])(c[1])(c[2][1])(c[2][2])
  )
  : undefined
  : undefined
  : undefined;
exports[
"_NameId 94 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 94 (ModuleNameHash 13326278105084347014)"
]["cast"] = a => b => c => d => e => f => g => z_jAgda_PW["≤trans"](null)(null)(null)(c(d(g)))(
    exports["poly-mono"](b)(exports["norm"](d(g)))(
      z_jAgda_PWSize["value"](e)(exports["norm"](g))
    )(f(g))
  );
exports["_∘_"] = a => b => exports["map"](
      c => exports["Map"]["act"](a)(exports["Map"]["act"](b)(c))
  )(
    exports["pull"](null)(exports["Map"]["feasible"](a))(b)
  );
exports["atIndex"] = a => b => c => a(exports["Map"]["act"](b)(c));
exports["bind"] = a => b => c => z_jAgda_PW["extend"](a(c))(b(c));
exports["NumericEnv"] = {};
exports["NumericEnv"]["poly"] = a => (a[0] == "bounded-by") ? a[1]
  : undefined;
exports["NumericEnv"]["bounded"] = a => (a[0] == "bounded-by") ? a[2]
  : undefined;
exports["bounded-by"] = a => b => ["bounded-by",a,b];
exports["env-pull"] = a => b => c => (b[0] == "bounded-by") ? (c[0] == "map") ? (c[2][0] == "by") ? exports["bounded-by"](
    z_jAgda_PWSize["compose"](b[1])(c[2][1])
  )(
    exports[
    "_NameId 180 (ModuleNameHash 13326278105084347014)"
    ]["result"](null)(b[1])(b[2])(c[1])(c[2][1])(c[2][2])
  )
  : undefined
  : undefined
  : undefined;
exports[
"_NameId 180 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 180 (ModuleNameHash 13326278105084347014)"
]["result"] = a => b => c => d => e => f => g => h => z_jAgda_PW["≤trans"](null)(null)(null)(c(d(g))(h))(
    exports["poly-mono"](b)(exports["norm"](d(g)))(
      z_jAgda_PWSize["value"](e)(exports["norm"](g))
    )(f(g))
  );
exports[
"_NameId 180 (ModuleNameHash 13326278105084347014)"
][
"_NameId 194 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 180 (ModuleNameHash 13326278105084347014)"
][
"_NameId 194 (ModuleNameHash 13326278105084347014)"
]["coerce"] = a => b => c => d => e => f => g => h => i => j => k => l => m => m;
exports["env-bind"] = a => b => c => d => (c[0] == "by") ? (d[0] == "bounded-by") ? exports["bounded-by"](
    z_jAgda_PWSize["Poly"]["plus"](d[1])(c[1])
  )(
      e => z_jAgda_PWSize["bound-extended"](null)(null)(
      z_jAgda_PWSize["value"](d[1])(exports["norm"](e))
    )(
      z_jAgda_PWSize["value"](c[1])(exports["norm"](e))
    )(c[2](e))(d[2](e))
  )
  : undefined
  : undefined;
exports["term-feasible"] = a => b => c => (c[0] == "bounded-by") ? exports["by"](
    z_jAgda_PWSize["compose"](z_jAgda_PWSize["term-majorant"](a))(c[1])
  )(
    exports[
    "_NameId 244 (ModuleNameHash 13326278105084347014)"
    ]["result"](a)(b)(c[1])(c[2])
  )
  : undefined;
exports[
"_NameId 244 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 244 (ModuleNameHash 13326278105084347014)"
]["result"] = a => b => c => d => e => z_jAgda_PWSize["bound-term"](a)(b(e))(
    z_jAgda_PWSize["value"](c)(exports["norm"](e))
  )(d(e));
exports["mass-feasible"] = a => b => c => (c[0] == "bounded-by") ? exports["by"](
    z_jAgda_PWSize["compose"](z_jAgda_PWSize["majorant"](a))(c[1])
  )(
    exports[
    "_NameId 274 (ModuleNameHash 13326278105084347014)"
    ]["result"](a)(b)(c[1])(c[2])
  )
  : undefined;
exports[
"_NameId 274 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 274 (ModuleNameHash 13326278105084347014)"
]["result"] = a => b => c => d => e => z_jAgda_PWSize["size-bound"](a)(b(e))(
    z_jAgda_PWSize["value"](c)(exports["norm"](e))
  )(d(e));
exports["Small"] = {};
exports["Small"]["cap"] = a => (a[0] == "small") ? a[1]
  : undefined;
exports["Small"]["narrow"] = a => (a[0] == "small") ? a[2]
  : undefined;
exports["small"] = a => b => ["small",a,b];
exports["small-formula"] = a => b => c => (
    d => (
    e => exports["small"](d)(
      f => z_jAgda_PWEncoding["narrow-from-mass"](
      z_jAgda_PWSize["value"](d)(exports["norm"](f))
    )(z_jAgda_PW["translate"](a)(b(f)))(e(f))
  )
  )(
    exports[
    "_NameId 274 (ModuleNameHash 13326278105084347014)"
    ]["result"](a)(b)(exports["NumericEnv"]["poly"](c))(exports["NumericEnv"]["bounded"](c))
  )
  )(
    z_jAgda_PWSize["compose"](z_jAgda_PWSize["majorant"](a))(exports["NumericEnv"]["poly"](c))
  );
exports["small-imp"] = a => b => c => d => (c[0] == "small") ? (d[0] == "small") ? exports["small"](
    z_jAgda_PWSize["Poly"]["plus"](c[1])(d[1])
  )(
      e => z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(
      z_jAgda_PWEncoding["narrow-mono"](
        z_jAgda_PWSize["value"](c[1])(exports["norm"](e))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](c[1])(d[1])
        )(exports["norm"](e))
      )(a(e))(
        z_jAgda_PWSize["≤sum-left"](
          z_jAgda_PWSize["value"](c[1])(exports["norm"](e))
        )(null)
      )(c[2](e))
    )(
      z_jAgda_PWEncoding["narrow-mono"](
        z_jAgda_PWSize["value"](d[1])(exports["norm"](e))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](c[1])(d[1])
        )(exports["norm"](e))
      )(b(e))(
        z_jAgda_PWSize["≤sum-right"](
          z_jAgda_PWSize["value"](c[1])(exports["norm"](e))
        )(
          z_jAgda_PWSize["value"](d[1])(exports["norm"](e))
      ) )(d[2](e))
  ) )
  : undefined
  : undefined;
exports["small-neg"] = a => b => exports["small-imp"](a)(c => z_jAgda_PW["Prop"]["noP"])(b)(exports["small-false"]);
exports["Family"] = {};
exports["Family"]["proof"] = a => (a[0] == "family") ? a[1]
  : undefined;
exports["Family"]["lines"] = a => (a[0] == "family") ? a[2]
  : undefined;
exports["Family"]["ceiling"] = a => (a[0] == "family") ? a[3]
  : undefined;
exports["Family"]["fits"] = a => (a[0] == "family") ? a[4]
  : undefined;
exports["Family"]["width"] = a => (a[0] == "family") ? a[5]
  : undefined;
exports["Family"]["labels"] = a => (a[0] == "family") ? a[6]
  : undefined;
exports["family"] = a => b => c => d => e => f => ["family",a,b,c,d,e,f];
exports["identityExtension"] = a => b => c => d => d;
exports["join"] = a => b => c => d => e => f => g => h => i => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(f(exports["Map"]["act"](e)(h)))(g(h))(i);
exports["weakenFamily"] = a => b => c => d => e => f => (f[0] == "family") ? exports["family"](
      g => z_jAgda_Hilbert["weaken"](null)(null)(a(exports["Map"]["act"](d)(g)))(e(g))(f[1](exports["Map"]["act"](d)(g)))
  )(
    exports["by"](
      exports["Polynomial"]["expression"](
        exports[
        "_NameId 494 (ModuleNameHash 13326278105084347014)"
        ]["bound"](null)(null)(null)(d)(null)(null)(f[2])(null)(null)(null)(null)
    ) )(
      exports[
      "_NameId 494 (ModuleNameHash 13326278105084347014)"
      ]["count"](null)(null)(null)(d)(null)(null)(f[2])(null)(null)(null)(null)
  ) )(f[3])(
      g => z_jAgda_HilbertBounds["weaken-depth"](null)(null)(null)(null)(null)(f[1](exports["Map"]["act"](d)(g)))(f[4](exports["Map"]["act"](d)(g)))
  )(
    z_jAgda_PWSize["compose"](f[5])(
      exports["Polynomial"]["expression"](exports["Map"]["feasible"](d))
  ) )(
    exports[
    "_NameId 494 (ModuleNameHash 13326278105084347014)"
    ]["wide"](a)(null)(null)(d)(null)(f[1])(null)(null)(null)(f[5])(f[6])
  )
  : undefined;
exports[
"_NameId 494 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 494 (ModuleNameHash 13326278105084347014)"
]["wide"] = a => b => c => d => e => f => g => h => i => j => k => l => z_jAgda_PWEncoding["weaken-labels"](null)(null)(null)(null)(null)(f(exports["Map"]["act"](d)(l)))(
    z_jAgda_PWEncoding["labels-mono"](
      z_jAgda_PWSize["value"](j)(
        exports["norm"](exports["Map"]["act"](d)(l))
    ) )(
      z_jAgda_PWSize["value"](j)(
        z_jAgda_PWSize["value"](
          exports["Polynomial"]["expression"](exports["Map"]["feasible"](d))
        )(exports["norm"](l))
    ) )(null)(a(exports["Map"]["act"](d)(l)))(f(exports["Map"]["act"](d)(l)))(
      exports["poly-mono"](j)(
        exports["norm"](exports["Map"]["act"](d)(l))
      )(
        z_jAgda_PWSize["value"](
          exports["Polynomial"]["expression"](exports["Map"]["feasible"](d))
        )(exports["norm"](l))
      )(
        exports["Polynomial"]["bounds"](exports["Map"]["feasible"](d))(l)
    ) )(k(exports["Map"]["act"](d)(l)))
  );
exports[
"_NameId 494 (ModuleNameHash 13326278105084347014)"
]["bound"] = a => b => c => d => e => f => g => h => i => j => k => exports["pull"](null)(g)(d);
exports[
"_NameId 494 (ModuleNameHash 13326278105084347014)"
]["count"] = a => b => c => d => e => f => g => h => i => j => k => l => exports["Polynomial"]["bounds"](
    exports[
    "_NameId 494 (ModuleNameHash 13326278105084347014)"
    ]["bound"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(null)
  )(l);
exports["cut"] = a => b => c => d => e => (d[0] == "family") ? (d[2][0] == "by") ? (e[0] == "family") ? (e[2][0] == "by") ? exports["family"](
      f => z_jAgda_Hilbert["_⊢_"]["mp"](a(f))(null)(d[1](f))(e[1](f))
  )(
    exports["by"](
      z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
        z_jAgda_PWSize["Poly"]["plus"](d[2][1])(e[2][1])
    ) )(
        f => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWSize["sum-mono"](null)(
          z_jAgda_PWSize["value"](d[2][1])(exports["norm"](f))
        )(null)(
          z_jAgda_PWSize["value"](e[2][1])(exports["norm"](f))
        )(d[2][2](f))(e[2][2](f))
  ) ) )(z_jAgda_PW["max"](d[3])(e[3]))(
      f => z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(d[1](f))(z_jAgda_PW["max-left"](d[3])(e[3]))(d[4](f))
    )(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(e[1](f))(z_jAgda_PW["max-right"](d[3])(e[3]))(e[4](f))
  ) )(
    z_jAgda_PWSize["Poly"]["plus"](d[5])(e[5])
  )(
      f => z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
      z_jAgda_PWEncoding["labels-mono"](
        z_jAgda_PWSize["value"](d[5])(exports["norm"](f))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](d[5])(e[5])
        )(exports["norm"](f))
      )(null)(z_jAgda_Hilbert["_⇒_"](a(f))(b(f)))(d[1](f))(
        z_jAgda_PWSize["≤sum-left"](
          z_jAgda_PWSize["value"](d[5])(exports["norm"](f))
        )(null)
      )(d[6](f))
    )(
      z_jAgda_PWEncoding["labels-mono"](
        z_jAgda_PWSize["value"](e[5])(exports["norm"](f))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](d[5])(e[5])
        )(exports["norm"](f))
      )(null)(a(f))(e[1](f))(
        z_jAgda_PWSize["≤sum-right"](
          z_jAgda_PWSize["value"](d[5])(exports["norm"](f))
        )(
          z_jAgda_PWSize["value"](e[5])(exports["norm"](f))
      ) )(e[6](f))
  ) )
  : undefined
  : undefined
  : undefined
  : undefined;
exports["assumption"] = a => b => c => d => e => (e[0] == "small") ? exports["family"](
      f => z_jAgda_Hilbert["_⊢_"]["hyp"](null)(z_jAgda_Hilbert["_∈_"]["here"](null))
  )(
    exports["by"](z_jAgda_PWSize["Poly"]["K"](1n))(
        f => z_jAgda_PW["≤refl"](
        z_jAgda_HilbertBounds["lines"](null)(null)(
          z_jAgda_Hilbert["_⊢_"]["hyp"](null)(z_jAgda_Hilbert["_∈_"]["here"](null))
  ) ) ) )(c)(
      f => z_jAgda_HilbertBounds["Fits"]["H"](null)(null)(d(f))
  )(e[1])(
      f => z_jAgda_PWEncoding["Labels"]["hypL"](null)(null)(null)(e[2](f))
  )
  : undefined;
exports["axiom"] = a => b => c => d => e => f => (f[0] == "small") ? exports["family"](
      g => z_jAgda_Hilbert["_⊢_"]["ax"](null)(d(g))
  )(
    exports["by"](z_jAgda_PWSize["Poly"]["K"](1n))(
        g => z_jAgda_PW["≤refl"](
        z_jAgda_HilbertBounds["lines"](null)(null)(
          z_jAgda_Hilbert["_⊢_"]["ax"](null)(d(g))
  ) ) ) )(c)(
      g => z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(e(g))
  )(f[1])(
      g => z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(f[2](g))
  )
  : undefined;
exports["discharge"] = a => b => c => d => e => f => g => (f[0] == "small") ? (g[0] == "family") ? (g[2][0] == "by") ? exports["family"](
      h => z_jAgda_Hilbert["deduct"](null)(b(h))(c(h))(g[1](h))
  )(
    exports["by"](
      z_jAgda_PWSize["Poly"]["times"](g[2][1])(z_jAgda_PWSize["Poly"]["K"](5n))
    )(
      exports[
      "_NameId 680 (ModuleNameHash 13326278105084347014)"
      ]["line-bound"](null)(b)(c)(null)(null)(null)(null)(g[1])(g[2][1])(g[2][2])(null)(null)(null)(null)
  ) )( (
      h => i => agdaRTS.uprimIntegerPlus(h,i)
    )(4n)(z_jAgda_PW["max"](d)(g[3]))
  )(
      h => z_jAgda_HilbertBounds["deduction-depth"](null)(null)(c(h))(null)(g[1](h))(
      z_jAgda_PW["≤trans"](null)(null)(null)(e(h))(z_jAgda_PW["max-left"](d)(g[3]))
    )(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(g[1](h))(z_jAgda_PW["max-right"](d)(g[3]))(g[4](h))
  ) )(
    z_jAgda_PWSize["Poly"]["plus"](f[1])(g[5])
  )(
      h => z_jAgda_PWEncoding["deduct-labels"](null)(null)(null)(null)(g[1](h))(
      z_jAgda_PWEncoding["narrow-mono"](
        z_jAgda_PWSize["value"](f[1])(exports["norm"](h))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](f[1])(g[5])
        )(exports["norm"](h))
      )(b(h))(
        z_jAgda_PWSize["≤sum-left"](
          z_jAgda_PWSize["value"](f[1])(exports["norm"](h))
        )(null)
      )(f[2](h))
    )(
      z_jAgda_PWEncoding["labels-mono"](
        z_jAgda_PWSize["value"](g[5])(exports["norm"](h))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](f[1])(g[5])
        )(exports["norm"](h))
      )(null)(c(h))(g[1](h))(
        z_jAgda_PWSize["≤sum-right"](
          z_jAgda_PWSize["value"](f[1])(exports["norm"](h))
        )(
          z_jAgda_PWSize["value"](g[5])(exports["norm"](h))
      ) )(g[6](h))
  ) )
  : undefined
  : undefined
  : undefined;
exports[
"_NameId 680 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 680 (ModuleNameHash 13326278105084347014)"
]["line-bound"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => (
    p => z_jAgda_PW["≤trans"](null)(null)(null)(p)(
    z_jAgda_PWSize["prod-mono"](null)(
      z_jAgda_PWSize["value"](i)(exports["norm"](o))
    )(null)(5n)(j(o))(z_jAgda_PW["≤refl"](5n))
  )
  )(
    z_jAgda_HilbertBounds["deduction-lines"](null)(b(o))(c(o))(h(o))
  );
exports["future"] = a => b => c => d => e => f => g => (a[0] == "bounded") ? exports["weakenFamily"](
      h => z_jAgda_PW["translate"](a[1])(b(h))
  )(null)(null)(e)(f)(g)
  : (a[0] == "arr") ? (
    h => i => j => k => g(exports["_∘_"](e)(h))(i)(
      l => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(f(exports["Map"]["act"](h)(l)))(j(l))
  )(k)
  )
  : (a[0] == "all") ? (
    h => i => j => k => l => g(exports["_∘_"](e)(h))(i)(
      m => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(f(exports["Map"]["act"](h)(m)))(j(m))
  )(k)(l)
  )
  : undefined;
exports["atom-stable"] = a => b => c => d => e => exports["cut"](
      f => z_jAgda_Hilbert["notP"](
      z_jAgda_Hilbert["notP"](
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["p"](a)(b)(null)(null)(null)(f)
  ) ) )(f => z_jAgda_PW["translate"](a)(b(f)))(null)(
    exports["axiom"](null)(null)( (
        f => g => agdaRTS.uprimIntegerPlus(f,g)
      )(3n)(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["rank"](a)(null)(null)(null)(null)
    ) )(
        f => z_jAgda_Hilbert["Ax"]["DNE"](null)
    )(
        f => z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["nnd"](a)(b)(null)(null)(null)(f)
      )(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["pd"](a)(b)(null)(null)(null)(f)
    ) )(
      exports["small-imp"](
          f => z_jAgda_Hilbert["notP"](
          z_jAgda_Hilbert["notP"](
            exports[
            "_NameId 834 (ModuleNameHash 13326278105084347014)"
            ]["p"](a)(b)(null)(null)(null)(f)
      ) ) )(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["p"](a)(b)(null)(null)(null)
      )(
        exports["small-neg"](
            f => z_jAgda_Hilbert["notP"](
            exports[
            "_NameId 834 (ModuleNameHash 13326278105084347014)"
            ]["p"](a)(b)(null)(null)(null)(f)
        ) )(
          exports["small-neg"](
            exports[
            "_NameId 834 (ModuleNameHash 13326278105084347014)"
            ]["p"](a)(b)(null)(null)(null)
          )(
            exports[
            "_NameId 834 (ModuleNameHash 13326278105084347014)"
            ]["wp"](a)(b)(null)(d)(null)
      ) ) )(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["wp"](a)(b)(null)(d)(null)
  ) ) )(
    exports["discharge"](null)(
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["np"](a)(b)(null)(null)(null)
    )(f => z_jAgda_PW["Prop"]["noP"])( (
        f => g => agdaRTS.uprimIntegerPlus(f,g)
      )(1n)(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["rank"](a)(null)(null)(null)(null)
    ) )(
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["nd"](a)(b)(null)(null)(null)
    )(
      exports["small-neg"](
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["p"](a)(b)(null)(null)(null)
      )(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["wp"](a)(b)(null)(d)(null)
    ) )(
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["refutation"](a)(b)(c)(d)(e)
  ) );
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["wp"] = a => b => c => d => e => exports["small-formula"](a)(b)(d);
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["rank"] = a => b => c => d => e => z_jAgda_PW["rank"](a);
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["p"] = a => b => c => d => e => f => z_jAgda_PW["translate"](a)(b(f));
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["np"] = a => b => c => d => e => f => z_jAgda_Hilbert["notP"](
    exports[
    "_NameId 834 (ModuleNameHash 13326278105084347014)"
    ]["p"](a)(b)(null)(null)(null)(f)
  );
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["pd"] = a => b => c => d => e => f => z_jAgda_PW["depth-bound"](a)(b(f));
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["nd"] = a => b => c => d => e => f => z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
    exports[
    "_NameId 834 (ModuleNameHash 13326278105084347014)"
    ]["pd"](a)(b)(null)(null)(null)(f)
  )(z_jAgda_PW["_≤_"]["z≤"](null));
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["nnd"] = a => b => c => d => e => f => z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
    exports[
    "_NameId 834 (ModuleNameHash 13326278105084347014)"
    ]["nd"](a)(b)(null)(null)(null)(f)
  )(z_jAgda_PW["_≤_"]["z≤"](null));
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["negativeHyp"] = a => b => c => d => e => exports["assumption"](null)(null)( (
      f => g => agdaRTS.uprimIntegerPlus(f,g)
    )(1n)(
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["rank"](a)(null)(null)(null)(null)
  ) )(
    exports[
    "_NameId 834 (ModuleNameHash 13326278105084347014)"
    ]["nd"](a)(b)(null)(null)(null)
  )(
    exports["small-neg"](
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["p"](a)(b)(null)(null)(null)
    )(
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["wp"](a)(b)(null)(d)(null)
  ) );
exports[
"_NameId 834 (ModuleNameHash 13326278105084347014)"
]["refutation"] = a => b => c => d => e => e(exports["id"])(
      f => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["np"](a)(b)(null)(null)(null)(f)
    )(
      c(
        exports["Map"]["act"](exports["id"])(f)
  ) ) )(
      f => g => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
  )(
      f => g => h => exports["cut"](
        i => exports[
      "_NameId 834 (ModuleNameHash 13326278105084347014)"
      ]["p"](a)(b)(null)(null)(null)(exports["Map"]["act"](f)(i))
    )(
        i => z_jAgda_PW["translate"](z_jAgda_PW["Formula"]["bot"])(
        exports["atIndex"](exports["atIndex"](b)(exports["id"]))(f)(i)
    ) )(null)(
      exports["weakenFamily"](
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["np"](a)(b)(null)(null)(null)
      )(null)(null)(f)(h)(
        exports[
        "_NameId 834 (ModuleNameHash 13326278105084347014)"
        ]["negativeHyp"](a)(b)(null)(d)(null)
  ) ) );
exports["stable"] = a => (a[0] == "bounded") ? exports["atom-stable"](a[1])
  : (a[0] == "arr") ? (
    b => c => d => e => f => g => h => i => exports["stable"](a[2])(exports["atIndex"](b)(f))(g)(exports["env-pull"](null)(d)(f))(
      j => k => l => m => e(exports["_∘_"](f)(j))(k)(
        n => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(h(exports["Map"]["act"](j)(n)))(l(n))
    )(
        n => o => p => q => m(n)(o)(p)(
        q(exports["id"])(
            r => o(
            exports["Map"]["act"](exports["id"])(r)
        ) )(r => s => t => t)(
          exports["future"](a[1])(exports["atIndex"](b)(f))(null)(null)(exports["_∘_"](j)(n))(
              r => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(l(exports["Map"]["act"](n)(r)))(p(r))
          )(i)
  ) ) ) )
  )
  : (a[0] == "all") ? (
    b => c => d => e => f => g => h => i => j => exports["stable"](a[1])(
    exports["bind"](i)(exports["atIndex"](b)(f))
  )(g)(
    exports["env-bind"](null)(null)(j)(exports["env-pull"](null)(d)(f))
  )(
      k => l => m => n => e(exports["_∘_"](f)(k))(l)(
        o => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(h(exports["Map"]["act"](k)(o)))(m(o))
    )(
        o => p => q => r => n(o)(p)(q)(
        r(exports["id"])(
            s => p(
            exports["Map"]["act"](exports["id"])(s)
        ) )(s => t => u => u)(
            s => i(
            exports["Map"]["act"](k)(exports["Map"]["act"](o)(s))
        ) )(
          exports["pull"](null)(j)(exports["_∘_"](k)(o))
  ) ) ) )
  )
  : undefined;
exports["K-preserves"] = a => b => c => d => e => f => g => h => i => j => k => l => exports["future"](a)(exports["atIndex"](c)(e))(null)(null)(i)(k)(h);
exports["S-preserves"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => i(exports["_∘_"](j)(n))(o)(
      r => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(l(exports["Map"]["act"](n)(r)))(p(r))
  )(q)(exports["id"])(
      r => o(
      exports["Map"]["act"](exports["id"])(r)
  ) )(r => s => t => t)(m(n)(o)(p)(q));
exports["DNE-preserves"] = a => b => c => d => e => f => g => h => exports["stable"](a)(exports["atIndex"](b)(e))(f)(exports["env-pull"](null)(d)(e))(h);
exports["retag"] = a => b => c => d => e => (e[0] == "family") ? (e[2][0] == "by") ? exports["family"](f => e[1](f))(
    exports["by"](e[2][1])(
      exports[
      "_NameId 1112 (ModuleNameHash 13326278105084347014)"
      ]["lines′"](null)(null)(null)(null)(null)(null)(e[2][2])(null)(null)(null)(null)
  ) )(e[3])(
    exports[
    "_NameId 1112 (ModuleNameHash 13326278105084347014)"
    ]["fits′"](null)(null)(null)(null)(null)(null)(null)(null)(e[4])(null)(null)
  )(e[5])(f => e[6](f))
  : undefined
  : undefined;
exports[
"_NameId 1112 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 1112 (ModuleNameHash 13326278105084347014)"
]["moved-width"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => r;
exports[
"_NameId 1112 (ModuleNameHash 13326278105084347014)"
]["moved-fits"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => q;
exports[
"_NameId 1112 (ModuleNameHash 13326278105084347014)"
]["lines′"] = a => b => c => d => e => f => g => h => i => j => k => l => g(l);
exports[
"_NameId 1112 (ModuleNameHash 13326278105084347014)"
]["fits′"] = a => b => c => d => e => f => g => h => i => j => k => l => i(l);
exports["head"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(a,{"[]": () => 0n,"_∷_": (b,c) => b});
exports["drop"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(a,{"[]": () => a,"_∷_": (b,c) => c});
exports["head-fits"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_PW["_≤_"]["z≤"](null),
      "_∷_": (b,c) => z_jAgda_PWSize["≤sum-left"](b)(null)
  } );
exports["drop-fits"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_PW["_≤_"]["z≤"](null),
      "_∷_": (b,c) => z_jAgda_PWSize["≤sum-right"](b)(exports["norm"](c))
  } );
exports["chainFamily"] = a => b => c => d => e => f => (d[0] == "by") ? exports["family"](
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["output"](null)(b)(c)(null)(null)(e)(f)
  )(
    exports["by"](
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["total"](null)(null)(null)(d[1])(null)(e)(f)
    )(
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["size"](null)(b)(c)(d[1])(d[2])(e)(f)
  ) )(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["d"](null)(null)(null)(null)(null)(e)(f)
  )(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["fit"](null)(null)(c)(null)(null)(e)(f)
  )(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["width′"](null)(null)(null)(d[1])(null)(e)(f)
  )(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["wide"](null)(b)(c)(d[1])(d[2])(e)(f)
  )
  : undefined;
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["ps"] = a => b => c => d => e => f => g => exports["Polynomial"]["expression"](exports["Family"]["lines"](g));
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["pb"] = a => b => c => d => e => f => g => exports["Polynomial"]["expression"](exports["Family"]["lines"](f));
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["input-cost"] = a => b => c => d => e => f => g => z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
    z_jAgda_PWSize["Poly"]["plus"](d)(z_jAgda_PWSize["Poly"]["X"])
  );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["budget"] = a => b => c => d => e => f => g => z_jAgda_PWSize["compose"](
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["ps"](null)(null)(null)(null)(null)(null)(g)
  )(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["input-cost"](null)(null)(null)(d)(null)(null)(null)
  );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["total"] = a => b => c => d => e => f => g => z_jAgda_PWSize["Poly"]["plus"](
    z_jAgda_PWSize["Poly"]["times"](d)(
      z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
        exports[
        "_NameId 1242 (ModuleNameHash 13326278105084347014)"
        ]["budget"](null)(null)(null)(d)(null)(null)(g)
  ) ) )(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["pb"](null)(null)(null)(null)(null)(f)(null)
  );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["d"] = a => b => c => d => e => f => g => z_jAgda_PW["max"](exports["Family"]["ceiling"](f))(exports["Family"]["ceiling"](g));
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["each"] = a => b => c => d => e => f => g => h => i => exports["Family"]["proof"](g)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(h)
  );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["output"] = a => b => c => d => e => f => g => h => z_jAgda_Hilbert["chain"](null)(i => b(i)(h))(exports["Family"]["proof"](f)(h))(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["each"](null)(null)(null)(null)(null)(null)(g)(h)
  )(c(h));
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["step-size"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["≤trans"](null)(null)(null)(
    exports["Polynomial"]["bounds"](exports["Family"]["lines"](g))(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(h)
  ) )(
    exports["poly-mono"](
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["ps"](null)(null)(null)(null)(null)(null)(g)
    )(
      exports["norm"](
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(h)
    ) )( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(
          z_jAgda_PWSize["value"](d)(exports["norm"](h))
      ) )(exports["norm"](h))
    )(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWSize["sum-mono"](null)(
          z_jAgda_PWSize["value"](d)(exports["norm"](h))
        )(null)(exports["norm"](h))(
          z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["≤refl"](i))(
            z_jAgda_PW["≤trans"](null)(null)(null)(j)(e(h))
        ) )(
          z_jAgda_PW["≤refl"](exports["norm"](h))
  ) ) ) );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["step-width"] = a => b => c => d => e => f => g => z_jAgda_PWSize["compose"](exports["Family"]["width"](g))(
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["input-cost"](null)(null)(null)(d)(null)(null)(null)
  );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["width′"] = a => b => c => d => e => f => g => z_jAgda_PWSize["Poly"]["plus"](
    exports[
    "_NameId 1242 (ModuleNameHash 13326278105084347014)"
    ]["step-width"](null)(null)(null)(d)(null)(null)(g)
  )(exports["Family"]["width"](f));
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["cap-step"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWEncoding["labels-mono"](
    z_jAgda_PWSize["value"](exports["Family"]["width"](g))( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(exports["norm"](h))
      )(i)
  ) )(
    z_jAgda_PWSize["value"](exports["Family"]["width"](g))( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(
          z_jAgda_PWSize["value"](d)(exports["norm"](h))
      ) )(exports["norm"](h))
  ) )(null)(
    z_jAgda_PW["Prop"]["impP"](b(i)(h))(
      b( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(i)
      )(h)
  ) )(
    exports["Family"]["proof"](g)(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(h)
  ) )(
    exports["poly-mono"](exports["Family"]["width"](g))( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(exports["norm"](h))
      )(i)
    )( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(
          z_jAgda_PWSize["value"](d)(exports["norm"](h))
      ) )(exports["norm"](h))
    )(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWSize["sum-mono"](null)(
          z_jAgda_PWSize["value"](d)(exports["norm"](h))
        )(null)(exports["norm"](h))(
          z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["≤refl"](i))(
            z_jAgda_PW["≤trans"](null)(null)(null)(j)(e(h))
        ) )(
          z_jAgda_PW["≤refl"](exports["norm"](h))
  ) ) ) )(
    exports["Family"]["labels"](g)(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(h)
  ) );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["wide"] = a => b => c => d => e => f => g => h => z_jAgda_PWEncoding["chain-labels"](null)(null)(null)(null)(null)(c(h))(
    z_jAgda_PWEncoding["labels-mono"](
      z_jAgda_PWSize["value"](exports["Family"]["width"](f))(exports["norm"](h))
    )(
      z_jAgda_PWSize["value"](
        exports[
        "_NameId 1242 (ModuleNameHash 13326278105084347014)"
        ]["width′"](null)(null)(null)(d)(null)(f)(g)
      )(exports["norm"](h))
    )(null)(b(0n)(h))(exports["Family"]["proof"](f)(h))(
      z_jAgda_PWSize["≤sum-right"](
        z_jAgda_PWSize["value"](
          exports[
          "_NameId 1242 (ModuleNameHash 13326278105084347014)"
          ]["step-width"](null)(null)(null)(d)(null)(null)(g)
        )(exports["norm"](h))
      )(
        z_jAgda_PWSize["value"](exports["Family"]["width"](f))(exports["norm"](h))
    ) )(exports["Family"]["labels"](f)(h))
  )(
      i => j => z_jAgda_PWEncoding["labels-mono"](
      z_jAgda_PWSize["value"](
        exports[
        "_NameId 1242 (ModuleNameHash 13326278105084347014)"
        ]["step-width"](null)(null)(null)(d)(null)(null)(g)
      )(exports["norm"](h))
    )(
      z_jAgda_PWSize["value"](
        exports[
        "_NameId 1242 (ModuleNameHash 13326278105084347014)"
        ]["width′"](null)(null)(null)(d)(null)(f)(g)
      )(exports["norm"](h))
    )(null)(
      z_jAgda_Hilbert["_⇒_"](b(i)(h))(
        b( (
            k => l => agdaRTS.uprimIntegerPlus(k,l)
          )(1n)(i)
        )(h)
    ) )(
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["each"](null)(null)(null)(null)(null)(null)(g)(h)(i)
    )(
      z_jAgda_PWSize["≤sum-left"](
        z_jAgda_PWSize["value"](
          exports[
          "_NameId 1242 (ModuleNameHash 13326278105084347014)"
          ]["step-width"](null)(null)(null)(d)(null)(null)(g)
        )(exports["norm"](h))
      )(null)
    )(
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["cap-step"](null)(b)(null)(d)(e)(null)(g)(h)(i)(j)
  ) );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["size"] = a => b => c => d => e => f => g => h => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_HilbertBounds["chain-lines"](null)(i => b(i)(h))(exports["Family"]["proof"](f)(h))(
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["each"](null)(null)(null)(null)(null)(null)(g)(h)
    )(c(h))(
      z_jAgda_PWSize["value"](
        exports[
        "_NameId 1242 (ModuleNameHash 13326278105084347014)"
        ]["budget"](null)(null)(null)(d)(null)(null)(g)
      )(exports["norm"](h))
    )(
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["step-size"](null)(null)(null)(d)(e)(null)(g)(h)
  ) )(
    z_jAgda_PWSize["sum-mono"](null)( (
        i => j => agdaRTS.uprimIntegerMultiply(i,j)
      )(
        z_jAgda_PWSize["value"](d)(exports["norm"](h))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
            exports[
            "_NameId 1242 (ModuleNameHash 13326278105084347014)"
            ]["budget"](null)(null)(null)(d)(null)(null)(g)
        ) )(exports["norm"](h))
    ) )(null)(
      z_jAgda_PWSize["value"](
        exports[
        "_NameId 1242 (ModuleNameHash 13326278105084347014)"
        ]["pb"](null)(null)(null)(null)(null)(f)(null)
      )(exports["norm"](h))
    )(
      z_jAgda_PWSize["prod-mono"](null)(
        z_jAgda_PWSize["value"](d)(exports["norm"](h))
      )(null)(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
            exports[
            "_NameId 1242 (ModuleNameHash 13326278105084347014)"
            ]["budget"](null)(null)(null)(d)(null)(null)(g)
        ) )(exports["norm"](h))
      )(e(h))(
        z_jAgda_PW["≤refl"]( (
            i => j => agdaRTS.uprimIntegerPlus(i,j)
          )(1n)(
            z_jAgda_PWSize["value"](
              exports[
              "_NameId 1242 (ModuleNameHash 13326278105084347014)"
              ]["budget"](null)(null)(null)(d)(null)(null)(g)
            )(exports["norm"](h))
    ) ) ) )(
      exports["Polynomial"]["bounds"](exports["Family"]["lines"](f))(h)
  ) );
exports[
"_NameId 1242 (ModuleNameHash 13326278105084347014)"
]["fit"] = a => b => c => d => e => f => g => h => z_jAgda_HilbertBounds["chain-depth"](null)(null)(null)(null)(null)(c(h))(
    z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(exports["Family"]["proof"](f)(h))(
      z_jAgda_PW["max-left"](exports["Family"]["ceiling"](f))(exports["Family"]["ceiling"](g))
    )(exports["Family"]["fits"](f)(h))
  )(
      i => j => z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(
      exports[
      "_NameId 1242 (ModuleNameHash 13326278105084347014)"
      ]["each"](null)(null)(null)(null)(null)(null)(g)(h)(i)
    )(
      z_jAgda_PW["max-right"](exports["Family"]["ceiling"](f))(exports["Family"]["ceiling"](g))
    )(
      exports["Family"]["fits"](g)(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](i)(h)
  ) ) );
exports["U-induction"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["chainFamily"](null)(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["p"](a)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)
  )(p)(q)(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["base′"](a)(b)(null)(null)(e)(null)(null)(h)(i)(null)(k)(null)(m)(null)(o)(null)(null)
  )(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["steps"](a)(b)(null)(d)(e)(null)(null)(null)(i)(null)(null)(l)(m)(n)(o)(null)(null)
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["e"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["atIndex"](
    exports["atIndex"](exports["atIndex"](b)(e))(i)
  )(m);
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["p"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => s => z_jAgda_PW["translate"](a)(
    z_jAgda_PW["extend"](r)(
      exports[
      "_NameId 1384 (ModuleNameHash 13326278105084347014)"
      ]["e"](null)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)(s)
  ) );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["base′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["retag"](null)(null)(null)(null)(
    exports["weakenFamily"](
        r => z_jAgda_PW["translate"](
        z_jAgda_PWBridge["subB"](
          z_jAgda_PWBridge["plug"](z_jAgda_PW["Term"]["lit"](0n))
        )(a)
      )(exports["atIndex"](b)(e)(r))
    )(null)(null)(exports["_∘_"](i)(m))(
        r => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(k(exports["Map"]["act"](m)(r)))(o(r))
    )(h)
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["Γi"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["p"](a)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)(exports["head"](r))(exports["drop"](r))
  )(n(exports["drop"](r)));
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["be"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["env-bind"](null)(null)(exports["head-bound"])(
    exports["env-pull"](null)(
      exports["env-pull"](null)(
        exports["env-pull"](null)(exports["env-pull"](null)(d)(e))(i)
      )(m)
    )(exports["tailMap"])
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["wp"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["small-formula"](a)(
    exports["bind"](exports["head"])(
      exports["atIndex"](
        exports[
        "_NameId 1384 (ModuleNameHash 13326278105084347014)"
        ]["e"](null)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)
      )(exports["tailMap"])
  ) )(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["be"](null)(null)(null)(d)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["previous"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["assumption"](null)(null)(z_jAgda_PW["rank"](a))(
      r => z_jAgda_PW["depth-bound"](a)(
      z_jAgda_PW["extend"](exports["head"](r))(
        exports[
        "_NameId 1384 (ModuleNameHash 13326278105084347014)"
        ]["e"](null)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)(exports["drop"](r))
  ) ) )(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["wp"](a)(b)(null)(d)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["rhs"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => l(exports["_∘_"](m)(exports["tailMap"]))(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["Γi"](a)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(n)(null)(null)(null)
  )(
      r => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(o(exports["drop"](r)))(
        s => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
  ) )(exports["head"])(exports["head-bound"])(exports["id"])(
      r => exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["Γi"](a)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(n)(null)(null)(null)(
      exports["Map"]["act"](exports["id"])(r)
  ) )(r => s => t => t)(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["previous"](a)(b)(null)(d)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["lhs"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => z_jAgda_PW["extend"](exports["head"](r))(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["e"](null)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)(exports["drop"](r))
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["next"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["retag"](null)(null)(null)(null)(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["rhs"](a)(b)(null)(d)(e)(null)(null)(null)(i)(null)(null)(l)(m)(n)(o)(null)(null)
  );
exports[
"_NameId 1384 (ModuleNameHash 13326278105084347014)"
]["steps"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["discharge"](null)(
      r => exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["p"](a)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)(exports["head"](r))(exports["drop"](r))
  )(
      r => exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["p"](a)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)( (
        s => t => agdaRTS.uprimIntegerPlus(s,t)
      )(1n)(exports["head"](r))
    )(exports["drop"](r))
  )(z_jAgda_PW["rank"](a))(
      r => z_jAgda_PW["depth-bound"](a)(
      exports[
      "_NameId 1384 (ModuleNameHash 13326278105084347014)"
      ]["lhs"](null)(b)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)(r)
  ) )(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["wp"](a)(b)(null)(d)(e)(null)(null)(null)(i)(null)(null)(null)(m)(null)(null)(null)(null)
  )(
    exports[
    "_NameId 1384 (ModuleNameHash 13326278105084347014)"
    ]["next"](a)(b)(null)(d)(e)(null)(null)(null)(i)(null)(null)(l)(m)(n)(o)(null)(null)
  );
exports["uniform-subst"] = a => b => c => d => e => f => (a[0] == "bounded") ? z_jAgda_PWBridge["both"](
    exports["retag"](null)(null)(null)(null)
  )(
    exports["retag"](null)(null)(null)(null)
  )
  : (a[0] == "arr") ? z_jAgda_PWBridge["both"](
      g => h => i => j => k => z_jAgda_PWBridge["Both"]["forward"](
      exports["uniform-subst"](a[2])(null)(null)(null)(null)(null)
    )(
      g(h)(i)(j)(
        z_jAgda_PWBridge["Both"]["backward"](
          exports["uniform-subst"](a[1])(null)(null)(null)(null)(null)
        )(k)
  ) ) )(
      g => h => i => j => k => z_jAgda_PWBridge["Both"]["backward"](
      exports["uniform-subst"](a[2])(null)(null)(null)(null)(null)
    )(
      g(h)(i)(j)(
        z_jAgda_PWBridge["Both"]["forward"](
          exports["uniform-subst"](a[1])(null)(null)(null)(null)(null)
        )(k)
  ) ) )
  : (a[0] == "all") ? z_jAgda_PWBridge["both"](
      g => h => i => j => k => l => z_jAgda_PWBridge["Both"]["forward"](
      exports["uniform-subst"](a[1])(null)(null)(null)(null)(null)
    )(g(h)(i)(j)(k)(l))
  )(
      g => h => i => j => k => l => z_jAgda_PWBridge["Both"]["backward"](
      exports["uniform-subst"](a[1])(null)(null)(null)(null)(null)
    )(g(h)(i)(j)(k)(l))
  )
  : undefined;
exports["explodeP"] = a => b => c => z_jAgda_Hilbert["_⊢_"]["mp"](
    z_jAgda_Hilbert["notP"](z_jAgda_Hilbert["notP"](b))
  )(null)(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["DNE"](null))
  )(
    z_jAgda_Hilbert["_⊢_"]["mp"](z_jAgda_PW["Prop"]["noP"])(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
        z_jAgda_Hilbert["Ax"]["K"](null)(null)
    ) )(c)
  );
exports["explode-depth"] = a => b => c => d => e => f => z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
    z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(
      z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
        z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
          z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(e)(z_jAgda_PW["_≤_"]["z≤"](null))
        )(z_jAgda_PW["_≤_"]["z≤"](null))
      )(e)
  ) )(
    z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
      z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(
        z_jAgda_HilbertBounds["K-depth"](null)(null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))(
          z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(e)(z_jAgda_PW["_≤_"]["z≤"](null))
    ) ) )(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(d)(z_jAgda_PW["≤refl"](c))(f)
  ) );
exports["guarded-cast"] = a => b => c => d => e => f => g => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    d,
    {
      "false": () => exports["explodeP"](null)(b)(f),
      "true": () => g
  } );
exports["cast-lines"] = a => b => c => d => e => f => g => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    d,
    {
      "false": () => z_jAgda_PWSize["≤sum-left"]( (
          h => i => agdaRTS.uprimIntegerPlus(h,i)
        )(4n)(
          z_jAgda_HilbertBounds["lines"](null)(null)(f)
      ) )(null),
      "true": () => z_jAgda_PWSize["≤sum-right"]( (
          h => i => agdaRTS.uprimIntegerPlus(h,i)
        )(4n)(
          z_jAgda_HilbertBounds["lines"](null)(null)(f)
      ) )(
        z_jAgda_HilbertBounds["lines"](null)(null)(g)
  ) } );
exports["cast-depth"] = a => b => c => d => e => f => g => h => i => j => k => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    d,
    {
      "false": () => exports["explode-depth"](null)(null)(h)(f)(k)(i),
      "true": () => z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(g)(z_jAgda_PW["≤refl"](h))(j)
  } );
exports["cast-width"] = a => b => c => d => e => f => g => h => i => j => k => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    d,
    {
      "false": () => z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
        z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(
          z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(
            z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(
              z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(k)(z_jAgda_PWEncoding["Narrow"]["F"])
            )(z_jAgda_PWEncoding["Narrow"]["F"])
          )(k)
      ) )(
        z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
          z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(
            z_jAgda_PWEncoding["K-narrow"](null)(null)(null)(z_jAgda_PWEncoding["Narrow"]["F"])(
              z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(k)(z_jAgda_PWEncoding["Narrow"]["F"])
        ) ) )(i)
      ),
      "true": () => j
  } );
exports["cast-family"] = a => b => c => d => e => f => g => h => i => j => (f[0] == "family") ? (f[2][0] == "by") ? (g[0] == "family") ? (g[2][0] == "by") ? (j[0] == "small") ? exports["family"](
      k => exports["guarded-cast"](null)(b(k))(null)(d(k))(null)(f[1](k))(g[1](k))
  )(
    exports["by"](
      z_jAgda_PWSize["Poly"]["plus"](
        z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](4n))(f[2][1])
      )(g[2][1])
    )(
        k => z_jAgda_PW["≤trans"](null)(null)(null)(
        exports["cast-lines"](null)(null)(null)(d(k))(null)(f[1](k))(g[1](k))
      )(
        z_jAgda_PWSize["sum-mono"](null)( (
            l => m => agdaRTS.uprimIntegerPlus(l,m)
          )(4n)(
            z_jAgda_PWSize["value"](f[2][1])(exports["norm"](k))
        ) )(null)(
          z_jAgda_PWSize["value"](g[2][1])(exports["norm"](k))
        )(
          z_jAgda_PWSize["sum-mono"](null)(4n)(null)(
            z_jAgda_PWSize["value"](f[2][1])(exports["norm"](k))
          )(z_jAgda_PW["≤refl"](4n))(f[2][2](k))
        )(g[2][2](k))
  ) ) )( (
      k => l => agdaRTS.uprimIntegerPlus(k,l)
    )(3n)(
      exports[
      "_NameId 1844 (ModuleNameHash 13326278105084347014)"
      ]["k"](null)(null)(null)(null)(null)(null)(null)(null)(f[3])(null)(null)(null)(null)(null)(null)(g[3])(null)(null)(null)(h)(null)(null)(null)
  ) )(
      k => exports["cast-depth"](null)(null)(null)(d(k))(null)(f[1](k))(g[1](k))(
      exports[
      "_NameId 1844 (ModuleNameHash 13326278105084347014)"
      ]["k"](null)(null)(null)(null)(null)(null)(null)(null)(f[3])(null)(null)(null)(null)(null)(null)(g[3])(null)(null)(null)(h)(null)(null)(null)
    )(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(f[1](k))(
        z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["max-left"](f[3])(g[3]))(
          z_jAgda_PW["max-left"](z_jAgda_PW["max"](f[3])(g[3]))(h)
      ) )(f[4](k))
    )(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(g[1](k))(
        z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["max-right"](f[3])(g[3]))(
          z_jAgda_PW["max-left"](z_jAgda_PW["max"](f[3])(g[3]))(h)
      ) )(g[4](k))
    )(
      z_jAgda_PW["≤trans"](null)(null)(null)(i(k))(
        z_jAgda_PW["max-right"](z_jAgda_PW["max"](f[3])(g[3]))(h)
  ) ) )(
    z_jAgda_PWSize["Poly"]["plus"](f[5])(
      z_jAgda_PWSize["Poly"]["plus"](g[5])(j[1])
  ) )(
      k => exports["cast-width"](null)(null)(null)(d(k))(null)(null)(null)(null)(
      z_jAgda_PWEncoding["labels-mono"](
        z_jAgda_PWSize["value"](f[5])(exports["norm"](k))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](f[5])(
            z_jAgda_PWSize["Poly"]["plus"](g[5])(j[1])
        ) )(exports["norm"](k))
      )(null)(z_jAgda_PW["constant"](d(k)))(f[1](k))(
        z_jAgda_PWSize["≤sum-left"](
          z_jAgda_PWSize["value"](f[5])(exports["norm"](k))
        )(null)
      )(f[6](k))
    )(
      z_jAgda_PWEncoding["labels-mono"](
        z_jAgda_PWSize["value"](g[5])(exports["norm"](k))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](f[5])(
            z_jAgda_PWSize["Poly"]["plus"](g[5])(j[1])
        ) )(exports["norm"](k))
      )(null)(a(k))(g[1](k))(
        z_jAgda_PW["≤trans"](null)(null)(null)(
          z_jAgda_PWSize["≤sum-left"](
            z_jAgda_PWSize["value"](g[5])(exports["norm"](k))
          )(null)
        )(
          z_jAgda_PWSize["≤sum-right"](
            z_jAgda_PWSize["value"](f[5])(exports["norm"](k))
          )( (
              l => m => agdaRTS.uprimIntegerPlus(l,m)
            )(
              z_jAgda_PWSize["value"](g[5])(exports["norm"](k))
            )(
              z_jAgda_PWSize["value"](j[1])(exports["norm"](k))
      ) ) ) )(g[6](k))
    )(
      z_jAgda_PWEncoding["narrow-mono"](
        z_jAgda_PWSize["value"](j[1])(exports["norm"](k))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](f[5])(
            z_jAgda_PWSize["Poly"]["plus"](g[5])(j[1])
        ) )(exports["norm"](k))
      )(b(k))(
        z_jAgda_PW["≤trans"](null)(null)(null)(
          z_jAgda_PWSize["≤sum-right"](
            z_jAgda_PWSize["value"](g[5])(exports["norm"](k))
          )(
            z_jAgda_PWSize["value"](j[1])(exports["norm"](k))
        ) )(
          z_jAgda_PWSize["≤sum-right"](
            z_jAgda_PWSize["value"](f[5])(exports["norm"](k))
          )( (
              l => m => agdaRTS.uprimIntegerPlus(l,m)
            )(
              z_jAgda_PWSize["value"](g[5])(exports["norm"](k))
            )(
              z_jAgda_PWSize["value"](j[1])(exports["norm"](k))
      ) ) ) )(j[2](k))
  ) )
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined;
exports[
"_NameId 1844 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 1844 (ModuleNameHash 13326278105084347014)"
]["k"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => s => t => u => v => w => z_jAgda_PW["max"](z_jAgda_PW["max"](i)(p))(t);
exports["uniform-equality"] = a => b => c => d => e => f => g => h => i => (a[0] == "bounded") ? z_jAgda_PWBridge["both"](
      j => exports["cast-family"](
        k => z_jAgda_PW["translate"](a[1])(b(k))
    )(
        k => z_jAgda_PW["translate"](a[1])(c(k))
    )(null)(e)(null)(i)(j)(z_jAgda_PW["rank"](a[1]))(
        k => z_jAgda_PW["depth-bound"](a[1])(c(k))
    )(exports["small-formula"](a[1])(c)(g))
  )(
      j => exports["cast-family"](
        k => z_jAgda_PW["translate"](a[1])(c(k))
    )(
        k => z_jAgda_PW["translate"](a[1])(b(k))
    )(null)(e)(null)(i)(j)(z_jAgda_PW["rank"](a[1]))(
        k => z_jAgda_PW["depth-bound"](a[1])(b(k))
    )(exports["small-formula"](a[1])(b)(f))
  )
  : (a[0] == "arr") ? z_jAgda_PWBridge["both"](
      j => k => l => m => n => z_jAgda_PWBridge["Both"]["forward"](
      exports[
      "_NameId 1984 (ModuleNameHash 13326278105084347014)"
      ]["adapt"](null)(null)(b)(c)(null)(e)(f)(g)(null)(i)(a[2])(k)(l)(m)
    )(
      j(k)(l)(m)(
        z_jAgda_PWBridge["Both"]["backward"](
          exports[
          "_NameId 1984 (ModuleNameHash 13326278105084347014)"
          ]["adapt"](null)(null)(b)(c)(null)(e)(f)(g)(null)(i)(a[1])(k)(l)(m)
        )(n)
  ) ) )(
      j => k => l => m => n => z_jAgda_PWBridge["Both"]["backward"](
      exports[
      "_NameId 1984 (ModuleNameHash 13326278105084347014)"
      ]["adapt"](null)(null)(b)(c)(null)(e)(f)(g)(null)(i)(a[2])(k)(l)(m)
    )(
      j(k)(l)(m)(
        z_jAgda_PWBridge["Both"]["forward"](
          exports[
          "_NameId 1984 (ModuleNameHash 13326278105084347014)"
          ]["adapt"](null)(null)(b)(c)(null)(e)(f)(g)(null)(i)(a[1])(k)(l)(m)
        )(n)
  ) ) )
  : (a[0] == "all") ? z_jAgda_PWBridge["both"](
      j => k => l => m => n => o => z_jAgda_PWBridge["Both"]["forward"](
      exports[
      "_NameId 2046 (ModuleNameHash 13326278105084347014)"
      ]["adapt"](a[1])(b)(c)(null)(e)(f)(g)(null)(i)(k)(l)(m)(n)(o)
    )(j(k)(l)(m)(n)(o))
  )(
      j => k => l => m => n => o => z_jAgda_PWBridge["Both"]["backward"](
      exports[
      "_NameId 2046 (ModuleNameHash 13326278105084347014)"
      ]["adapt"](a[1])(b)(c)(null)(e)(f)(g)(null)(i)(k)(l)(m)(n)(o)
    )(j(k)(l)(m)(n)(o))
  )
  : undefined;
exports[
"_NameId 1984 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 1984 (ModuleNameHash 13326278105084347014)"
]["adapt"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["uniform-equality"](k)(exports["atIndex"](c)(l))(exports["atIndex"](d)(l))(m)(o => f(exports["Map"]["act"](l)(o)))(exports["env-pull"](null)(g)(l))(exports["env-pull"](null)(h)(l))(null)(
    exports["weakenFamily"](o => z_jAgda_PW["constant"](f(o)))(null)(null)(l)(n)(j)
  );
exports[
"_NameId 2046 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 2046 (ModuleNameHash 13326278105084347014)"
]["adapt"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["uniform-equality"](a)(
    exports["bind"](m)(exports["atIndex"](b)(j))
  )(
    exports["bind"](m)(exports["atIndex"](c)(j))
  )(k)(o => e(exports["Map"]["act"](j)(o)))(
    exports["env-bind"](null)(null)(n)(exports["env-pull"](null)(f)(j))
  )(
    exports["env-bind"](null)(null)(n)(exports["env-pull"](null)(g)(j))
  )(null)(
    exports["weakenFamily"](o => z_jAgda_PW["constant"](e(o)))(null)(null)(j)(l)(i)
  );
exports["U-Leibniz"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_PWBridge["Both"]["backward"](
    exports["uniform-subst"](a)(null)(null)(null)(null)(null)
  )(
    z_jAgda_PWBridge["Both"]["forward"](
      exports["uniform-equality"](a)(
        exports[
        "_NameId 2150 (ModuleNameHash 13326278105084347014)"
        ]["left"](null)(b)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
      )(
        exports[
        "_NameId 2150 (ModuleNameHash 13326278105084347014)"
        ]["right"](null)(null)(c)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
      )(null)(
        exports[
        "_NameId 2150 (ModuleNameHash 13326278105084347014)"
        ]["flag"](null)(b)(c)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
      )(
        exports["env-bind"](null)(null)(
          exports["term-feasible"](b)(
            exports[
            "_NameId 2150 (ModuleNameHash 13326278105084347014)"
            ]["env′"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
          )(
            exports[
            "_NameId 2150 (ModuleNameHash 13326278105084347014)"
            ]["eb"](null)(null)(null)(null)(null)(f)(g)(null)(null)(null)(k)(null)(null)(null)
        ) )(
          exports[
          "_NameId 2150 (ModuleNameHash 13326278105084347014)"
          ]["eb"](null)(null)(null)(null)(null)(f)(g)(null)(null)(null)(k)(null)(null)(null)
      ) )(
        exports["env-bind"](null)(null)(
          exports["term-feasible"](c)(
            exports[
            "_NameId 2150 (ModuleNameHash 13326278105084347014)"
            ]["env′"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
          )(
            exports[
            "_NameId 2150 (ModuleNameHash 13326278105084347014)"
            ]["eb"](null)(null)(null)(null)(null)(f)(g)(null)(null)(null)(k)(null)(null)(null)
        ) )(
          exports[
          "_NameId 2150 (ModuleNameHash 13326278105084347014)"
          ]["eb"](null)(null)(null)(null)(null)(f)(g)(null)(null)(null)(k)(null)(null)(null)
      ) )(null)(
        exports["weakenFamily"](
            o => z_jAgda_PW["translate"](z_jAgda_PW["Formula"]["eq"](b)(c))(exports["atIndex"](d)(g)(o))
        )(null)(null)(k)(m)(j)
    ) )(
      z_jAgda_PWBridge["Both"]["forward"](
        exports["uniform-subst"](a)(null)(null)(null)(null)(null)
      )(n)
  ) );
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
] = {};
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["env′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["atIndex"](exports["atIndex"](d)(g))(k);
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["eb"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["env-pull"](null)(exports["env-pull"](null)(f)(g))(k);
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["l′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => z_jAgda_PW["evalT"](b)(
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["env′"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)(o)
  );
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["r′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => z_jAgda_PW["evalT"](c)(
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["env′"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)(o)
  );
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["left"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["bind"](
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["l′"](null)(b)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
  )(
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["env′"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
  );
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["right"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["bind"](
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["r′"](null)(null)(c)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
  )(
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["env′"](null)(null)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)
  );
exports[
"_NameId 2150 (ModuleNameHash 13326278105084347014)"
]["flag"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => (
    p => q => agdaRTS.uprimIntegerEqual(p,q)
  )(
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["l′"](null)(b)(null)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)(o)
  )(
    exports[
    "_NameId 2150 (ModuleNameHash 13326278105084347014)"
    ]["r′"](null)(null)(c)(d)(null)(null)(g)(null)(null)(null)(k)(null)(null)(null)(o)
  );
exports["id"] = exports["map"](a => a)(
    exports["by"](z_jAgda_PWSize["Poly"]["X"])(
        a => z_jAgda_PW["≤refl"](exports["norm"](a))
  ) );
exports["small-true"] = exports["small"](z_jAgda_PWSize["Poly"]["K"](0n))(
      a => z_jAgda_PWEncoding["Narrow"]["T"]
  );
exports["small-false"] = exports["small"](z_jAgda_PWSize["Poly"]["K"](0n))(
      a => z_jAgda_PWEncoding["Narrow"]["F"]
  );
exports["tailMap"] = exports["map"](exports["drop"])(
    exports["by"](z_jAgda_PWSize["Poly"]["X"])(exports["drop-fits"])
  );
exports["head-bound"] = exports["by"](z_jAgda_PWSize["Poly"]["X"])(exports["head-fits"]);

;export default exports;

import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertBounds  from "./jAgda.HilbertBounds.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWSize  from "./jAgda.PWSize.mjs";

const exports = {};

exports["Narrow"] = {};
exports["Narrows"] = {};
exports["Labels"] = {};
exports["arity"] = a => (a[0] == "nilP") ? 0n
  : (a[0] == "consP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["arity"](a[2]))
  : undefined;
exports["Narrow"]["V"] = a => b => ["V",a,b];
exports["Narrow"]["N"] = a => b => ["N",a,b];
exports["Narrow"]["A"] = a => b => c => d => ["A",a,b,c,d];
exports["Narrow"]["O"] = a => b => c => d => ["O",a,b,c,d];
exports["Narrow"]["I"] = a => b => c => d => ["I",a,b,c,d];
exports["Narrow"]["All"] = a => b => c => ["All",a,b,c];
exports["Narrow"]["Any"] = a => b => c => ["Any",a,b,c];
exports["Narrows"]["cons"] = a => b => c => d => ["cons",a,b,c,d];
exports["poly"] = a => (a == 0n) ? z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(z_jAgda_PWSize["Poly"]["X"])
  : (
    b => z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
    z_jAgda_PWSize["Poly"]["times"](
      z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](2n))(z_jAgda_PWSize["Poly"]["X"])
    )(exports["poly"](b))
  )
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["Budget"] = a => b => z_jAgda_PWSize["value"](exports["poly"](a))(b);
exports["unary"] = a => b => c => d => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(d)(
      z_jAgda_PWSize["≤sum-left"](exports["Budget"](a)(b))(null)
  ) );
exports["binary"] = a => b => c => d => e => f => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PWSize["sum-mono"](null)(exports["Budget"](a)(b))(null)( (
        g => h => agdaRTS.uprimIntegerMultiply(g,h)
      )( (
          g => h => agdaRTS.uprimIntegerPlus(g,h)
        )(1n)(b)
      )(
        z_jAgda_PWSize["value"](exports["poly"](a))(b)
    ) )(e)(
      z_jAgda_PW["≤trans"](null)(null)(null)(f)(
        z_jAgda_PWSize["≤sum-left"](exports["Budget"](a)(b))(null)
  ) ) );
exports["pred≤"] = a => b => c => (c[0] == "s≤") ? c[3]
  : undefined;
exports["cap-size"] = a => b => c => d => e => (c == 0n) ? (d[0] == "T") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  : (d[0] == "F") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  : (d[0] == "V") ? (f => g => agdaRTS.primSeq(f,g))(a)(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(d[2])
  )
  : undefined
  : (
    f => (d[0] == "T") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  : (d[0] == "F") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  : (d[0] == "V") ? (g => h => agdaRTS.primSeq(g,h))(a)(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["cap-size"](a)(b)(f)(exports["Narrow"]["V"](null)(d[2]))(z_jAgda_PW["_≤_"]["z≤"](null))
    )(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["≤refl"](exports["Budget"](f)(b))
      )(
        exports["unary"](f)(b)(null)(
          z_jAgda_PW["≤refl"](
            z_jAgda_PWSize["value"](exports["poly"](f))(b)
  ) ) ) ) )
  : (d[0] == "N") ? (a[0] == "negP") ? (e[0] == "s≤") ? exports["unary"](f)(b)(null)(
    exports["cap-size"](a[1])(b)(f)(d[2])(e[3])
  )
  : undefined
  : undefined
  : (d[0] == "A") ? (a[0] == "andP") ? (e[0] == "s≤") ? exports["binary"](f)(b)(null)(null)(
    exports["cap-size"](a[1])(b)(f)(d[3])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-left"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depth"](a[2]))
      )(e[3])
  ) )(
    exports["cap-size"](a[2])(b)(f)(d[4])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-right"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depth"](a[2]))
      )(e[3])
  ) )
  : undefined
  : undefined
  : (d[0] == "O") ? (a[0] == "orP") ? (e[0] == "s≤") ? exports["binary"](f)(b)(null)(null)(
    exports["cap-size"](a[1])(b)(f)(d[3])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-left"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depth"](a[2]))
      )(e[3])
  ) )(
    exports["cap-size"](a[2])(b)(f)(d[4])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-right"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depth"](a[2]))
      )(e[3])
  ) )
  : undefined
  : undefined
  : (d[0] == "I") ? (a[0] == "impP") ? (e[0] == "s≤") ? exports["binary"](f)(b)(null)(null)(
    exports["cap-size"](a[1])(b)(f)(d[3])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-left"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depth"](a[2]))
      )(e[3])
  ) )(
    exports["cap-size"](a[2])(b)(f)(d[4])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-right"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depth"](a[2]))
      )(e[3])
  ) )
  : undefined
  : undefined
  : (d[0] == "All") ? (a[0] == "allP") ? (e[0] == "s≤") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["spine-size"](a[1])(b)(f)(d[3])(e[3])
    )(
      z_jAgda_PWSize["prod-mono"](null)( (
          g => h => agdaRTS.uprimIntegerPlus(g,h)
        )(2n)(b)
      )(null)(exports["Budget"](f)(b))(d[2])(
        z_jAgda_PW["≤refl"](exports["Budget"](f)(b))
  ) ) )
  : undefined
  : undefined
  : (d[0] == "Any") ? (a[0] == "anyP") ? (e[0] == "s≤") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["spine-size"](a[1])(b)(f)(d[3])(e[3])
    )(
      z_jAgda_PWSize["prod-mono"](null)( (
          g => h => agdaRTS.uprimIntegerPlus(g,h)
        )(2n)(b)
      )(null)(exports["Budget"](f)(b))(d[2])(
        z_jAgda_PW["≤refl"](exports["Budget"](f)(b))
  ) ) )
  : undefined
  : undefined
  : undefined
  )( (
      f => g => agdaRTS.uprimIntegerMinus(f,g)
    )(c)(1n)
  );
exports["spine-size"] = a => b => c => d => e => (d[0] == "nil") ? z_jAgda_PW["_≤_"]["z≤"](null)
  : (d[0] == "cons") ? (a[0] == "consP") ? z_jAgda_PWSize["sum-mono"](null)(exports["Budget"](c)(b))(null)( (
      f => g => agdaRTS.uprimIntegerMultiply(f,g)
    )(exports["arity"](a[2]))(
      z_jAgda_PWSize["value"](exports["poly"](c))(b)
  ) )(
    exports["cap-size"](a[1])(b)(c)(d[3])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-left"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depths"](a[2]))
      )(e)
  ) )(
    exports["spine-size"](a[2])(b)(c)(d[4])(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PW["max-right"](z_jAgda_PW["depth"](a[1]))(z_jAgda_PW["depths"](a[2]))
      )(e)
  ) )
  : undefined
  : undefined;
exports["proofMass"] = a => b => c => (c[0] == "hyp") ? z_jAgda_PWSize["mass"](b)
  : (c[0] == "ax") ? z_jAgda_PWSize["mass"](b)
  : (c[0] == "mp") ? (
    d => e => agdaRTS.uprimIntegerPlus(d,e)
  )( (
      d => e => agdaRTS.uprimIntegerPlus(d,e)
    )(z_jAgda_PWSize["mass"](b))(
      exports["proofMass"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
  ) )(
    exports["proofMass"](null)(c[1])(c[4])
  )
  : undefined;
exports["Labels"]["hypL"] = a => b => c => d => ["hypL",a,b,c,d];
exports["Labels"]["ax"] = a => b => c => d => ["ax",a,b,c,d];
exports["Labels"]["mp"] = a => b => c => d => e => f => g => ["mp",a,b,c,d,e,f,g];
exports["last-label"] = a => b => c => d => e => (e[0] == "hypL") ? (f => g => agdaRTS.primSeq(f,g))(d)(e[4])
  : (e[0] == "ax") ? (f => g => agdaRTS.primSeq(f,g))(d)(e[4])
  : (e[0] == "mp") ? (d[0] == "mp") ? (f => (f[0] == "I") ? f[4]: undefined)(
    exports["last-label"](null)(null)(null)(d[3])(e[6])
  )
  : undefined
  : undefined;
exports["proof-bound"] = a => b => c => d => e => f => g => (f[0] == "H") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    (g[0] == "hypL") ? z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["cap-size"](b)(c)(d)(g[4])(f[3])
    )(
      z_jAgda_PWSize["≤sum-left"](exports["Budget"](d)(c))(null)
    )
    : undefined
  )
  : (f[0] == "A") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    (g[0] == "ax") ? z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["cap-size"](b)(c)(d)(g[4])(f[3])
    )(
      z_jAgda_PWSize["≤sum-left"](exports["Budget"](d)(c))(null)
    )
    : undefined
  )
  : (f[0] == "M") ? (e[0] == "mp") ? (g[0] == "mp") ? z_jAgda_PWSize["sum-mono"](null)(exports["Budget"](d)(c))(null)( (
      h => i => agdaRTS.uprimIntegerPlus(h,i)
    )( (
        h => i => agdaRTS.uprimIntegerMultiply(h,i)
      )(
        z_jAgda_HilbertBounds["lines"](null)(null)(e[3])
      )(
        z_jAgda_PWSize["value"](exports["poly"](d))(c)
    ) )( (
        h => i => agdaRTS.uprimIntegerMultiply(h,i)
      )(
        z_jAgda_HilbertBounds["lines"](null)(null)(e[4])
      )(
        z_jAgda_PWSize["value"](exports["poly"](d))(c)
  ) ) )(
    exports["cap-size"](b)(c)(d)(
      exports["last-label"](null)(null)(null)(
        z_jAgda_Hilbert["_⊢_"]["mp"](e[1])(null)(e[3])(e[4])
      )(
        exports["Labels"]["mp"](null)(null)(null)(null)(null)(g[6])(g[7])
    ) )(
      z_jAgda_HilbertBounds["conclusion-depth"](null)(null)(b)(
        z_jAgda_Hilbert["_⊢_"]["mp"](e[1])(null)(e[3])(e[4])
      )(
        z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(f[5])(f[6])
  ) ) )(
    z_jAgda_PWSize["sum-mono"](null)( (
        h => i => agdaRTS.uprimIntegerMultiply(h,i)
      )(
        z_jAgda_HilbertBounds["lines"](null)(null)(e[3])
      )(exports["Budget"](d)(c))
    )(null)( (
        h => i => agdaRTS.uprimIntegerMultiply(h,i)
      )(
        z_jAgda_HilbertBounds["lines"](null)(null)(e[4])
      )(
        z_jAgda_PWSize["value"](exports["poly"](d))(c)
    ) )(
      exports["proof-bound"](null)(z_jAgda_PW["Prop"]["impP"](e[1])(b))(c)(d)(e[3])(f[5])(g[6])
    )(
      exports["proof-bound"](null)(e[1])(c)(d)(e[4])(f[6])(g[7])
  ) )
  : undefined
  : undefined
  : undefined;
exports["narrow-mono"] = a => b => c => d => e => (e[0] == "T") ? e
  : (e[0] == "F") ? e
  : (e[0] == "V") ? (f => g => agdaRTS.primSeq(f,g))(c)(
    exports["Narrow"]["V"](null)(
      z_jAgda_PW["≤trans"](null)(null)(null)(e[2])(d)
  ) )
  : (e[0] == "N") ? (c[0] == "negP") ? exports["Narrow"]["N"](null)(
    exports["narrow-mono"](a)(b)(c[1])(d)(e[2])
  )
  : undefined
  : (e[0] == "A") ? (c[0] == "andP") ? exports["Narrow"]["A"](null)(null)(
    exports["narrow-mono"](a)(b)(c[1])(d)(e[3])
  )(
    exports["narrow-mono"](a)(b)(c[2])(d)(e[4])
  )
  : undefined
  : (e[0] == "O") ? (c[0] == "orP") ? exports["Narrow"]["O"](null)(null)(
    exports["narrow-mono"](a)(b)(c[1])(d)(e[3])
  )(
    exports["narrow-mono"](a)(b)(c[2])(d)(e[4])
  )
  : undefined
  : (e[0] == "I") ? (c[0] == "impP") ? exports["Narrow"]["I"](null)(null)(
    exports["narrow-mono"](a)(b)(c[1])(d)(e[3])
  )(
    exports["narrow-mono"](a)(b)(c[2])(d)(e[4])
  )
  : undefined
  : (e[0] == "All") ? (c[0] == "allP") ? exports["Narrow"]["All"](null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(e[2])(d)
  )(
    exports["narrows-mono"](a)(b)(c[1])(d)(e[3])
  )
  : undefined
  : (e[0] == "Any") ? (c[0] == "anyP") ? exports["Narrow"]["Any"](null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(e[2])(d)
  )(
    exports["narrows-mono"](a)(b)(c[1])(d)(e[3])
  )
  : undefined
  : undefined;
exports["narrows-mono"] = a => b => c => d => e => (e[0] == "nil") ? e
  : (e[0] == "cons") ? (c[0] == "consP") ? exports["Narrows"]["cons"](null)(null)(
    exports["narrow-mono"](a)(b)(c[1])(d)(e[3])
  )(
    exports["narrows-mono"](a)(b)(c[2])(d)(e[4])
  )
  : undefined
  : undefined;
exports["labels-mono"] = a => b => c => d => e => f => g => (g[0] == "hypL") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    exports["Labels"]["hypL"](null)(null)(null)(
      exports["narrow-mono"](a)(b)(d)(f)(g[4])
  ) )
  : (g[0] == "ax") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    exports["Labels"]["ax"](null)(null)(null)(
      exports["narrow-mono"](a)(b)(d)(f)(g[4])
  ) )
  : (g[0] == "mp") ? (e[0] == "mp") ? exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["labels-mono"](a)(b)(null)(z_jAgda_Hilbert["_⇒_"](e[1])(d))(e[3])(f)(g[6])
  )(
    exports["labels-mono"](a)(b)(null)(e[1])(e[4])(f)(g[7])
  )
  : undefined
  : undefined;
exports["K-narrow"] = a => b => c => d => e => exports["Narrow"]["I"](null)(null)(d)(
    exports["Narrow"]["I"](null)(null)(e)(d)
  );
exports["S-narrow"] = a => b => c => d => e => f => g => exports["Narrow"]["I"](null)(null)(
    exports["Narrow"]["I"](null)(null)(e)(
      exports["Narrow"]["I"](null)(null)(f)(g)
  ) )(
    exports["Narrow"]["I"](null)(null)(
      exports["Narrow"]["I"](null)(null)(e)(f)
    )(
      exports["Narrow"]["I"](null)(null)(e)(g)
  ) );
exports["id-labels"] = a => b => c => d => exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["Labels"]["mp"](null)(null)(null)(null)(null)(
      exports["Labels"]["ax"](null)(null)(null)(
        exports["S-narrow"](null)(null)(null)(null)(d)(
          exports["Narrow"]["I"](null)(null)(d)(d)
        )(d)
    ) )(
      exports["Labels"]["ax"](null)(null)(null)(
        exports["K-narrow"](null)(null)(null)(d)(
          exports["Narrow"]["I"](null)(null)(d)(d)
  ) ) ) )(
    exports["Labels"]["ax"](null)(null)(null)(
      exports["K-narrow"](null)(null)(null)(d)(d)
  ) );
exports["deduct-labels"] = a => b => c => d => e => f => g => (e[0] == "hyp") ? (e[2][0] == "here") ? (h => i => agdaRTS.primSeq(h,i))(g)(
    exports["id-labels"](null)(null)(null)(f)
  )
  : (e[2][0] == "there") ? (g[0] == "hypL") ? exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["Labels"]["ax"](null)(null)(null)(
      exports["K-narrow"](null)(null)(null)(g[4])(f)
  ) )(
    exports["Labels"]["hypL"](null)(null)(null)(g[4])
  )
  : undefined
  : undefined
  : (e[0] == "ax") ? (g[0] == "ax") ? exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["Labels"]["ax"](null)(null)(null)(
      exports["K-narrow"](null)(null)(null)(g[4])(f)
  ) )(
    exports["Labels"]["ax"](null)(null)(null)(g[4])
  )
  : undefined
  : (e[0] == "mp") ? (g[0] == "mp") ? exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["Labels"]["mp"](null)(null)(null)(null)(null)(
      exports["Labels"]["ax"](null)(null)(null)(
        exports["S-narrow"](null)(null)(null)(null)(f)(
          exports["last-label"](null)(null)(null)(e[4])(g[7])
        )(
          exports["last-label"](null)(null)(null)(
            z_jAgda_Hilbert["_⊢_"]["mp"](e[1])(null)(e[3])(e[4])
          )(
            exports["Labels"]["mp"](null)(null)(null)(null)(null)(g[6])(g[7])
    ) ) ) )(
      exports["deduct-labels"](null)(null)(null)(null)(e[3])(f)(g[6])
  ) )(
    exports["deduct-labels"](null)(null)(null)(null)(e[4])(f)(g[7])
  )
  : undefined
  : undefined;
exports["weaken-labels"] = a => b => c => d => e => f => g => (g[0] == "hypL") ? (h => i => agdaRTS.primSeq(h,i))(f)(
    exports["Labels"]["hypL"](null)(null)(null)(g[4])
  )
  : (g[0] == "ax") ? (h => i => agdaRTS.primSeq(h,i))(f)(
    exports["Labels"]["ax"](null)(null)(null)(g[4])
  )
  : (g[0] == "mp") ? (f[0] == "mp") ? exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["weaken-labels"](null)(null)(null)(null)(null)(f[3])(g[6])
  )(
    exports["weaken-labels"](null)(null)(null)(null)(null)(f[4])(g[7])
  )
  : undefined
  : undefined;
exports["chain-labels"] = a => b => c => d => e => f => g => h => (f == 0n) ? g
  : (
    i => exports["Labels"]["mp"](null)(null)(null)(null)(null)(h(i)(z_jAgda_PW["≤refl"](f)))(
    exports["chain-labels"](null)(null)(null)(null)(null)(i)(g)(j => k => h(j)(k))
  )
  )( (
      i => j => agdaRTS.uprimIntegerMinus(i,j)
    )(f)(1n)
  );
exports["range-labels"] = a => b => c => d => e => (b == 0n) ? exports["Narrows"]["nil"]
  : (
    f => exports["Narrows"]["cons"](null)(null)(e(z_jAgda_Hilbert["Fin"]["fz"](null)))(
    exports["range-labels"](null)(f)(null)(null)(
        g => e(z_jAgda_Hilbert["Fin"]["fs"](null)(g))
  ) )
  )( (
      f => g => agdaRTS.uprimIntegerMinus(f,g)
    )(b)(1n)
  );
exports["flat-label"] = a => b => c => d => e => f => exports["Narrow"]["All"](null)(e)(
    exports["range-labels"](null)(b)(null)(null)(f)
  );
exports[
"_NameId 660 (ModuleNameHash 1840336579530529087)"
] = {};
exports[
"_NameId 660 (ModuleNameHash 1840336579530529087)"
]["ar"] = a => b => c => d => e => f => e;
exports["collect-labels"] = a => b => c => d => e => f => g => h => (c == 0n) ? exports["Labels"]["ax"](null)(null)(null)(
    exports["Narrow"]["All"](null)(z_jAgda_PW["_≤_"]["z≤"](null))(exports["Narrows"]["nil"])
  )
  : (
    i => exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["Labels"]["mp"](null)(null)(null)(null)(null)(
      exports["Labels"]["ax"](null)(null)(null)(
        exports["Narrow"]["I"](null)(null)(
          exports["last-label"](null)(null)(null)(f(z_jAgda_Hilbert["Fin"]["fz"](null)))(h(z_jAgda_Hilbert["Fin"]["fz"](null)))
        )(
          exports["Narrow"]["I"](null)(null)(
            exports[
            "_NameId 710 (ModuleNameHash 1840336579530529087)"
            ]["small"](null)(null)(i)(null)(null)(f)(g)(h)
          )(
            exports[
            "_NameId 710 (ModuleNameHash 1840336579530529087)"
            ]["large"](null)(null)(i)(null)(null)(f)(g)(h)
    ) ) ) )(h(z_jAgda_Hilbert["Fin"]["fz"](null)))
  )(
    exports["collect-labels"](null)(null)(i)(null)(null)(
        j => f(z_jAgda_Hilbert["Fin"]["fs"](null)(j))
    )(
      z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["≤refl"](i))(g)
    )(
        j => h(z_jAgda_Hilbert["Fin"]["fs"](null)(j))
  ) )
  )( (
      i => j => agdaRTS.uprimIntegerMinus(i,j)
    )(c)(1n)
  );
exports[
"_NameId 710 (ModuleNameHash 1840336579530529087)"
] = {};
exports[
"_NameId 710 (ModuleNameHash 1840336579530529087)"
]["large"] = a => b => c => d => e => f => g => h => exports["flat-label"](null)( (
      i => j => agdaRTS.uprimIntegerPlus(i,j)
    )(1n)(c)
  )(null)(null)(g)(
      i => exports["last-label"](null)(null)(null)(f(i))(h(i))
  );
exports[
"_NameId 710 (ModuleNameHash 1840336579530529087)"
]["small"] = a => b => c => d => e => f => g => h => exports["flat-label"](null)(c)(null)(null)(
    z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["≤refl"](c))(g)
  )(
      i => exports["last-label"](null)(null)(null)(
      f(z_jAgda_Hilbert["Fin"]["fs"](null)(i))
    )(
      h(z_jAgda_Hilbert["Fin"]["fs"](null)(i))
  ) );
exports["project-labels"] = a => b => c => d => e => f => g => h => i => j => (
    k => (f[0] == "fz") ? exports["Labels"]["mp"](null)(null)(null)(null)(null)(
    exports["Labels"]["ax"](null)(null)(null)(
      exports["Narrow"]["I"](null)(null)(
        exports["last-label"](null)(null)(null)(g)(j)
      )(i(z_jAgda_Hilbert["Fin"]["fz"](null)))
  ) )(j)
  : (f[0] == "fs") ? exports["project-labels"](null)(null)(k)( (
      l => m => agdaRTS.uprimIntegerPlus(l,m)
    )(1n)(d)
  )(e)(f[2])(
    z_jAgda_Hilbert["_⊢_"]["mp"](
      z_jAgda_PW["Prop"]["allP"](
        z_jAgda_PW["Props"]["consP"](e(d))(
          z_jAgda_PW["build"](k)( (
              l => m => agdaRTS.uprimIntegerPlus(l,m)
            )(1n)(d)
          )(e)
    ) ) )(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
        z_jAgda_Hilbert["Ax"]["tail-and"](null)(null)
    ) )(g)
  )(
    exports[
    "_NameId 770 (ModuleNameHash 1840336579530529087)"
    ]["smaller"](null)(null)(k)(null)(null)(null)(null)(h)(null)(null)
  )(
      l => i(z_jAgda_Hilbert["Fin"]["fs"](null)(l))
  )(
    exports["Labels"]["mp"](null)(null)(null)(null)(null)(
      exports["Labels"]["ax"](null)(null)(null)(
        exports["Narrow"]["I"](null)(null)(
          exports["last-label"](null)(null)(null)(g)(j)
        )(
          exports["flat-label"](null)(k)(null)(null)(
            exports[
            "_NameId 770 (ModuleNameHash 1840336579530529087)"
            ]["smaller"](null)(null)(k)(null)(null)(null)(null)(h)(null)(null)
          )(
              l => i(z_jAgda_Hilbert["Fin"]["fs"](null)(l))
    ) ) ) )(j)
  )
  : undefined
  )( (
      k => l => agdaRTS.uprimIntegerMinus(k,l)
    )(c)(1n)
  );
exports[
"_NameId 770 (ModuleNameHash 1840336579530529087)"
] = {};
exports[
"_NameId 770 (ModuleNameHash 1840336579530529087)"
]["smaller"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["≤refl"](c))(h);
exports["positive"] = a => (b => c => agdaRTS.primSeq(b,c))(a)(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  );
exports["arity-masses"] = a => (a[0] == "nilP") ? z_jAgda_PW["_≤_"]["z≤"](null)
  : (a[0] == "consP") ? z_jAgda_PWSize["sum-mono"](null)(z_jAgda_PWSize["mass"](a[1]))(null)(z_jAgda_PWSize["masses"](a[2]))(exports["positive"](a[1]))(exports["arity-masses"](a[2]))
  : undefined;
exports["own-mass"] = a => (a[0] == "yesP") ? exports["Narrow"]["T"]
  : (a[0] == "noP") ? exports["Narrow"]["F"]
  : (a[0] == "atomP") ? exports["Narrow"]["V"](null)(z_jAgda_PW["≤refl"](a[1]))
  : (a[0] == "negP") ? exports["Narrow"]["N"](null)(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a))(a[1])(
      z_jAgda_PW["≤refl"](z_jAgda_PWSize["mass"](a[1]))
    )(exports["own-mass"](a[1]))
  )
  : (a[0] == "andP") ? exports["Narrow"]["A"](null)(null)(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a))(a[1])(
      z_jAgda_PWSize["≤sum-left"](z_jAgda_PWSize["mass"](a[1]))(null)
    )(exports["own-mass"](a[1]))
  )(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[2]))(z_jAgda_PWSize["mass"](a))(a[2])(
      z_jAgda_PWSize["≤sum-right"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a[2]))
    )(exports["own-mass"](a[2]))
  )
  : (a[0] == "orP") ? exports["Narrow"]["O"](null)(null)(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a))(a[1])(
      z_jAgda_PWSize["≤sum-left"](z_jAgda_PWSize["mass"](a[1]))(null)
    )(exports["own-mass"](a[1]))
  )(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[2]))(z_jAgda_PWSize["mass"](a))(a[2])(
      z_jAgda_PWSize["≤sum-right"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a[2]))
    )(exports["own-mass"](a[2]))
  )
  : (a[0] == "impP") ? exports["Narrow"]["I"](null)(null)(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a))(a[1])(
      z_jAgda_PWSize["≤sum-left"](z_jAgda_PWSize["mass"](a[1]))(null)
    )(exports["own-mass"](a[1]))
  )(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[2]))(z_jAgda_PWSize["mass"](a))(a[2])(
      z_jAgda_PWSize["≤sum-right"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["mass"](a[2]))
    )(exports["own-mass"](a[2]))
  )
  : (a[0] == "allP") ? exports["Narrow"]["All"](null)(exports["arity-masses"](a[1]))(
    exports["narrows-mono"](z_jAgda_PWSize["masses"](a[1]))(z_jAgda_PWSize["mass"](a))(a[1])(
      z_jAgda_PW["≤refl"](z_jAgda_PWSize["masses"](a[1]))
    )(exports["own-masses"](a[1]))
  )
  : (a[0] == "anyP") ? exports["Narrow"]["Any"](null)(exports["arity-masses"](a[1]))(
    exports["narrows-mono"](z_jAgda_PWSize["masses"](a[1]))(z_jAgda_PWSize["mass"](a))(a[1])(
      z_jAgda_PW["≤refl"](z_jAgda_PWSize["masses"](a[1]))
    )(exports["own-masses"](a[1]))
  )
  : undefined;
exports["own-masses"] = a => (a[0] == "nilP") ? exports["Narrows"]["nil"]
  : (a[0] == "consP") ? exports["Narrows"]["cons"](null)(null)(
    exports["narrow-mono"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["masses"](a))(a[1])(
      z_jAgda_PWSize["≤sum-left"](z_jAgda_PWSize["mass"](a[1]))(null)
    )(exports["own-mass"](a[1]))
  )(
    exports["narrows-mono"](z_jAgda_PWSize["masses"](a[2]))(z_jAgda_PWSize["masses"](a))(a[2])(
      z_jAgda_PWSize["≤sum-right"](z_jAgda_PWSize["mass"](a[1]))(z_jAgda_PWSize["masses"](a[2]))
    )(exports["own-masses"](a[2]))
  )
  : undefined;
exports["narrow-from-mass"] = a => b => c => exports["narrow-mono"](z_jAgda_PWSize["mass"](b))(a)(b)(c)(exports["own-mass"](b));
exports["Narrow"]["T"] = ["T"];
exports["Narrow"]["F"] = ["F"];
exports["Narrows"]["nil"] = ["nil"];

;export default exports;

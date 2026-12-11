import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWSize  from "./jAgda.PWSize.mjs";

const exports = {};

exports["Fits"] = {};
exports["lines"] = a => b => c => (c[0] == "hyp") ? 1n
  : (c[0] == "ax") ? 1n
  : (c[0] == "mp") ? (
    d => e => agdaRTS.uprimIntegerPlus(d,e)
  )( (
      d => e => agdaRTS.uprimIntegerPlus(d,e)
    )(1n)(exports["lines"](null)(null)(c[3]))
  )(exports["lines"](null)(null)(c[4]))
  : undefined;
exports["five"] = a => (a == 0n) ? 0n
  : (
    b => (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(5n)(exports["five"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["deduction-lines"] = a => b => c => d => (d[0] == "hyp") ? (d[2][0] == "here") ? z_jAgda_PW["≤refl"](
    exports["lines"](null)(null)(
      z_jAgda_Hilbert["deduct"](null)(b)(b)(
        z_jAgda_Hilbert["_⊢_"]["hyp"](null)(z_jAgda_Hilbert["_∈_"]["here"](null))
  ) ) )
  : (d[2][0] == "there") ? z_jAgda_PW["≤refl"](
    exports["lines"](null)(null)(
      z_jAgda_Hilbert["deduct"](null)(b)(c)(
        z_jAgda_Hilbert["_⊢_"]["hyp"](null)(
          z_jAgda_Hilbert["_∈_"]["there"](null)(null)(d[2][3])
  ) ) ) )
  : undefined
  : (d[0] == "ax") ? z_jAgda_PW["≤refl"](
    exports["lines"](null)(null)(
      z_jAgda_Hilbert["deduct"](null)(b)(c)(
        z_jAgda_Hilbert["_⊢_"]["ax"](null)(d[2])
  ) ) )
  : (d[0] == "mp") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWSize["sum-mono"](null)(
          exports["five"](exports["lines"](null)(null)(d[3]))
        )(null)(
          exports["five"](exports["lines"](null)(null)(d[4]))
        )(
          exports["deduction-lines"](null)(b)(z_jAgda_Hilbert["_⇒_"](d[1])(c))(d[3])
        )(
          exports["deduction-lines"](null)(b)(d[1])(d[4])
  ) ) ) )
  : undefined;
exports["chain-lines"] = a => b => c => d => e => f => g => (e == 0n) ? z_jAgda_PW["≤refl"](
    exports["lines"](null)(null)(
      z_jAgda_Hilbert["chain"](null)(b)(c)(d)(0n)
  ) )
  : (
    h => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PWSize["sum-mono"](null)(f)(null)( (
        i => j => agdaRTS.uprimIntegerPlus(i,j)
      )(exports["lines"](null)(null)(c))( (
          i => j => agdaRTS.uprimIntegerMultiply(i,j)
        )(h)( (
            i => j => agdaRTS.uprimIntegerPlus(i,j)
          )(1n)(f)
    ) ) )(g(h)(z_jAgda_PW["≤refl"](e)))(
      exports["chain-lines"](null)(b)(c)(d)(h)(f)(i => j => g(i)(j))
  ) )
  )( (
      h => i => agdaRTS.uprimIntegerMinus(h,i)
    )(e)(1n)
  );
exports["Fits"]["H"] = a => b => c => ["H",a,b,c];
exports["Fits"]["A"] = a => b => c => ["A",a,b,c];
exports["Fits"]["M"] = a => b => c => d => e => f => ["M",a,b,c,d,e,f];
exports["conclusion-depth"] = a => b => c => d => e => (e[0] == "H") ? (f => g => agdaRTS.primSeq(f,g))(d)(e[3])
  : (e[0] == "A") ? (f => g => agdaRTS.primSeq(f,g))(d)(e[3])
  : (e[0] == "M") ? (d[0] == "mp") ? z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_PW["max-right"](z_jAgda_PW["depth"](d[1]))(z_jAgda_PW["depth"](c))
  )(
    exports["conclusion-depth"](null)(null)(z_jAgda_PW["Prop"]["impP"](d[1])(c))(d[3])(e[5])
  )
  : undefined
  : undefined;
exports["fit-mono"] = a => b => c => d => e => f => g => (g[0] == "H") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    exports["Fits"]["H"](null)(null)(
      z_jAgda_PW["≤trans"](null)(null)(null)(g[3])(f)
  ) )
  : (g[0] == "A") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    exports["Fits"]["A"](null)(null)(
      z_jAgda_PW["≤trans"](null)(null)(null)(g[3])(f)
  ) )
  : (g[0] == "M") ? (e[0] == "mp") ? exports["Fits"]["M"](null)(null)(null)(null)(
    exports["fit-mono"](null)(null)(null)(null)(e[3])(f)(g[5])
  )(
    exports["fit-mono"](null)(null)(null)(null)(e[4])(f)(g[6])
  )
  : undefined
  : undefined;
exports["arr-depth"] = a => b => c => d => e => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["max-bound"](null)(null)(null)(d)(e)
  );
exports["K-depth"] = a => b => c => d => e => exports["arr-depth"](null)(null)(null)(d)(
    exports["arr-depth"](null)(null)(null)(e)(d)
  );
exports["S-depth"] = a => b => c => d => e => f => g => exports["arr-depth"](null)(null)(null)(
    exports["arr-depth"](null)(null)(null)(e)(
      exports["arr-depth"](null)(null)(null)(f)(g)
  ) )(
    exports["arr-depth"](null)(null)(null)(
      exports["arr-depth"](null)(null)(null)(e)(f)
    )(
      exports["arr-depth"](null)(null)(null)(e)(g)
  ) );
exports["identity-depth"] = a => b => c => d => exports["Fits"]["M"](null)(null)(null)(null)(
    exports["Fits"]["M"](null)(null)(null)(null)(
      exports["Fits"]["A"](null)(null)(
        exports["S-depth"](null)(null)(null)(null)(d)(
          exports["arr-depth"](null)(null)(null)(d)(d)
        )(d)
    ) )(
      exports["Fits"]["A"](null)(null)(
        exports["K-depth"](null)(null)(null)(d)(
          exports["arr-depth"](null)(null)(null)(d)(d)
  ) ) ) )(
    exports["Fits"]["A"](null)(null)(
      exports["K-depth"](null)(null)(null)(d)(d)
  ) );
exports["deduction-depth"] = a => b => c => d => e => f => g => (e[0] == "hyp") ? (e[2][0] == "here") ? (h => i => agdaRTS.primSeq(h,i))(g)(
    exports["identity-depth"](null)(null)(null)(f)
  )
  : (e[2][0] == "there") ? (g[0] == "H") ? exports["Fits"]["M"](null)(null)(null)(null)(
    exports["Fits"]["A"](null)(null)(
      exports["K-depth"](null)(null)(null)(g[3])(f)
  ) )(
    exports["Fits"]["H"](null)(null)(g[3])
  )
  : undefined
  : undefined
  : (e[0] == "ax") ? (g[0] == "A") ? exports["Fits"]["M"](null)(null)(null)(null)(
    exports["Fits"]["A"](null)(null)(
      exports["K-depth"](null)(null)(null)(g[3])(f)
  ) )(
    exports["Fits"]["A"](null)(null)(g[3])
  )
  : undefined
  : (e[0] == "mp") ? (g[0] == "M") ? exports["Fits"]["M"](null)(null)(null)(null)(
    exports["Fits"]["M"](null)(null)(null)(null)(
      exports["Fits"]["A"](null)(null)(
        exports["S-depth"](null)(null)(null)(null)(f)(
          exports["conclusion-depth"](null)(null)(e[1])(e[4])(g[6])
        )(
          exports["conclusion-depth"](null)(null)(c)(
            z_jAgda_Hilbert["_⊢_"]["mp"](e[1])(null)(e[3])(e[4])
          )(
            exports["Fits"]["M"](null)(null)(null)(null)(g[5])(g[6])
    ) ) ) )(
      exports["deduction-depth"](null)(null)(z_jAgda_Hilbert["_⇒_"](e[1])(c))(null)(e[3])(f)(g[5])
  ) )(
    exports["deduction-depth"](null)(null)(e[1])(null)(e[4])(f)(g[6])
  )
  : undefined
  : undefined;
exports["weaken-depth"] = a => b => c => d => e => f => g => (g[0] == "H") ? (h => i => agdaRTS.primSeq(h,i))(f)(
    exports["Fits"]["H"](null)(null)(g[3])
  )
  : (g[0] == "A") ? (h => i => agdaRTS.primSeq(h,i))(f)(
    exports["Fits"]["A"](null)(null)(g[3])
  )
  : (g[0] == "M") ? (f[0] == "mp") ? exports["Fits"]["M"](null)(null)(null)(null)(
    exports["weaken-depth"](null)(null)(null)(null)(null)(f[3])(g[5])
  )(
    exports["weaken-depth"](null)(null)(null)(null)(null)(f[4])(g[6])
  )
  : undefined
  : undefined;
exports["chain-depth"] = a => b => c => d => e => f => g => h => (f == 0n) ? g
  : (
    i => exports["Fits"]["M"](null)(null)(null)(null)(h(i)(z_jAgda_PW["≤refl"](f)))(
    exports["chain-depth"](null)(null)(null)(null)(null)(i)(g)(j => k => h(j)(k))
  )
  )( (
      i => j => agdaRTS.uprimIntegerMinus(i,j)
    )(f)(1n)
  );
exports["collect-depth"] = a => b => c => d => e => f => g => h => (c == 0n) ? exports["Fits"]["A"](null)(null)(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  )
  : (
    i => exports["Fits"]["M"](null)(null)(null)(null)(
    exports["Fits"]["M"](null)(null)(null)(null)(
      exports["Fits"]["A"](null)(null)(
        exports[
        "_NameId 472 (ModuleNameHash 7815122864743020213)"
        ]["schema"](null)(null)(i)(d)(null)(null)(g)(null)
    ) )(
      exports["fit-mono"](null)(null)(null)(null)(f(z_jAgda_Hilbert["Fin"]["fz"](null)))(z_jAgda_PW["≤refl"](b))(h(z_jAgda_Hilbert["Fin"]["fz"](null)))
  ) )(
    exports["collect-depth"](null)(b)(i)( (
        j => k => agdaRTS.uprimIntegerPlus(j,k)
      )(1n)(d)
    )(null)(
        j => f(z_jAgda_Hilbert["Fin"]["fs"](null)(j))
    )(g)(
        j => h(z_jAgda_Hilbert["Fin"]["fs"](null)(j))
  ) )
  )( (
      i => j => agdaRTS.uprimIntegerMinus(i,j)
    )(c)(1n)
  );
exports[
"_NameId 472 (ModuleNameHash 7815122864743020213)"
] = {};
exports[
"_NameId 472 (ModuleNameHash 7815122864743020213)"
]["small"] = a => b => c => d => e => f => g => h => z_jAgda_PW["Prop"]["allP"](
    z_jAgda_PW["build"](c)( (
        i => j => agdaRTS.uprimIntegerPlus(i,j)
      )(1n)(d)
    )(e)
  );
exports[
"_NameId 472 (ModuleNameHash 7815122864743020213)"
]["big"] = a => b => c => d => e => f => g => h => z_jAgda_PW["Prop"]["allP"](
    z_jAgda_PW["build"]( (
        i => j => agdaRTS.uprimIntegerPlus(i,j)
      )(1n)(c)
    )(d)(e)
  );
exports[
"_NameId 472 (ModuleNameHash 7815122864743020213)"
]["schema"] = a => b => c => d => e => f => g => h => exports["arr-depth"](null)(null)(null)(g(d))(
    exports["arr-depth"](null)(null)(null)(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PW["depth-range"](c)( (
            i => j => agdaRTS.uprimIntegerPlus(i,j)
          )(1n)(d)
        )(null)(null)(g)
    ) )(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PW["depth-range"]( (
            i => j => agdaRTS.uprimIntegerPlus(i,j)
          )(1n)(c)
        )(d)(null)(null)(g)
  ) ) );
exports["project-depth"] = a => b => c => d => e => f => g => h => i => (
    j => (f[0] == "fz") ? exports["Fits"]["M"](null)(null)(null)(null)(
    exports["Fits"]["A"](null)(null)(
      exports["arr-depth"](null)(null)(null)(
        z_jAgda_PW["_≤_"]["s≤"](null)(null)(
          z_jAgda_PW["depth-range"](c)(d)(null)(null)(h)
      ) )(h(d))
  ) )(i)
  : (f[0] == "fs") ? exports["project-depth"](null)(null)(j)( (
      k => l => agdaRTS.uprimIntegerPlus(k,l)
    )(1n)(d)
  )(null)(f[2])(null)(h)(
    exports["Fits"]["M"](null)(null)(null)(null)(
      exports["Fits"]["A"](null)(null)(
        exports["arr-depth"](null)(null)(null)(
          z_jAgda_PW["_≤_"]["s≤"](null)(null)(
            z_jAgda_PW["depth-range"](c)(d)(null)(null)(h)
        ) )(
          z_jAgda_PW["_≤_"]["s≤"](null)(null)(
            z_jAgda_PW["depth-range"](j)( (
                k => l => agdaRTS.uprimIntegerPlus(k,l)
              )(1n)(d)
            )(null)(null)(h)
    ) ) ) )(i)
  )
  : undefined
  )( (
      j => k => agdaRTS.uprimIntegerMinus(j,k)
    )(c)(1n)
  );
exports["collect-lines"] = a => b => c => d => e => f => g => (b == 0n) ? z_jAgda_PW["≤refl"](
    exports["lines"](null)(null)(
      z_jAgda_Hilbert["collect"](null)(0n)(c)(d)(e)
  ) )
  : (
    h => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWSize["sum-mono"](null)(f)(null)( (
            i => j => agdaRTS.uprimIntegerPlus(i,j)
          )(1n)( (
              i => j => agdaRTS.uprimIntegerMultiply(i,j)
            )(h)( (
                i => j => agdaRTS.uprimIntegerPlus(i,j)
              )(3n)(f)
        ) ) )(g(z_jAgda_Hilbert["Fin"]["fz"](null)))(
          exports["collect-lines"](null)(h)( (
              i => j => agdaRTS.uprimIntegerPlus(i,j)
            )(1n)(c)
          )(d)(
              i => e(z_jAgda_Hilbert["Fin"]["fs"](null)(i))
          )(f)(
              i => g(z_jAgda_Hilbert["Fin"]["fs"](null)(i))
  ) ) ) ) )
  )( (
      h => i => agdaRTS.uprimIntegerMinus(h,i)
    )(b)(1n)
  );
exports["project-lines"] = a => b => c => d => e => f => (
    g => (e[0] == "fz") ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(
      z_jAgda_PWSize["≤sum-right"]( (
          h => i => agdaRTS.uprimIntegerMultiply(h,i)
        )(g)(2n)
      )(exports["lines"](null)(null)(f))
  ) )
  : (e[0] == "fs") ? exports["project-lines"](null)(g)( (
      h => i => agdaRTS.uprimIntegerPlus(h,i)
    )(1n)(c)
  )(d)(e[2])(
    z_jAgda_Hilbert["_⊢_"]["mp"](
      z_jAgda_PW["Prop"]["allP"](
        z_jAgda_PW["Props"]["consP"](d(c))(
          z_jAgda_PW["build"](g)( (
              h => i => agdaRTS.uprimIntegerPlus(h,i)
            )(1n)(c)
          )(d)
    ) ) )(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
        z_jAgda_Hilbert["Ax"]["tail-and"](null)(null)
    ) )(f)
  )
  : undefined
  )( (
      g => h => agdaRTS.uprimIntegerMinus(g,h)
    )(b)(1n)
);
;export default exports;

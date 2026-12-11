import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Unit  from "./jAgda.Agda.Builtin.Unit.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookCorrect  from "./jAgda.CookCorrect.mjs";

const exports = {};

exports["Empty"] = {};
exports["_<_"] = {};
exports["WF"] = {};
exports["At"] = {};
exports["Ext"] = {};
exports["absurd"] = a => b => undefined;
exports["Pair"] = {};
exports["Pair"]["one"] = a => (a[0] == "pair") ? a[1]
  : undefined;
exports["Pair"]["two"] = a => (a[0] == "pair") ? a[2]
  : undefined;
exports["pair"] = a => b => ["pair",a,b];
exports["_<_"]["zero<"] = a => ["zero<",a];
exports["_<_"]["next"] = a => b => c => ["next",a,b,c];
exports["grow"] = a => b => c => c;
exports["last<"] = a => (a == 0n) ? exports["_<_"]["zero<"](null)
  : (
    b => exports["_<_"]["next"](null)(null)(exports["last<"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["and-true"] = a => b => c => (d => e => agdaRTS.primSeq(d,e))(a)(exports["pair"](null)(c));
exports["scoped-grow"] = a => b => c => (a[0] == "constant") ? null
  : (a[0] == "input") ? null
  : (a[0] == "inv") ? c
  : (a[0] == "andG") ? c
  : (a[0] == "orG") ? c
  : (a[0] == "xorG") ? c
  : undefined;
exports["WF"]["push"] = a => b => c => d => ["push",a,b,c,d];
exports["At"]["atHead"] = a => ["atHead",a];
exports["At"]["beyond"] = a => b => c => d => ["beyond",a,b,c,d];
exports["at-small"] = a => b => c => d => (d[0] == "atHead") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (e,f) => exports["last<"](z_jAgda_Cook["len"](null)(f))
  } )
  : (d[0] == "beyond") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (e,f) => exports["at-small"](null)(null)(f)(d[4])
  } )
  : undefined;
exports["at-scoped"] = a => b => c => d => e => (d[0] == "push") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (f,g) => (e[0] == "atHead") ? exports["scoped-grow"](a)(null)(d[4])
      : (e[0] == "beyond") ? exports["scoped-grow"](a)(null)(
        exports["at-scoped"](a)(null)(g)(d[3])(e[4])
      )
      : undefined
  } )
  : undefined;
exports["discovered"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "_∷_": (e,f) => (
        g => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        g,
        {
          "false": () => exports["At"]["beyond"](null)(null)(null)(
            exports["discovered"](a)(f)(null)(null)
          ),
          "true": () => exports["At"]["atHead"](null)
      } )
      )(z_jAgda_Cook["same"](a)(e))
  } );
exports["gateVal"] = a => b => c => (c[0] == "constant") ? c[1]
  : (c[0] == "input") ? a(c[1])
  : (c[0] == "inv") ? z_jAgda_Cook["notB"](b(c[1]))
  : (c[0] == "andG") ? z_jAgda_Cook["andB"](b(c[1]))(b(c[2]))
  : (c[0] == "orG") ? z_jAgda_Cook["orB"](b(c[1]))(b(c[2]))
  : (c[0] == "xorG") ? z_jAgda_Cook["xorB"](b(c[1]))(b(c[2]))
  : undefined;
exports["table"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => z_jAgda_Agda_Builtin_Bool["Bool"]["false"],
      "_∷_": (d,e) => (
        f => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        f,
        {
          "false": () => exports["table"](a)(e)(c),
          "true": () => exports["gateVal"](a)(exports["table"](a)(e))(d)
      } )
      )( (
          f => g => agdaRTS.uprimIntegerEqual(f,g)
        )(c)(z_jAgda_Cook["len"](null)(e))
  ) } );
exports["Evaluation"] = {};
exports["Evaluation"]["v"] = a => exports["table"](a);
exports["Ext"]["more"] = a => b => c => ["more",a,b,c];
exports["after"] = a => b => c => d => e => (e[0] == "stay") ? d
  : (e[0] == "more") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (f,g) => exports["Ext"]["more"](null)(null)(
        exports["after"](null)(null)(g)(d)(e[3])
  ) } )
  : undefined;
exports["Invariant"] = {};
exports["Invariant"]["scoped"] = a => (a[0] == "ok") ? a[2]
  : undefined;
exports["ok"] = a => b => ["ok",a,b];
exports["Signal"] = {};
exports["Signal"]["bound"] = a => (a[0] == "signal") ? a[1]
  : undefined;
exports["signal"] = a => b => ["signal",a,b];
exports["Built"] = {};
exports["Built"]["extension"] = a => (a[0] == "built") ? a[1]
  : undefined;
exports["Built"]["invariant"] = a => (a[0] == "built") ? a[2]
  : undefined;
exports["Built"]["pin"] = a => (a[0] == "built") ? a[3]
  : undefined;
exports["built"] = a => b => c => ["built",a,b,c];
exports["Construction"] = {};
exports["Construction"][
"_NameId 962 (ModuleNameHash 13161353172477837336)"
] = {};
exports["Construction"][
"_NameId 962 (ModuleNameHash 13161353172477837336)"
]["v"] = a => exports["Evaluation"]["v"](a);
exports["Construction"]["lift-pin"] = a => b => c => d => e => f => g => h => (f[0] == "stay") ? exports["pair"](g)(h)
  : (f[0] == "more") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (i,j) => exports["Construction"]["lift-pin"](null)(null)(j)(null)(null)(f[3])(g)(null)
  } )
  : undefined;
exports["Construction"]["snap"] = a => b => c => d => e => f => g => (g[0] == "signal") ? (
    h => (h[0] == "pair") ? exports["signal"](h[1])(null)
  : undefined
  )(
    exports["Construction"]["lift-pin"](null)(null)(z_jAgda_Cook["Store"]["newest"](c))(null)(null)(f)(g[1])(null)
  )
  : undefined;
exports["Construction"]["intern-ok"] = a => b => c => d => e => (b[0] == "store") ? (d[0] == "ok") ? (
    f => (f[0] == "miss") ? exports["built"](
    exports["Ext"]["more"](null)(null)(exports["Ext"]["stay"])
  )(
    exports["ok"](null)(
      exports["WF"]["push"](null)(null)(d[2])(e)
  ) )(
    exports["signal"](
      exports["last<"](z_jAgda_Cook["len"](null)(b[2]))
    )(null)
  )
  : (f[0] == "found") ? exports["built"](exports["Ext"]["stay"])(exports["ok"](null)(d[2]))(
    exports["signal"](
      exports["at-small"](null)(null)(b[2])(
        exports["discovered"](c)(b[2])(null)(null)
    ) )(null)
  )
  : undefined
  )(
    z_jAgda_Cook["search"](c)(z_jAgda_Cook["len"](null)(b[2]))(b[2])
  )
  : undefined
  : undefined;
exports["Construction"]["cast"] = a => b => c => d => e => f => g => f;
exports["Construction"]["prefix"] = a => b => c => d => e => f => g => (g[0] == "built") ? exports["built"](
    exports["after"](null)(null)(
      z_jAgda_Cook["Store"]["newest"](z_jAgda_Cook["Result"]["heap"](d))
    )(f)(g[1])
  )(g[2])(g[3])
  : undefined;
exports["Construction"]["build-ok"] = a => b => c => d => (b[0] == "bit") ? exports["Construction"]["intern-ok"](null)(c)(
    z_jAgda_Cook["Gate"]["constant"](b[1])
  )(d)(null)
  : (b[0] == "inp") ? exports["Construction"]["intern-ok"](null)(c)(z_jAgda_Cook["Gate"]["input"](b[1]))(d)(null)
  : (b[0] == "nt") ? (
    e => (
    f => (e[0] == "result") ? (f[0] == "built") ? (f[3][0] == "signal") ? exports["Construction"]["prefix"](null)(null)(null)( (
      g => (
      h => (h[0] == "miss") ? z_jAgda_Cook["result"](
      z_jAgda_Cook["store"]( (
          i => j => agdaRTS.uprimIntegerPlus(i,j)
        )(1n)(z_jAgda_Cook["Store"]["count"](e[1]))
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](g)(z_jAgda_Cook["Store"]["newest"](e[1]))
    ) )(z_jAgda_Cook["Store"]["count"](e[1]))
    : (h[0] == "found") ? z_jAgda_Cook["result"](e[1])(h[1])
    : undefined
    )(
      z_jAgda_Cook["search"](z_jAgda_Cook["Gate"]["inv"](e[2]))(z_jAgda_Cook["Store"]["count"](e[1]))(z_jAgda_Cook["Store"]["newest"](e[1]))
    )
    )(z_jAgda_Cook["Gate"]["inv"](e[2]))
  )(null)(f[1])(
    exports["Construction"]["intern-ok"](null)(e[1])(z_jAgda_Cook["Gate"]["inv"](e[2]))(f[2])(f[3][1])
  )
  : undefined
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[1])(c)(d)
  )
  )(z_jAgda_Cook["build"](b[1])(c))
  : (b[0] == "an") ? (
    e => (
    f => (e[0] == "result") ? (f[0] == "built") ? (
    g => (
    h => (g[0] == "result") ? (h[0] == "built") ? (
    i => exports["Construction"]["prefix"](null)(null)(null)( (
      j => (
      k => (k[0] == "miss") ? z_jAgda_Cook["result"](
      z_jAgda_Cook["store"]( (
          l => m => agdaRTS.uprimIntegerPlus(l,m)
        )(1n)(z_jAgda_Cook["Store"]["count"](g[1]))
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](j)(z_jAgda_Cook["Store"]["newest"](g[1]))
    ) )(z_jAgda_Cook["Store"]["count"](g[1]))
    : (k[0] == "found") ? z_jAgda_Cook["result"](g[1])(k[1])
    : undefined
    )(
      z_jAgda_Cook["search"](
        z_jAgda_Cook["Gate"]["andG"](e[2])(g[2])
      )(z_jAgda_Cook["Store"]["count"](g[1]))(z_jAgda_Cook["Store"]["newest"](g[1]))
    )
    )(
      z_jAgda_Cook["Gate"]["andG"](e[2])(g[2])
  ) )(null)(
    exports["after"](null)(null)(z_jAgda_Cook["Store"]["newest"](g[1]))(f[1])(h[1])
  )(
    exports["Construction"]["intern-ok"](null)(g[1])(
      z_jAgda_Cook["Gate"]["andG"](e[2])(g[2])
    )(h[2])(
      exports["pair"](i)(exports["Signal"]["bound"](h[3]))
  ) )
  )(
    exports["Pair"]["one"](
      exports["Construction"]["lift-pin"](null)(null)(z_jAgda_Cook["Store"]["newest"](g[1]))(null)(null)(h[1])(exports["Signal"]["bound"](f[3]))(null)
  ) )
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[2])(e[1])(f[2])
  )
  )(z_jAgda_Cook["build"](b[2])(e[1]))
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[1])(c)(d)
  )
  )(z_jAgda_Cook["build"](b[1])(c))
  : (b[0] == "orr") ? (
    e => (
    f => (e[0] == "result") ? (f[0] == "built") ? (
    g => (
    h => (g[0] == "result") ? (h[0] == "built") ? (
    i => exports["Construction"]["prefix"](null)(null)(null)( (
      j => (
      k => (k[0] == "miss") ? z_jAgda_Cook["result"](
      z_jAgda_Cook["store"]( (
          l => m => agdaRTS.uprimIntegerPlus(l,m)
        )(1n)(z_jAgda_Cook["Store"]["count"](g[1]))
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](j)(z_jAgda_Cook["Store"]["newest"](g[1]))
    ) )(z_jAgda_Cook["Store"]["count"](g[1]))
    : (k[0] == "found") ? z_jAgda_Cook["result"](g[1])(k[1])
    : undefined
    )(
      z_jAgda_Cook["search"](
        z_jAgda_Cook["Gate"]["orG"](e[2])(g[2])
      )(z_jAgda_Cook["Store"]["count"](g[1]))(z_jAgda_Cook["Store"]["newest"](g[1]))
    )
    )(
      z_jAgda_Cook["Gate"]["orG"](e[2])(g[2])
  ) )(null)(
    exports["after"](null)(null)(z_jAgda_Cook["Store"]["newest"](g[1]))(f[1])(h[1])
  )(
    exports["Construction"]["intern-ok"](null)(g[1])(
      z_jAgda_Cook["Gate"]["orG"](e[2])(g[2])
    )(h[2])(
      exports["pair"](i)(exports["Signal"]["bound"](h[3]))
  ) )
  )(
    exports["Pair"]["one"](
      exports["Construction"]["lift-pin"](null)(null)(z_jAgda_Cook["Store"]["newest"](g[1]))(null)(null)(h[1])(exports["Signal"]["bound"](f[3]))(null)
  ) )
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[2])(e[1])(f[2])
  )
  )(z_jAgda_Cook["build"](b[2])(e[1]))
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[1])(c)(d)
  )
  )(z_jAgda_Cook["build"](b[1])(c))
  : (b[0] == "xx") ? (
    e => (
    f => (e[0] == "result") ? (f[0] == "built") ? (
    g => (
    h => (g[0] == "result") ? (h[0] == "built") ? (
    i => exports["Construction"]["prefix"](null)(null)(null)( (
      j => (
      k => (k[0] == "miss") ? z_jAgda_Cook["result"](
      z_jAgda_Cook["store"]( (
          l => m => agdaRTS.uprimIntegerPlus(l,m)
        )(1n)(z_jAgda_Cook["Store"]["count"](g[1]))
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](j)(z_jAgda_Cook["Store"]["newest"](g[1]))
    ) )(z_jAgda_Cook["Store"]["count"](g[1]))
    : (k[0] == "found") ? z_jAgda_Cook["result"](g[1])(k[1])
    : undefined
    )(
      z_jAgda_Cook["search"](
        z_jAgda_Cook["Gate"]["xorG"](e[2])(g[2])
      )(z_jAgda_Cook["Store"]["count"](g[1]))(z_jAgda_Cook["Store"]["newest"](g[1]))
    )
    )(
      z_jAgda_Cook["Gate"]["xorG"](e[2])(g[2])
  ) )(null)(
    exports["after"](null)(null)(z_jAgda_Cook["Store"]["newest"](g[1]))(f[1])(h[1])
  )(
    exports["Construction"]["intern-ok"](null)(g[1])(
      z_jAgda_Cook["Gate"]["xorG"](e[2])(g[2])
    )(h[2])(
      exports["pair"](i)(exports["Signal"]["bound"](h[3]))
  ) )
  )(
    exports["Pair"]["one"](
      exports["Construction"]["lift-pin"](null)(null)(z_jAgda_Cook["Store"]["newest"](g[1]))(null)(null)(h[1])(exports["Signal"]["bound"](f[3]))(null)
  ) )
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[2])(e[1])(f[2])
  )
  )(z_jAgda_Cook["build"](b[2])(e[1]))
  : undefined
  : undefined
  )(
    exports["Construction"]["build-ok"](null)(b[1])(c)(d)
  )
  )(z_jAgda_Cook["build"](b[1])(c))
  : undefined;
exports["append"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => c,
      "_∷_": (d,e) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](d)(exports["append"](null)(e)(c))
  } );
exports["evaluate"] = a => b => exports["table"](a)(
    z_jAgda_Cook["revOn"](null)(z_jAgda_Cook["Circuit"]["gates"](b))(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(z_jAgda_Cook["Circuit"]["output"](b));
exports["WF"]["empty"] = ["empty"];
exports["Ext"]["stay"] = ["stay"];

;export default exports;

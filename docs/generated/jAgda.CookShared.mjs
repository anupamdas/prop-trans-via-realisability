import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Unit  from "./jAgda.Agda.Builtin.Unit.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookCache  from "./jAgda.CookCache.mjs";
import z_jAgda_CookCorrect  from "./jAgda.CookCorrect.mjs";
import z_jAgda_CookDAG  from "./jAgda.CookDAG.mjs";

const exports = {};

exports["Correct"] = {};
exports["Correct"]["Last"] = {};
exports["Binary"] = {};
exports["Bit"] = {};
exports["renameGate"] = a => b => (b[0] == "constant") ? b
  : (b[0] == "input") ? b
  : (b[0] == "inv") ? z_jAgda_Cook["Gate"]["inv"](a(b[1]))
  : (b[0] == "andG") ? z_jAgda_Cook["Gate"]["andG"](a(b[1]))(a(b[2]))
  : (b[0] == "orG") ? z_jAgda_Cook["Gate"]["orG"](a(b[1]))(a(b[2]))
  : (b[0] == "xorG") ? z_jAgda_Cook["Gate"]["xorG"](a(b[1]))(a(b[2]))
  : undefined;
exports["Import"] = {};
exports["Import"]["destination"] = a => (a[0] == "imported") ? a[1]
  : undefined;
exports["Import"]["mapping"] = a => (a[0] == "imported") ? a[2]
  : undefined;
exports["Import"]["steps"] = a => (a[0] == "imported") ? a[3]
  : undefined;
exports["imported"] = a => b => c => ["imported",a,b,c];
exports["ren"] = a => z_jAgda_CookCache["getWire"](exports["Import"]["mapping"](a));
exports["into"] = a => z_jAgda_CookCache["Indexed"]["raw"](exports["Import"]["destination"](a));
exports["transfer"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => exports["imported"](a)(
        z_jAgda_CookCache["Table"]["noEntries"]
      )(0n),
      "_∷_": (c,d) => (
        e => (e[0] == "imported") ? (
        f => (f[0] == "cached") ? exports["imported"](f[1])(
        z_jAgda_CookCache["putWire"](e[2])(e[3])(f[2])
      )( (
          g => h => agdaRTS.uprimIntegerPlus(g,h)
        )(1n)(e[3])
      )
      : undefined
      )( (
          f => (
          g => (g[0] == "absent") ? z_jAgda_CookCache["cached"](z_jAgda_CookCache["add"](e[1])(f))(
          z_jAgda_Cook["Store"]["count"](
            z_jAgda_CookCache["Indexed"]["raw"](e[1])
        ) )(null)
        : (g[0] == "present") ? (
          h => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
          h,
          {
            "false": () => z_jAgda_CookCache["cached"](z_jAgda_CookCache["add"](e[1])(f))(
              z_jAgda_Cook["Store"]["count"](
                z_jAgda_CookCache["Indexed"]["raw"](e[1])
            ) )(null),
            "true": () => z_jAgda_CookCache["cached"](e[1])(g[2])(null)
        } )
        )(z_jAgda_Cook["same"](f)(g[1]))
        : undefined
        )(
          z_jAgda_CookCache["look"](
            z_jAgda_CookCache["key"](
              exports["renameGate"](z_jAgda_CookCache["getWire"](e[2]))(c)
          ) )(
            z_jAgda_CookCache["Indexed"]["tree"](e[1])
        ) )
        )(
          exports["renameGate"](z_jAgda_CookCache["getWire"](e[2]))(c)
      ) )
      : undefined
      )(exports["transfer"](a)(d))
  } );
exports["Correct"]["E"] = {};
exports["Correct"]["E"]["v"] = a => z_jAgda_CookDAG["Evaluation"]["v"](a);
exports["Correct"]["C"] = {};
exports["Correct"]["C"]["build-ok"] = a => z_jAgda_CookDAG["Construction"]["build-ok"](null);
exports["Correct"]["C"]["cast"] = a => b => c => d => e => f => g => f;
exports["Correct"]["C"]["intern-ok"] = a => z_jAgda_CookDAG["Construction"]["intern-ok"](null);
exports["Correct"]["C"]["lift-pin"] = a => z_jAgda_CookDAG["Construction"]["lift-pin"](null);
exports["Correct"]["C"]["prefix"] = a => z_jAgda_CookDAG["Construction"]["prefix"](null);
exports["Correct"]["C"]["snap"] = a => z_jAgda_CookDAG["Construction"]["snap"](null);
exports["Correct"]["v"] = a => z_jAgda_CookDAG["table"](a);
exports["Correct"]["ImportOK"] = {};
exports["Correct"]["ImportOK"]["extends"] = a => (a[0] == "correct") ? a[1]
  : undefined;
exports["Correct"]["ImportOK"]["well"] = a => (a[0] == "correct") ? a[2]
  : undefined;
exports["Correct"]["ImportOK"]["meaning"] = a => (a[0] == "correct") ? a[4]
  : undefined;
exports["Correct"]["correct"] = a => b => c => d => ["correct",a,b,c,d];
exports["Correct"]["sc-ren"] = a => b => c => d => e => f => g => (b[0] == "constant") ? null
  : (b[0] == "input") ? null
  : (b[0] == "inv") ? z_jAgda_CookDAG["Signal"]["bound"](f(b[1])(g))
  : (b[0] == "andG") ? (g[0] == "pair") ? z_jAgda_CookDAG["pair"](
    z_jAgda_CookDAG["Signal"]["bound"](f(b[1])(g[1]))
  )(
    z_jAgda_CookDAG["Signal"]["bound"](f(b[2])(g[2]))
  )
  : undefined
  : (b[0] == "orG") ? (g[0] == "pair") ? z_jAgda_CookDAG["pair"](
    z_jAgda_CookDAG["Signal"]["bound"](f(b[1])(g[1]))
  )(
    z_jAgda_CookDAG["Signal"]["bound"](f(b[2])(g[2]))
  )
  : undefined
  : (b[0] == "xorG") ? (g[0] == "pair") ? z_jAgda_CookDAG["pair"](
    z_jAgda_CookDAG["Signal"]["bound"](f(b[1])(g[1]))
  )(
    z_jAgda_CookDAG["Signal"]["bound"](f(b[2])(g[2]))
  )
  : undefined
  : undefined;
exports["Correct"]["Last"]["newestAt"] = a => ["newestAt",a];
exports["Correct"]["Last"]["earlier"] = a => ["earlier",a];
exports["Correct"]["classify"] = a => b => c => d => (b == 0n) ? (e => f => agdaRTS.primSeq(e,f))(d)(
    exports["Correct"]["Last"]["newestAt"](null)
  )
  : (
    e => (d[0] == "zero<") ? exports["Correct"]["Last"]["earlier"](z_jAgda_CookDAG["_<_"]["zero<"](null))
  : (d[0] == "next") ? (
    f => (f[0] == "newestAt") ? exports["Correct"]["Last"]["newestAt"](null)
  : (f[0] == "earlier") ? exports["Correct"]["Last"]["earlier"](
    z_jAgda_CookDAG["_<_"]["next"](null)(null)(f[1])
  )
  : undefined
  )(
    exports["Correct"]["classify"](null)(e)(null)(d[3])
  )
  : undefined
  )( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(b)(1n)
  );
exports["Correct"]["extend-signal"] = a => b => c => d => e => f => g => h => i => j => k => l => (
    m => (m[0] == "newestAt") ? j
  : (m[0] == "earlier") ? z_jAgda_CookDAG["Construction"]["snap"](null)(null)(f)(null)(null)(i)(h(k)(m[1]))
  : undefined
  )(
    exports["Correct"]["classify"](null)(z_jAgda_Cook["len"](null)(c))(null)(l)
  );
exports["Correct"]["castSignal"] = a => b => c => d => e => f => g => f;
exports["Net"] = {};
exports["Net"]["indexN"] = a => (a[0] == "net") ? a[1]
  : undefined;
exports["Net"]["pinN"] = a => (a[0] == "net") ? a[2]
  : undefined;
exports["net"] = a => b => c => d => ["net",a,b,c,d];
exports["heapN"] = a => z_jAgda_CookCache["Indexed"]["raw"](exports["Net"]["indexN"](a));
exports["discharge"] = a => z_jAgda_Cook["circuit"](
    z_jAgda_Cook["revOn"](null)(
      z_jAgda_Cook["Store"]["newest"](exports["heapN"](a))
    )(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(exports["Net"]["pinN"](a));
exports["netVal"] = a => b => z_jAgda_CookDAG["table"](a)(
    z_jAgda_Cook["Store"]["newest"](exports["heapN"](b))
  )(exports["Net"]["pinN"](b));
exports["make"] = a => b => c => d => (
    e => (e[0] == "cached") ? exports["net"](e[1])(e[2])(null)(null)
  : undefined
  )( (
      e => (e[0] == "absent") ? z_jAgda_CookCache["cached"](z_jAgda_CookCache["add"](a)(b))(
      z_jAgda_Cook["Store"]["count"](
        z_jAgda_CookCache["Indexed"]["raw"](a)
    ) )(null)
    : (e[0] == "present") ? (
      f => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
      f,
      {
        "false": () => z_jAgda_CookCache["cached"](z_jAgda_CookCache["add"](a)(b))(
          z_jAgda_Cook["Store"]["count"](
            z_jAgda_CookCache["Indexed"]["raw"](a)
        ) )(null),
        "true": () => z_jAgda_CookCache["cached"](a)(e[2])(null)
    } )
    )(z_jAgda_Cook["same"](b)(e[1]))
    : undefined
    )(
      z_jAgda_CookCache["look"](z_jAgda_CookCache["key"](b))(
        z_jAgda_CookCache["Indexed"]["tree"](a)
  ) ) );
exports["leaf"] = a => b => exports["make"](z_jAgda_CookCache["emptyIndex"])(a)(null)(null);
exports["unary"] = a => exports["make"](exports["Net"]["indexN"](a))(
    z_jAgda_Cook["Gate"]["inv"](exports["Net"]["pinN"](a))
  )(null)(null);
exports["op"] = a => (a[0] == "meet") ? z_jAgda_Cook["Gate"]["andG"]
  : (a[0] == "join") ? z_jAgda_Cook["Gate"]["orG"]
  : (a[0] == "sum") ? z_jAgda_Cook["Gate"]["xorG"]
  : undefined;
exports["apply"] = a => (a[0] == "meet") ? z_jAgda_Cook["andB"]
  : (a[0] == "join") ? z_jAgda_Cook["orB"]
  : (a[0] == "sum") ? z_jAgda_Cook["xorB"]
  : undefined;
exports["supports"] = a => b => c => d => e => f => (g => h => agdaRTS.primSeq(g,h))(a)(z_jAgda_CookDAG["pair"](e)(f));
exports["assemble"] = a => b => c => d => e => exports["make"](exports["Import"]["destination"](d))(
    exports["op"](a)(exports["Net"]["pinN"](b))(
      exports["ren"](d)(exports["Net"]["pinN"](c))
  ) )(null)(null);
exports["bin"] = a => b => c => exports["assemble"](a)(b)(c)(
    exports["transfer"](exports["Net"]["indexN"](b))(
      z_jAgda_Cook["Store"]["newest"](exports["heapN"](c))
  ) )(null);
exports["Bit"]["fixedBit"] = a => ["fixedBit",a];
exports["Bit"]["dynamic"] = a => ["dynamic",a];
exports["unwrap"] = a => (a[0] == "fixedBit") ? exports["leaf"](
    z_jAgda_Cook["Gate"]["constant"](a[1])
  )(null)
  : (a[0] == "dynamic") ? a[1]
  : undefined;
exports["read"] = a => b => (b[0] == "fixedBit") ? b[1]
  : (b[0] == "dynamic") ? exports["netVal"](a)(b[1])
  : undefined;
exports["notF"] = a => (a[0] == "fixedBit") ? exports["Bit"]["fixedBit"](z_jAgda_Cook["notB"](a[1]))
  : (a[0] == "dynamic") ? exports["Bit"]["dynamic"](exports["unary"](a[1]))
  : undefined;
exports["andF"] = a => b => (a[0] == "fixedBit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {"false": () => a,"true": () => b}
  )
  : (a[0] == "dynamic") ? (b[0] == "fixedBit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    b[1],
    {"false": () => b,"true": () => a}
  )
  : (b[0] == "dynamic") ? exports["Bit"]["dynamic"](
    exports["bin"](exports["Binary"]["meet"])(a[1])(b[1])
  )
  : undefined
  : undefined;
exports["orF"] = a => b => (a[0] == "fixedBit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {"false": () => b,"true": () => a}
  )
  : (a[0] == "dynamic") ? (b[0] == "fixedBit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    b[1],
    {"false": () => a,"true": () => b}
  )
  : (b[0] == "dynamic") ? exports["Bit"]["dynamic"](
    exports["bin"](exports["Binary"]["join"])(a[1])(b[1])
  )
  : undefined
  : undefined;
exports["xorF"] = a => b => (a[0] == "fixedBit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {
      "false": () => b,
      "true": () => exports["notF"](b)
  } )
  : (a[0] == "dynamic") ? (b[0] == "fixedBit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    b[1],
    {
      "false": () => a,
      "true": () => exports["Bit"]["dynamic"](exports["unary"](a[1]))
  } )
  : (b[0] == "dynamic") ? exports["Bit"]["dynamic"](
    exports["bin"](exports["Binary"]["sum"])(a[1])(b[1])
  )
  : undefined
  : undefined;
exports["variableBit"] = a => exports["Bit"]["dynamic"](
    exports["leaf"](z_jAgda_Cook["Gate"]["input"](a))(null)
  );
exports["compileShared"] = a => b => exports["discharge"](
    exports["unwrap"](
      z_jAgda_Cook["Interpret"]["form"](null)(exports["operations"])(b)(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          z_jAgda_Cook["map"](null)(null)(exports["variableBit"])(z_jAgda_Cook["indices"](0n)(a))
        )(
          z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) ) );
exports["Sound"] = {};
exports["Sound"]["C"] = {};
exports["Sound"]["C"]["build-ok"] = a => z_jAgda_CookDAG["Construction"]["build-ok"](null);
exports["Sound"]["C"]["cast"] = a => b => c => d => e => f => g => f;
exports["Sound"]["C"]["intern-ok"] = a => z_jAgda_CookDAG["Construction"]["intern-ok"](null);
exports["Sound"]["C"]["lift-pin"] = a => z_jAgda_CookDAG["Construction"]["lift-pin"](null);
exports["Sound"]["C"]["prefix"] = a => z_jAgda_CookDAG["Construction"]["prefix"](null);
exports["Sound"]["C"]["snap"] = a => z_jAgda_CookDAG["Construction"]["snap"](null);
exports["Sound"]["val"] = a => exports["netVal"](a);
exports["Binary"]["meet"] = ["meet"];
exports["Binary"]["join"] = ["join"];
exports["Binary"]["sum"] = ["sum"];
exports["operations"] = z_jAgda_Cook["kit"](
    exports["Bit"]["fixedBit"](
      z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  ) )(
    exports["Bit"]["fixedBit"](
      z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  ) )(exports["notF"])(exports["andF"])(exports["orF"])(exports["xorF"]);

;export default exports;

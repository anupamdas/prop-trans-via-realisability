import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Reason"] = {};
exports["Script"] = {};
exports["Reason"]["hypothesis"] = a => b => ["hypothesis",a,b];
exports["Reason"]["instanceOf"] = a => b => ["instanceOf",a,b];
exports["Reason"]["application"] = a => b => c => d => ["application",a,b,c,d];
exports["Script"]["line"] = a => b => c => d => ["line",a,b,c,d];
exports["Extended"] = {};
exports["Extended"]["earlier"] = a => (a[0] == "end") ? a[1]
  : undefined;
exports["Extended"]["script"] = a => (a[0] == "end") ? a[2]
  : undefined;
exports["Extended"]["retained"] = a => (a[0] == "end") ? a[3]
  : undefined;
exports["end"] = a => b => c => ["end",a,b,c];
exports["appendProof"] = a => b => c => d => e => (e[0] == "hyp") ? exports["end"](b)(
    exports["Script"]["line"](null)(null)(d)(
      exports["Reason"]["hypothesis"](null)(e[2])
  ) )(
      f => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
  )
  : (e[0] == "ax") ? exports["end"](b)(
    exports["Script"]["line"](null)(null)(d)(
      exports["Reason"]["instanceOf"](null)(e[2])
  ) )(
      f => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
  )
  : (e[0] == "mp") ? (
    f => (f[0] == "end") ? (
    g => (g[0] == "end") ? exports["end"](
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](e[1])(g[1])
  )(
    exports["Script"]["line"](null)(null)(g[2])(
      exports["Reason"]["application"](e[1])(null)(
        g[3](z_jAgda_Hilbert["_⇒_"](e[1])(c))(z_jAgda_Hilbert["_∈_"]["here"](null))
      )(z_jAgda_Hilbert["_∈_"]["here"](null))
  ) )(
    z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(
      z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(f[3])(g[3])
    )(
        h => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
  ) )
  : undefined
  )(
    exports["appendProof"](null)(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](z_jAgda_PW["Prop"]["impP"](e[1])(c))(f[1])
    )(e[1])(f[2])(e[4])
  )
  : undefined
  )(
    exports["appendProof"](null)(b)(z_jAgda_Hilbert["_⇒_"](e[1])(c))(d)(e[3])
  )
  : undefined;
exports["serialise"] = a => b => exports["appendProof"](null)(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(b)(exports["Script"]["start"]);
exports["replay"] = a => b => c => d => e => (d[0] == "line") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "_∷_": (f,g) => (e[0] == "here") ? (d[4][0] == "hypothesis") ? z_jAgda_Hilbert["_⊢_"]["hyp"](null)(d[4][2])
      : (d[4][0] == "instanceOf") ? z_jAgda_Hilbert["_⊢_"]["ax"](null)(d[4][2])
      : (d[4][0] == "application") ? z_jAgda_Hilbert["_⊢_"]["mp"](d[4][1])(null)(
        exports["replay"](null)(g)(null)(d[3])(d[4][3])
      )(
        exports["replay"](null)(g)(null)(d[3])(d[4][4])
      )
      : undefined
      : (e[0] == "there") ? exports["replay"](null)(g)(null)(d[3])(e[3])
      : undefined
  } )
  : undefined;
exports["axName"] = a => b => (b[0] == "K") ? (a[0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[2])("K")
  : undefined
  : (b[0] == "S") ? (a[0] == "impP") ? (a[1][0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1][2])("S")
  : undefined
  : undefined
  : (b[0] == "DNE") ? (a[0] == "impP") ? (a[1][0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1][1])("DNE")
  : undefined
  : undefined
  : (b[0] == "truth") ? "truth"
  : (b[0] == "nil-and") ? "empty conjunction"
  : (b[0] == "cons-and") ? (a[0] == "impP") ? (a[2][0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[2][1])("conjunction introduction")
  : undefined
  : undefined
  : (b[0] == "head-and") ? (a[0] == "impP") ? (a[1][0] == "allP") ? (c => d => agdaRTS.primSeq(c,d))(a[1][1])("conjunction projection")
  : undefined
  : undefined
  : (b[0] == "tail-and") ? (a[0] == "impP") ? (a[1][0] == "allP") ? (c => d => agdaRTS.primSeq(c,d))(a[1][1])("conjunction tail")
  : undefined
  : undefined
  : (b[0] == "ni") ? (a[0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1])("negation introduction")
  : undefined
  : (b[0] == "ne") ? (a[0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1])("negation elimination")
  : undefined
  : (b[0] == "ci") ? (a[0] == "impP") ? (a[1][0] == "impP") ? (a[1][1][0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1][1][2])("and introduction")
  : undefined
  : undefined
  : undefined
  : (b[0] == "ce") ? (a[0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1])("and elimination")
  : undefined
  : (b[0] == "oi") ? (a[0] == "impP") ? (a[1][0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1][1])("or introduction")
  : undefined
  : undefined
  : (b[0] == "oe") ? (a[0] == "impP") ? (c => d => agdaRTS.primSeq(c,d))(a[1])("or elimination")
  : undefined
  : (b[0] == "ei") ? "finite De Morgan"
  : (b[0] == "ee") ? "finite De Morgan (converse)"
  : undefined;
exports["offset"] = a => b => c => d => (d[0] == "here") ? (e => f => agdaRTS.primSeq(e,f))(c)(0n)
  : (d[0] == "there") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (e,f) => (
        g => h => agdaRTS.uprimIntegerPlus(g,h)
      )(1n)(
        exports["offset"](null)(null)(f)(d[3])
  ) } )
  : undefined;
exports["explain"] = a => b => c => d => e => (e[0] == "hypothesis") ? exports["_++_"]("hyp ")(
    z_jAgda_Agda_Builtin_String["primShowNat"]( (
        f => g => agdaRTS.uprimIntegerPlus(f,g)
      )(1n)(
        exports["offset"](null)(null)(a)(e[2])
  ) ) )
  : (e[0] == "instanceOf") ? exports["axName"](c)(e[2])
  : (e[0] == "application") ? exports["_++_"]("MP ")(
    exports["_++_"](
      z_jAgda_Agda_Builtin_String["primShowNat"](
        z_jAgda_Agda_Builtin_Nat["_-_"](d)(
          exports["offset"](null)(null)(b)(e[3])
    ) ) )(
      exports["_++_"](", ")(
        z_jAgda_Agda_Builtin_String["primShowNat"](
          z_jAgda_Agda_Builtin_Nat["_-_"](d)(
            exports["offset"](null)(null)(b)(e[4])
  ) ) ) ) )
  : undefined;
exports["Printed"] = {};
exports["Printed"]["count"] = a => (a[0] == "rows") ? a[1]
  : undefined;
exports["Printed"]["emit"] = a => (a[0] == "rows") ? a[2]
  : undefined;
exports["rows"] = a => b => ["rows",a,b];
exports["listing"] = a => b => c => (c[0] == "start") ? exports["rows"](0n)(d => d)
  : (c[0] == "line") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "_∷_": (d,e) => (
        f => (f[0] == "rows") ? exports["rows"]( (
          g => h => agdaRTS.uprimIntegerPlus(g,h)
        )(1n)(f[1])
      )(
          g => f[2](
          exports["_++_"](
            z_jAgda_Agda_Builtin_String["primShowNat"]( (
                h => i => agdaRTS.uprimIntegerPlus(h,i)
              )(1n)(f[1])
          ) )(
            exports["_++_"](". ")(
              exports["_++_"](z_jAgda_PW["render"](d))(
                exports["_++_"]("   [")(
                  exports["_++_"](
                    exports["explain"](a)(e)(d)(f[1])(c[4])
                  )(exports["_++_"]("]\n")(g))
      ) ) ) ) ) )
      : undefined
      )(exports["listing"](a)(e)(c[3]))
  } )
  : undefined;
exports["renderProof"] = a => b => c => exports["Printed"]["emit"](
    exports["listing"](a)(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](b)(
        exports["Extended"]["earlier"](exports["serialise"](null)(b)(c))
    ) )(
      exports["Extended"]["script"](exports["serialise"](null)(b)(c))
  ) )("");
exports["Script"]["start"] = ["start"];
exports["_++_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];

;export default exports;

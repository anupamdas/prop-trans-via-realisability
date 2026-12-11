import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";

const exports = {};

exports["Pin"] = {};
exports["Gate"] = {};
exports["Net"] = {};
exports["Pin"]["pin"] = a => ["pin",a];
exports["pinF"] = a => (a[0] == "low") ? z_jAgda_Witness["F"]["bot"]
  : (a[0] == "high") ? z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
  : (a[0] == "pin") ? z_jAgda_Witness["F"]["letter"](a[1])
  : undefined;
exports["Gate"]["source"] = a => ["source",a];
exports["Gate"]["imp"] = a => b => ["imp",a,b];
exports["Gate"]["cond"] = a => b => c => ["cond",a,b,c];
exports["Net"]["out"] = a => ["out",a];
exports["Net"]["put"] = a => b => ["put",a,b];
exports["size"] = a => b => c => (c[0] == "out") ? 0n
  : (c[0] == "put") ? (
    d => e => agdaRTS.uprimIntegerPlus(d,e)
  )(1n)(exports["size"](null)(null)(c[2]))
  : undefined;
exports["push"] = a => b => c => d => (d[0] == "first") ? b
  : (d[0] == "next") ? c(d[2])
  : undefined;
exports["meaning"] = a => b => c => (b[0] == "source") ? exports["pinF"](b[1])
  : (b[0] == "imp") ? z_jAgda_Witness["F"]["_⇒_"](c(b[1]))(c(b[2]))
  : (b[0] == "cond") ? z_jAgda_Witness["F"]["mux"](c(b[1]))(c(b[2]))(c(b[3]))
  : undefined;
exports["run"] = a => b => c => d => (c[0] == "out") ? (e => d(c[1](e)))
  : (c[0] == "put") ? exports["run"](null)(null)(c[2])(
    exports["push"](null)(exports["meaning"](null)(c[1])(d))(d)
  )
  : undefined;
exports["up"] = a => b => c => d => (d[0] == "first") ? z_jAgda_Witness["Fin"]["first"](null)
  : (d[0] == "next") ? z_jAgda_Witness["Fin"]["next"](null)(c(d[2]))
  : undefined;
exports["moveGate"] = a => b => c => d => (d[0] == "source") ? d
  : (d[0] == "imp") ? exports["Gate"]["imp"](c(d[1]))(c(d[2]))
  : (d[0] == "cond") ? exports["Gate"]["cond"](c(d[1]))(c(d[2]))(c(d[3]))
  : undefined;
exports["move"] = a => b => c => d => e => (e[0] == "out") ? exports["Net"]["out"](f => d(e[1](f)))
  : (e[0] == "put") ? exports["Net"]["put"](
    exports["moveGate"](null)(null)(d)(e[1])
  )(
    exports["move"](null)(null)(null)(exports["up"](null)(null)(d))(e[2])
  )
  : undefined;
exports["link"] = a => b => c => d => e => (d[0] == "out") ? exports["move"](null)(null)(null)(d[1])(e)
  : (d[0] == "put") ? exports["Net"]["put"](d[1])(
    exports["link"](null)(null)(null)(d[2])(e)
  )
  : undefined;
exports["wireGate"] = a => b => c => (c[0] == "source") ? (c[1][0] == "low") ? c
  : (c[1][0] == "high") ? c
  : (c[1][0] == "pin") ? exports["Gate"]["source"](b(c[1][1]))
  : undefined
  : (c[0] == "imp") ? c
  : (c[0] == "cond") ? c
  : undefined;
exports["wire"] = a => b => c => d => (d[0] == "out") ? d
  : (d[0] == "put") ? exports["Net"]["put"](exports["wireGate"](null)(c)(d[1]))(exports["wire"](null)(null)(c)(d[2]))
  : undefined;
exports["unroll"] = a => b => c => d => e => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    e,
    {
      "[]": () => c,
      "_∷_": (f,g) => exports["link"](null)(null)(null)(
        exports["unroll"](null)(null)(c)(d)(g)
      )(exports["wire"](null)(null)(f)(d))
  } );
exports["len"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => 0n,
      "_∷_": (c,d) => (
        e => f => agdaRTS.uprimIntegerPlus(e,f)
      )(1n)(exports["len"](null)(d))
  } );
exports["toWord"] = a => b => (a == 0n) ? z_jAgda_Witness["Word"]["ε"]
  : (
    c => z_jAgda_Witness["Word"]["_▸_"](null)(
    b(z_jAgda_Witness["Fin"]["first"](null))
  )(
    exports["toWord"](c)(
        d => b(
        z_jAgda_Witness["Fin"]["next"](null)(d)
  ) ) )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["certify"] = a => b => c => d => e => f => g => h => i => j => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    j,
    {
      "[]": () => h,
      "_∷_": (k,l) => z_jAgda_Witness["Der"]["_·_"](
        z_jAgda_Witness["at"](null)(g(l))(
          exports["toWord"](b)(
            exports["run"](null)(null)(
              exports["unroll"](null)(null)(d)(e)(l)
            )(f)
      ) ) )(null)(
        i(k)(l)(
          exports["run"](null)(null)(
            exports["unroll"](null)(null)(d)(e)(l)
          )(f)
      ) )(
        exports["certify"](null)(b)(null)(d)(e)(f)(g)(h)(i)(l)
  ) } );
exports["Pin"]["low"] = ["low"];
exports["Pin"]["high"] = ["high"];

;export default exports;

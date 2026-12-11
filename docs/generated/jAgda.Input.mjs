import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_Maybe  from "./jAgda.Agda.Builtin.Maybe.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Term"] = {};
exports["Form"] = {};
exports["Term"]["lit"] = a => ["lit",a];
exports["Term"]["var"] = a => ["var",a];
exports["Term"]["succT"] = a => ["succT",a];
exports["Term"]["half"] = a => ["half",a];
exports["Term"]["dbl"] = a => ["dbl",a];
exports["Term"]["add"] = a => b => ["add",a,b];
exports["Term"]["mul"] = a => b => ["mul",a,b];
exports["Form"]["rel"] = a => ["rel",a];
exports["Form"]["eq"] = a => b => ["eq",a,b];
exports["Form"]["lt"] = a => b => ["lt",a,b];
exports["Form"]["neg"] = a => ["neg",a];
exports["Form"]["conj"] = a => b => ["conj",a,b];
exports["Form"]["disj"] = a => b => ["disj",a,b];
exports["Form"]["imp"] = a => b => ["imp",a,b];
exports["Form"]["allB"] = a => b => ["allB",a,b];
exports["Form"]["exB"] = a => b => ["exB",a,b];
exports["Form"]["allLen"] = a => b => ["allLen",a,b];
exports["Form"]["exLen"] = a => b => ["exLen",a,b];
exports["one"] = a => b => c => d => e => f => f;
exports["two"] = a => b => c => d => e => f => g => h => i => j => (
    k => (i[0] == "just") ? (j[0] == "just") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : k()
  : k()
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["sameNat"] = a => b => (
    c => (a == 0n) ? (b == 0n) ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (
    d => (
    e => f => agdaRTS.uprimIntegerGreaterOrEqualThan(e,f)
  )(b)(1n) ? (e => exports["sameNat"](d)(e))( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(b)(1n)
  )
  : c()
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(a)(1n)
  )
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["sameT"] = a => b => (
    c => (a[0] == "lit") ? (b[0] == "lit") ? exports["sameNat"](a[1])(b[1])
  : c()
  : (a[0] == "var") ? (b[0] == "var") ? exports["sameNat"](a[1])(b[1])
  : c()
  : (a[0] == "succT") ? (b[0] == "succT") ? exports["sameT"](a[1])(b[1])
  : c()
  : (a[0] == "half") ? (b[0] == "half") ? exports["sameT"](a[1])(b[1])
  : c()
  : (a[0] == "dbl") ? (b[0] == "dbl") ? exports["sameT"](a[1])(b[1])
  : c()
  : (a[0] == "add") ? (b[0] == "add") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["sameT"](a[2])(b[2]))
  : c()
  : (a[0] == "mul") ? (b[0] == "mul") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["sameT"](a[2])(b[2]))
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["same"] = a => b => (
    c => (a[0] == "top") ? (b[0] == "top") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (a[0] == "bot") ? (b[0] == "bot") ? z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](null)
  : c()
  : (a[0] == "rel") ? (b[0] == "rel") ? exports["sameT"](a[1])(b[1])
  : c()
  : (a[0] == "eq") ? (b[0] == "eq") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["sameT"](a[2])(b[2]))
  : c()
  : (a[0] == "lt") ? (b[0] == "lt") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["sameT"](a[2])(b[2]))
  : c()
  : (a[0] == "neg") ? (b[0] == "neg") ? exports["same"](a[1])(b[1])
  : c()
  : (a[0] == "conj") ? (b[0] == "conj") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["same"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : (a[0] == "disj") ? (b[0] == "disj") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["same"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : (a[0] == "imp") ? (b[0] == "imp") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["same"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : (a[0] == "allB") ? (b[0] == "allB") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : (a[0] == "exB") ? (b[0] == "exB") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : (a[0] == "allLen") ? (b[0] == "allLen") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : (a[0] == "exLen") ? (b[0] == "exLen") ? exports["two"](null)(null)(null)(null)(null)(null)(null)(null)(exports["sameT"](a[1])(b[1]))(exports["same"](a[2])(b[2]))
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]
  );
exports["Form"]["top"] = ["top"];
exports["Form"]["bot"] = ["bot"];

;export default exports;

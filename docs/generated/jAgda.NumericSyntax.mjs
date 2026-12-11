import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_NumericAxioms  from "./jAgda.NumericAxioms.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWBridge  from "./jAgda.PWBridge.mjs";

const exports = {};

exports["Numeric"] = {};
exports["Numeric"]["nonzero"] = a => ["nonzero",a];
exports["Numeric"]["injective"] = a => b => ["injective",a,b];
exports["Numeric"]["add-zero"] = a => ["add-zero",a];
exports["Numeric"]["add-succ"] = a => b => ["add-succ",a,b];
exports["Numeric"]["mul-zero"] = a => ["mul-zero",a];
exports["Numeric"]["mul-succ"] = a => b => ["mul-succ",a,b];
exports["Numeric"]["below-zero"] = a => ["below-zero",a];
exports["Numeric"]["zero-below-succ"] = a => ["zero-below-succ",a];
exports["Numeric"]["lt-succ-elim"] = a => b => ["lt-succ-elim",a,b];
exports["Numeric"]["lt-succ-intro"] = a => b => ["lt-succ-intro",a,b];
exports["forget"] = a => b => (b[0] == "nonzero") ? (a[0] == "bounded") ? (a[1][0] == "neg") ? (a[1][1][0] == "eq") ? (a[1][1][1][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["nonzero"](a[1][1][1][2])
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "injective") ? (a[0] == "bounded") ? (a[1][0] == "imp") ? (a[1][1][0] == "eq") ? (a[1][1][1][0] == "add") ? (a[1][1][2][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["injective"](a[1][1][1][2])(a[1][1][2][2])
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "pred") ? z_jAgda_NumericAxioms["Numeric"]["pred"]
  : (b[0] == "add-zero") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (a[1][1][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["add-zero"](a[1][1][1])
  : undefined
  : undefined
  : undefined
  : (b[0] == "add-succ") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (a[1][1][0] == "add") ? (a[1][1][2][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["add-succ"](a[1][1][1])(a[1][1][2][2])
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "mul-zero") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (a[1][1][0] == "mul") ? z_jAgda_NumericAxioms["Numeric"]["mul-zero"](a[1][1][1])
  : undefined
  : undefined
  : undefined
  : (b[0] == "mul-succ") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (a[1][1][0] == "mul") ? (a[1][1][2][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["mul-succ"](a[1][1][1])(a[1][1][2][2])
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "below-zero") ? (a[0] == "bounded") ? (a[1][0] == "neg") ? (a[1][1][0] == "lt") ? z_jAgda_NumericAxioms["Numeric"]["below-zero"](a[1][1][1])
  : undefined
  : undefined
  : undefined
  : (b[0] == "zero-below-succ") ? (a[0] == "bounded") ? (a[1][0] == "lt") ? (a[1][2][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["zero-below-succ"](a[1][2][2])
  : undefined
  : undefined
  : undefined
  : (b[0] == "lt-succ-elim") ? (a[0] == "bounded") ? (a[1][0] == "imp") ? (a[1][1][0] == "lt") ? (a[1][1][1][0] == "add") ? (a[1][1][2][0] == "add") ? z_jAgda_NumericAxioms["Numeric"]["lt-succ-elim"](a[1][1][1][2])(a[1][1][2][2])
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "lt-succ-intro") ? (a[0] == "bounded") ? (a[1][0] == "imp") ? (a[1][1][0] == "lt") ? z_jAgda_NumericAxioms["Numeric"]["lt-succ-intro"](a[1][1][1])(a[1][1][2])
  : undefined
  : undefined
  : undefined
  : undefined;
exports["numeric-sound"] = a => b => z_jAgda_NumericAxioms["numeric-sound"](null)(exports["forget"](a)(b));
exports["Z"] = z_jAgda_PW["Term"]["lit"](0n);
exports["S"] = z_jAgda_PWBridge["successor"];
exports["Numeric"]["pred"] = ["pred"];

;export default exports;

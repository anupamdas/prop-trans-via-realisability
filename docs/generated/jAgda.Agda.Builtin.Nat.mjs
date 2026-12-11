import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Nat"] = {};
exports["Nat"]["suc"] = a => ["suc",a];
exports["Nat"]["zero"] = ["zero"];
exports["_+_"] = undefined;
exports["_-_"] = agdaRTS.primNatMinus;
exports["_*_"] = undefined;
exports["_==_"] = undefined;
exports["_<_"] = undefined;
exports["div-helper"] = k => m => n => j => k + (n + m - j >= 0n ? n + m - j : 0n) / (1n + m);
exports["mod-helper"] = k => m => n => j => m == k + j ? (n + k) % (1n + m) : (j >= n) ? k + n : (n - j - 1n) % (1n + m);

;export default exports;

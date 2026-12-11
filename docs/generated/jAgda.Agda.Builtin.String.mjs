import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Char  from "./jAgda.Agda.Builtin.Char.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Maybe  from "./jAgda.Agda.Builtin.Maybe.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["String"] = undefined;
exports["primStringUncons"] = function(x) { if (x === "") { return z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]; }; return z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](z_jAgda_Agda_Builtin_Sigma["_,_"](x.charAt(0))(x.slice(1))); };
exports["primStringToList"] = function(x) { return x.split(""); };
exports["primStringFromList"] = function(x) { return x.join(""); };
exports["primStringAppend"] = function(x) { return function(y) { return x+y; }; };
exports["primStringEquality"] = function(x) { return function(y) { return x===y; }; };
exports["primShowChar"] = function(x) { return JSON.stringify(x); };
exports["primShowString"] = function(x) { return JSON.stringify(x); };
exports["primShowNat"] = function(x) { return x.toString(); };

;export default exports;

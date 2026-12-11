import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Σ"] = {};
exports["Σ"]["fst"] = a => (a[0] == "_,_") ? a[1]
  : undefined;
exports["Σ"]["snd"] = a => (a[0] == "_,_") ? a[2]
  : undefined;
exports["_,_"] = a => b => ["_,_",a,b];

;export default exports;

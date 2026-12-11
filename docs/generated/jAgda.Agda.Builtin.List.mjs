import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["List"] = {};
exports["List"]["[]"] = Array();
exports["List"]["_∷_"] = function (x) { return function(y) { return [x].concat(y); }; };

;export default exports;

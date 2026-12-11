import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Maybe"] = {};
exports["Maybe"]["just"] = a => ["just",a];
exports["Maybe"]["nothing"] = ["nothing"];

;export default exports;

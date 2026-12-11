import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWEncoding  from "./jAgda.PWEncoding.mjs";

const exports = {};

exports["nth"] = a => b => c => d => e => f => (e[0] == "cons") ? (f[0] == "fz") ? e[3]
  : (f[0] == "fs") ? exports["nth"](null)(null)(null)(null)(e[4])(f[2])
  : undefined
  : undefined;
exports["inherited"] = a => b => c => d => e => f => g => h => (
    i => (i[0] == "All") ? z_jAgda_PWEncoding["project-labels"](null)(null)(c)(d)(e)(f)(g)(i[2])(
    exports["nth"](null)(null)(null)(null)(i[3])
  )(h)
  : undefined
  )(
    z_jAgda_PWEncoding["last-label"](null)(null)(null)(g)(h)
  );
exports[
"_NameId 82 (ModuleNameHash 13235249177620796198)"
] = {};
exports[
"_NameId 82 (ModuleNameHash 13235249177620796198)"
]["room"] = a => b => c => d => e => f => g => h => i => j => k => l => l;
exports["truth"] = a => b => c => z_jAgda_PWEncoding["Narrow"]["T"];

;export default exports;

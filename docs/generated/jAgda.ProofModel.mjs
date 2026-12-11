import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Adapter  from "./jAgda.Adapter.mjs";
import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookCorrect  from "./jAgda.CookCorrect.mjs";
import z_jAgda_CookDAG  from "./jAgda.CookDAG.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";
import z_jAgda_ProofInput  from "./jAgda.ProofInput.mjs";

const exports = {};

exports["_⇒_"] = a => b => z_jAgda_Cook["orB"](z_jAgda_Cook["notB"](a))(b);
exports["value"] = a => b => z_jAgda_Cook["Interpret"]["form"](null)(z_jAgda_Cook["boolean"])(z_jAgda_Adapter["cookFormula"](b))(a);

;export default exports;

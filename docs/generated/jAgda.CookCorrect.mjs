import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";

const exports = {};

exports["Hom"] = {};
exports["Hom"]["record"] = a => b => c => d => e => f => ["record",a,b,c,d,e,f];
exports["Gates"] = {};
exports["Gates"]["h"] = a => z_jAgda_Cook["truth"](a);
exports["Lift"] = {};
exports["Lift"]["X"] = {};
exports["Lift"]["X"]["addCarry"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["addCarry"](null)(c);
exports["Lift"]["X"]["any"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["any"](null)(c);
exports["Lift"]["X"]["borrow"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["borrow"](null)(c);
exports["Lift"]["X"]["eqW"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["eqW"](null)(c);
exports["Lift"]["X"]["guard"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["guard"](null)(c);
exports["Lift"]["X"]["mulW"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["mulW"](null)(c);
exports["Lift"]["X"]["plusW"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["plusW"](null)(c);
exports["Lift"]["Y"] = {};
exports["Lift"]["Y"]["addCarry"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["addCarry"](null)(d);
exports["Lift"]["Y"]["any"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["any"](null)(d);
exports["Lift"]["Y"]["borrow"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["borrow"](null)(d);
exports["Lift"]["Y"]["eqW"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["eqW"](null)(d);
exports["Lift"]["Y"]["guard"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["guard"](null)(d);
exports["Lift"]["Y"]["mulW"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["mulW"](null)(d);
exports["Lift"]["Y"]["plusW"] = a => b => c => d => e => f => z_jAgda_Cook["Word"]["plusW"](null)(d);
exports["Lift"]["S"] = {};
exports["Lift"]["S"]["fold"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["fold"](null)(c);
exports["Lift"]["S"]["form"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["form"](null)(c);
exports["Lift"]["S"]["fromBit"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["fromBit"](null)(c);
exports["Lift"]["S"]["guarded"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["guarded"](null)(c);
exports["Lift"]["S"]["join"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["join"](null)(c);
exports["Lift"]["S"]["neutral"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["neutral"](null)(c);
exports["Lift"]["S"]["number"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["number"](null)(c);
exports["Lift"]["S"]["term"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["term"](null)(c);
exports["Lift"]["T"] = {};
exports["Lift"]["T"]["fold"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["fold"](null)(d);
exports["Lift"]["T"]["form"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["form"](null)(d);
exports["Lift"]["T"]["fromBit"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["fromBit"](null)(d);
exports["Lift"]["T"]["guarded"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["guarded"](null)(d);
exports["Lift"]["T"]["join"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["join"](null)(d);
exports["Lift"]["T"]["neutral"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["neutral"](null)(d);
exports["Lift"]["T"]["number"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["number"](null)(d);
exports["Lift"]["T"]["term"] = a => b => c => d => e => f => z_jAgda_Cook["Interpret"]["term"](null)(d);
exports["Lift"]["hm"] = a => b => c => d => e => f => z_jAgda_Cook["map"](null)(null)(e);
exports["Lift"][
"_NameId 942 (ModuleNameHash 11429753939547743646)"
] = {};
exports["Lift"][
"_NameId 942 (ModuleNameHash 11429753939547743646)"
]["w"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_Cook["Interpret"]["term"](null)(c)(h)(j);
exports["Lift"][
"_NameId 942 (ModuleNameHash 11429753939547743646)"
]["f'"] = a => b => c => d => e => f => g => h => i => j => k => l => z_jAgda_Cook["Interpret"]["form"](null)(d)(i)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      z_jAgda_Cook["Interpret"]["number"](null)(d)(l)
    )(
      z_jAgda_Cook["map"](null)(null)(
        exports["Lift"]["hm"](null)(null)(null)(null)(e)(null)
      )(j)
) );
;export default exports;

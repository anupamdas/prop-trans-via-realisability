import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Mode"] = {};
exports["both"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(a,{"false": () => a,"true": () => b});
exports["termOK"] = a => b => (b[0] == "lit") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (b[0] == "var") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (b[0] == "succT") ? exports["termOK"](a)(b[1])
  : (b[0] == "half") ? (a[0] == "pw") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (a[0] == "cook") ? exports["termOK"](a)(b[1])
  : undefined
  : (b[0] == "dbl") ? exports["termOK"](a)(b[1])
  : (b[0] == "add") ? exports["both"](exports["termOK"](a)(b[1]))(exports["termOK"](a)(b[2]))
  : (b[0] == "mul") ? exports["both"](exports["termOK"](a)(b[1]))(exports["termOK"](a)(b[2]))
  : undefined;
exports["allowed"] = a => b => (b[0] == "top") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (b[0] == "bot") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (b[0] == "rel") ? (a[0] == "pw") ? exports["termOK"](a)(b[1])
  : (a[0] == "cook") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : undefined
  : (b[0] == "eq") ? exports["both"](exports["termOK"](a)(b[1]))(exports["termOK"](a)(b[2]))
  : (b[0] == "lt") ? exports["both"](exports["termOK"](a)(b[1]))(exports["termOK"](a)(b[2]))
  : (b[0] == "neg") ? exports["allowed"](a)(b[1])
  : (b[0] == "conj") ? exports["both"](exports["allowed"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : (b[0] == "disj") ? exports["both"](exports["allowed"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : (b[0] == "imp") ? exports["both"](exports["allowed"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : (b[0] == "allB") ? (a[0] == "pw") ? exports["both"](exports["termOK"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : (a[0] == "cook") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : undefined
  : (b[0] == "exB") ? (a[0] == "pw") ? exports["both"](exports["termOK"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : (a[0] == "cook") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : undefined
  : (b[0] == "allLen") ? (a[0] == "pw") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (a[0] == "cook") ? exports["both"](exports["termOK"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : undefined
  : (b[0] == "exLen") ? (a[0] == "pw") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (a[0] == "cook") ? exports["both"](exports["termOK"](a)(b[1]))(exports["allowed"](a)(b[2]))
  : undefined
  : undefined;
exports["pwTerm"] = a => (a[0] == "lit") ? z_jAgda_PW["Term"]["lit"](a[1])
  : (a[0] == "var") ? z_jAgda_PW["Term"]["var"](a[1])
  : (a[0] == "succT") ? z_jAgda_PW["Term"]["add"](z_jAgda_PW["Term"]["lit"](1n))(exports["pwTerm"](a[1]))
  : (a[0] == "half") ? z_jAgda_PW["Term"]["lit"](0n)
  : (a[0] == "dbl") ? z_jAgda_PW["Term"]["mul"](z_jAgda_PW["Term"]["lit"](2n))(exports["pwTerm"](a[1]))
  : (a[0] == "add") ? z_jAgda_PW["Term"]["add"](exports["pwTerm"](a[1]))(exports["pwTerm"](a[2]))
  : (a[0] == "mul") ? z_jAgda_PW["Term"]["mul"](exports["pwTerm"](a[1]))(exports["pwTerm"](a[2]))
  : undefined;
exports["cookTerm"] = a => (a[0] == "lit") ? z_jAgda_Cook["Term"]["lit"](a[1])
  : (a[0] == "var") ? z_jAgda_Cook["Term"]["var"](a[1])
  : (a[0] == "succT") ? z_jAgda_Cook["Term"]["succ"](exports["cookTerm"](a[1]))
  : (a[0] == "half") ? z_jAgda_Cook["Term"]["half"](exports["cookTerm"](a[1]))
  : (a[0] == "dbl") ? z_jAgda_Cook["Term"]["dbl"](exports["cookTerm"](a[1]))
  : (a[0] == "add") ? z_jAgda_Cook["Term"]["plus"](exports["cookTerm"](a[1]))(exports["cookTerm"](a[2]))
  : (a[0] == "mul") ? z_jAgda_Cook["Term"]["times"](exports["cookTerm"](a[1]))(exports["cookTerm"](a[2]))
  : undefined;
exports["pwFormula"] = a => (a[0] == "top") ? z_jAgda_PW["Formula"]["top"]
  : (a[0] == "bot") ? z_jAgda_PW["Formula"]["bot"]
  : (a[0] == "rel") ? z_jAgda_PW["Formula"]["rel"](exports["pwTerm"](a[1]))
  : (a[0] == "eq") ? z_jAgda_PW["Formula"]["eq"](exports["pwTerm"](a[1]))(exports["pwTerm"](a[2]))
  : (a[0] == "lt") ? z_jAgda_PW["Formula"]["lt"](exports["pwTerm"](a[1]))(exports["pwTerm"](a[2]))
  : (a[0] == "neg") ? z_jAgda_PW["Formula"]["neg"](exports["pwFormula"](a[1]))
  : (a[0] == "conj") ? z_jAgda_PW["Formula"]["conj"](exports["pwFormula"](a[1]))(exports["pwFormula"](a[2]))
  : (a[0] == "disj") ? z_jAgda_PW["Formula"]["disj"](exports["pwFormula"](a[1]))(exports["pwFormula"](a[2]))
  : (a[0] == "imp") ? z_jAgda_PW["Formula"]["imp"](exports["pwFormula"](a[1]))(exports["pwFormula"](a[2]))
  : (a[0] == "allB") ? z_jAgda_PW["Formula"]["allB"](exports["pwTerm"](a[1]))(exports["pwFormula"](a[2]))
  : (a[0] == "exB") ? z_jAgda_PW["Formula"]["exB"](exports["pwTerm"](a[1]))(exports["pwFormula"](a[2]))
  : (a[0] == "allLen") ? z_jAgda_PW["Formula"]["bot"]
  : (a[0] == "exLen") ? z_jAgda_PW["Formula"]["bot"]
  : undefined;
exports["cookFormula"] = a => (a[0] == "top") ? z_jAgda_Cook["Formula"]["top"]
  : (a[0] == "bot") ? z_jAgda_Cook["Formula"]["bot"]
  : (a[0] == "rel") ? z_jAgda_Cook["Formula"]["bot"]
  : (a[0] == "eq") ? z_jAgda_Cook["Formula"]["eq"](exports["cookTerm"](a[1]))(exports["cookTerm"](a[2]))
  : (a[0] == "lt") ? z_jAgda_Cook["Formula"]["lt"](exports["cookTerm"](a[1]))(exports["cookTerm"](a[2]))
  : (a[0] == "neg") ? z_jAgda_Cook["Formula"]["neg"](exports["cookFormula"](a[1]))
  : (a[0] == "conj") ? z_jAgda_Cook["Formula"]["conj"](exports["cookFormula"](a[1]))(exports["cookFormula"](a[2]))
  : (a[0] == "disj") ? z_jAgda_Cook["Formula"]["disj"](exports["cookFormula"](a[1]))(exports["cookFormula"](a[2]))
  : (a[0] == "imp") ? z_jAgda_Cook["Formula"]["imp"](exports["cookFormula"](a[1]))(exports["cookFormula"](a[2]))
  : (a[0] == "allB") ? z_jAgda_Cook["Formula"]["bot"]
  : (a[0] == "exB") ? z_jAgda_Cook["Formula"]["bot"]
  : (a[0] == "allLen") ? z_jAgda_Cook["Formula"]["allLen"](exports["cookTerm"](a[1]))(exports["cookFormula"](a[2]))
  : (a[0] == "exLen") ? z_jAgda_Cook["Formula"]["exLen"](exports["cookTerm"](a[1]))(exports["cookFormula"](a[2]))
  : undefined;
exports["Mode"]["pw"] = ["pw"];
exports["Mode"]["cook"] = ["cook"];

;export default exports;

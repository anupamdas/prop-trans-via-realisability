import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessNet  from "./jAgda.WitnessNet.mjs";
import z_jAgda_WitnessTemplate  from "./jAgda.WitnessTemplate.mjs";

const exports = {};

exports["Port"] = {};
exports["Located"] = {};
exports["Port"]["local"] = a => ["local",a];
exports["Port"]["external"] = a => ["external",a];
exports["portMeaning"] = a => b => c => (c[0] == "local") ? b(c[1])
  : (c[0] == "external") ? z_jAgda_WitnessNet["pinF"](c[1])
  : undefined;
exports["ports"] = a => b => c => d => exports["portMeaning"](null)(c)(b(d));
exports["raise"] = a => b => (b[0] == "local") ? exports["Port"]["local"](
    z_jAgda_Witness["Fin"]["next"](null)(b[1])
  )
  : (b[0] == "external") ? b
  : undefined;
exports["pop2"] = a => b => (b[0] == "first") ? z_jAgda_Witness["Fin"]["first"](null)
  : (b[0] == "next") ? z_jAgda_Witness["Fin"]["next"](null)(
    z_jAgda_Witness["Fin"]["next"](null)(
      z_jAgda_Witness["Fin"]["next"](null)(b[2])
  ) )
  : undefined;
exports["pop3"] = a => b => (b[0] == "first") ? z_jAgda_Witness["Fin"]["first"](null)
  : (b[0] == "next") ? z_jAgda_Witness["Fin"]["next"](null)(
    z_jAgda_Witness["Fin"]["next"](null)(
      z_jAgda_Witness["Fin"]["next"](null)(
        z_jAgda_Witness["Fin"]["next"](null)(b[2])
  ) ) )
  : undefined;
exports["formulaNet"] = a => b => c => (c[0] == "bot") ? z_jAgda_WitnessNet["Net"]["put"](
    z_jAgda_WitnessNet["Gate"]["source"](z_jAgda_WitnessNet["Pin"]["low"])
  )(
    z_jAgda_WitnessNet["Net"]["out"](d => d)
  )
  : (c[0] == "letter") ? (
    d => (d[0] == "local") ? z_jAgda_WitnessNet["Net"]["out"](
    exports[
    "_NameId 78 (ModuleNameHash 2735050540844058634)"
    ]["pushFin"](null)(null)(null)(null)(null)(d[1])
  )
  : (d[0] == "external") ? z_jAgda_WitnessNet["Net"]["put"](
    z_jAgda_WitnessNet["Gate"]["source"](d[1])
  )(
    z_jAgda_WitnessNet["Net"]["out"](e => e)
  )
  : undefined
  )(b(c[1]))
  : (c[0] == "_⇒_") ? z_jAgda_WitnessNet["link"](null)(null)(null)(exports["formulaNet"](null)(b)(c[1]))(
    z_jAgda_WitnessNet["link"](null)(null)(null)(
      exports["formulaNet"](null)(d => exports["raise"](null)(b(d)))(c[2])
    )(
      z_jAgda_WitnessNet["Net"]["put"](
        z_jAgda_WitnessNet["Gate"]["imp"](
          z_jAgda_Witness["Fin"]["next"](null)(z_jAgda_Witness["Fin"]["first"](null))
        )(z_jAgda_Witness["Fin"]["first"](null))
      )(
        z_jAgda_WitnessNet["Net"]["out"](exports["pop2"](null))
  ) ) )
  : (c[0] == "mux") ? z_jAgda_WitnessNet["link"](null)(null)(null)(exports["formulaNet"](null)(b)(c[1]))(
    z_jAgda_WitnessNet["link"](null)(null)(null)(
      exports["formulaNet"](null)(d => exports["raise"](null)(b(d)))(c[2])
    )(
      z_jAgda_WitnessNet["link"](null)(null)(null)(
        exports["formulaNet"](null)(
            d => exports["raise"](null)(exports["raise"](null)(b(d)))
        )(c[3])
      )(
        z_jAgda_WitnessNet["Net"]["put"](
          z_jAgda_WitnessNet["Gate"]["cond"](
            z_jAgda_Witness["Fin"]["next"](null)(
              z_jAgda_Witness["Fin"]["next"](null)(z_jAgda_Witness["Fin"]["first"](null))
          ) )(
            z_jAgda_Witness["Fin"]["next"](null)(z_jAgda_Witness["Fin"]["first"](null))
          )(z_jAgda_Witness["Fin"]["first"](null))
        )(
          z_jAgda_WitnessNet["Net"]["out"](exports["pop3"](null))
  ) ) ) )
  : undefined;
exports[
"_NameId 78 (ModuleNameHash 2735050540844058634)"
] = {};
exports[
"_NameId 78 (ModuleNameHash 2735050540844058634)"
]["pushFin"] = a => b => c => d => e => f => g => (g[0] == "first") ? f
  : (g[0] == "next") ? g[2]
  : undefined;
exports["Located"]["inPort"] = a => b => c => ["inPort",a,b,c];
exports["Located"]["onPin"] = a => b => c => ["onPin",a,b,c];
exports["raise-ok"] = a => b => c => d => e => f => g => (g[0] == "inPort") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    exports["Located"]["inPort"](null)(null)(null)
  )
  : (g[0] == "onPin") ? (h => i => agdaRTS.primSeq(h,i))(e)(
    exports["Located"]["onPin"](null)(null)(null)
  )
  : undefined;
exports["after"] = a => b => (b == 0n) ? z_jAgda_Witness["Fin"]["first"](null)
  : (
    c => z_jAgda_Witness["Fin"]["next"](null)(exports["after"](null)(c))
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(b)(1n)
  );
exports["skip"] = a => b => c => (b == 0n) ? z_jAgda_Witness["Fin"]["next"](null)(c)
  : (
    d => (c[0] == "first") ? z_jAgda_Witness["Fin"]["first"](null)
  : (c[0] == "next") ? z_jAgda_Witness["Fin"]["next"](null)(exports["skip"](null)(d)(c[2]))
  : undefined
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["rotate"] = a => b => c => (c[0] == "first") ? exports["after"](null)(b)
  : (c[0] == "next") ? exports["skip"](null)(b)(c[2])
  : undefined;
exports["prefix"] = a => b => c => c;
exports["rememberWord"] = a => b => c => d => (d[0] == "ε") ? z_jAgda_WitnessNet["Net"]["out"](e => e)
  : (d[0] == "_▸_") ? (
    e => z_jAgda_WitnessNet["link"](null)(null)(null)(exports["formulaNet"](null)(c)(d[2]))(
    z_jAgda_WitnessNet["link"](null)(null)(null)(
      exports["rememberWord"](null)(e)(f => exports["raise"](null)(c(f)))(d[3])
    )(
      z_jAgda_WitnessNet["Net"]["out"](exports["rotate"](null)(e))
  ) )
  )( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(b)(1n)
  )
  : undefined;
exports["wordNet"] = a => b => c => d => z_jAgda_WitnessNet["link"](null)(null)(null)(
    exports["rememberWord"](null)(b)(c)(d)
  )(
    z_jAgda_WitnessNet["Net"]["out"](e => e)
  );
exports["appendEnv"] = a => b => c => d => (c[0] == "ε") ? d
  : (c[0] == "_▸_") ? z_jAgda_WitnessNet["push"](null)(c[2])(
    exports["appendEnv"](null)(null)(c[3])(d)
  )
  : undefined;
exports[
"_NameId 742 (ModuleNameHash 2735050540844058634)"
] = {};
exports[
"_NameId 742 (ModuleNameHash 2735050540844058634)"
]["eq"] = a => b => c => d => e => f => g => (
    h => (h[0] == "local") ? exports["Located"]["inPort"](null)(null)(null)
  : (h[0] == "external") ? exports["Located"]["onPin"](null)(null)(null)
  : undefined
  )(c(g));

;export default exports;

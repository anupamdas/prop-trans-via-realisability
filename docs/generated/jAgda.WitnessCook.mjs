import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookArithmetic  from "./jAgda.CookArithmetic.mjs";
import z_jAgda_CookCorrect  from "./jAgda.CookCorrect.mjs";
import z_jAgda_CookNat  from "./jAgda.CookNat.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessSource  from "./jAgda.WitnessSource.mjs";

const exports = {};

exports["z"] = a => z_jAgda_Witness["Matrix"]["fixed"](z_jAgda_Witness["F"]["bot"]);
exports["o"] = a => z_jAgda_Witness["Matrix"]["_⇛_"](exports["z"](null))(exports["z"](null));
exports["inv"] = a => b => z_jAgda_Witness["Matrix"]["_⇛_"](b)(exports["z"](null));
exports["both"] = a => b => c => exports["inv"](null)(
    z_jAgda_Witness["Matrix"]["_⇛_"](b)(exports["inv"](null)(c))
  );
exports["either"] = a => b => c => z_jAgda_Witness["Matrix"]["_⇛_"](exports["inv"](null)(b))(c);
exports["parity"] = a => b => c => exports["both"](null)(exports["either"](null)(b)(c))(
    exports["inv"](null)(exports["both"](null)(b)(c))
  );
exports["ops"] = a => z_jAgda_Cook["kit"](exports["z"](null))(exports["o"](null))(exports["inv"](null))(exports["both"](null))(exports["either"](null))(exports["parity"](null));
exports[
"_NameId 60 (ModuleNameHash 18168505356839585459)"
] = {};
exports[
"_NameId 60 (ModuleNameHash 18168505356839585459)"
]["value"] = a => b => c => d => z_jAgda_Witness["eval"](b)(z_jAgda_Witness["at"](null)(d)(c));
exports["tab"] = a => b => c => (b == 0n) ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (
    d => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
    c(z_jAgda_Witness["Fin"]["first"](null))
  )(
    exports["tab"](null)(d)(
        e => c(
        z_jAgda_Witness["Fin"]["next"](null)(e)
  ) ) )
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["compileMatrix"] = a => b => c => z_jAgda_Cook["Interpret"]["form"](null)(exports["ops"](null))(b)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      exports["tab"](null)(a)(z_jAgda_Witness["Matrix"]["arg"])
    )(
      z_jAgda_Cook["map"](null)(null)(
        z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
      )(c)
  ) );
exports["wordValue"] = a => b => c => z_jAgda_CookArithmetic["value"](
    exports["tab"](null)(a)(
        d => z_jAgda_Witness["eval"](b)(z_jAgda_Witness["bit"](null)(c)(d))
  ) );
exports["paramValues"] = a => b => z_jAgda_Cook["map"](null)(null)(z_jAgda_CookArithmetic["value"])(
    z_jAgda_Cook["map"](null)(null)(
      z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["eval"](a))
    )(b)
  );
exports[
"_NameId 322 (ModuleNameHash 18168505356839585459)"
] = {};
exports[
"_NameId 322 (ModuleNameHash 18168505356839585459)"
]["f"] = a => b => c => d => e => f => z_jAgda_Witness["eval"](d)(z_jAgda_Witness["at"](null)(f)(e));
exports[
"_NameId 322 (ModuleNameHash 18168505356839585459)"
]["e"] = a => b => c => d => e => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
    exports["tab"](null)(a)(z_jAgda_Witness["Matrix"]["arg"])
  )(
    z_jAgda_Cook["map"](null)(null)(
      z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["Matrix"]["fixed"])
    )(c)
  );
exports[
"_NameId 322 (ModuleNameHash 18168505356839585459)"
]["e'"] = a => b => c => d => e => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
    exports["tab"](null)(a)(
        f => z_jAgda_Witness["eval"](d)(z_jAgda_Witness["bit"](null)(e)(f))
  ) )(
    z_jAgda_Cook["map"](null)(null)(
      z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["eval"](d))
    )(c)
  );
exports["liftTerm"] = a => (a[0] == "var") ? z_jAgda_Cook["Term"]["var"]( (
      b => c => agdaRTS.uprimIntegerPlus(b,c)
    )(1n)(a[1])
  )
  : (a[0] == "lit") ? a
  : (a[0] == "succ") ? z_jAgda_Cook["Term"]["succ"](exports["liftTerm"](a[1]))
  : (a[0] == "half") ? z_jAgda_Cook["Term"]["half"](exports["liftTerm"](a[1]))
  : (a[0] == "dbl") ? z_jAgda_Cook["Term"]["dbl"](exports["liftTerm"](a[1]))
  : (a[0] == "plus") ? z_jAgda_Cook["Term"]["plus"](exports["liftTerm"](a[1]))(exports["liftTerm"](a[2]))
  : (a[0] == "times") ? z_jAgda_Cook["Term"]["times"](exports["liftTerm"](a[1]))(exports["liftTerm"](a[2]))
  : undefined;
exports["boundedBody"] = a => b => z_jAgda_Cook["Formula"]["conj"](
    z_jAgda_Cook["Formula"]["neg"](
      z_jAgda_Cook["Formula"]["lt"](exports["liftTerm"](a))(z_jAgda_Cook["Term"]["var"](0n))
  ) )(b);
exports["arithmeticWitness"] = a => b => c => d => e => z_jAgda_WitnessSource["witnessTheorem"](null)(b)(
      f => exports["compileMatrix"](b)(exports["boundedBody"](c)(d))(e(f))
);
;export default exports;

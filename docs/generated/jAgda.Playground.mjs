import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Adapter  from "./jAgda.Adapter.mjs";
import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookShared  from "./jAgda.CookShared.mjs";
import z_jAgda_HilbertExamples  from "./jAgda.HilbertExamples.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWScript  from "./jAgda.PWScript.mjs";
import z_jAgda_ProofCook  from "./jAgda.ProofCook.mjs";
import z_jAgda_ProofInput  from "./jAgda.ProofInput.mjs";
import z_jAgda_ProofPW  from "./jAgda.ProofPW.mjs";
import z_jAgda_WitnessArithmeticDemo  from "./jAgda.WitnessArithmeticDemo.mjs";
import z_jAgda_WitnessDemo  from "./jAgda.WitnessDemo.mjs";
import z_jAgda_WitnessInput  from "./jAgda.WitnessInput.mjs";

const exports = {};

exports["formula"] = a => b => c => (
    d => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    d,
    {
      "false": () => z_jAgda_ProofInput["Result"]["bad"](
        "The formula uses a symbol outside the selected arithmetic language."
      ),
      "true": () => (a[0] == "pw") ? z_jAgda_ProofInput["Result"]["good"](
        z_jAgda_PW["render"](
          z_jAgda_PW["run"](z_jAgda_Adapter["pwFormula"](c))(b)
      ) )
      : (a[0] == "cook") ? z_jAgda_ProofInput["Result"]["good"](
        z_jAgda_Cook["render"](
          z_jAgda_CookShared["compileShared"](b)(z_jAgda_Adapter["cookFormula"](c))
      ) )
      : undefined
  } )
  )(z_jAgda_Adapter["allowed"](a)(c));
exports["allAllowed"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => z_jAgda_Agda_Builtin_Bool["Bool"]["true"],
      "_∷_": (c,d) => z_jAgda_Adapter["both"](z_jAgda_Adapter["allowed"](a)(c))(exports["allAllowed"](a)(d))
  } );
exports["emit"] = a => b => c => (c[0] == "checked") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c[1],
    {
      "[]": () => z_jAgda_ProofInput["Result"]["bad"]("Empty proof."),
      "_∷_": (d,e) => (
        f => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        f,
        {
          "false": () => z_jAgda_ProofInput["Result"]["bad"](
            "A proof line uses a symbol outside the selected arithmetic language."
          ),
          "true": () => (a[0] == "pw") ? z_jAgda_ProofInput["Result"]["good"](
            z_jAgda_HilbertExamples["trace"](
              z_jAgda_PW["run"](z_jAgda_Adapter["pwFormula"](d))(b)
            )(
              z_jAgda_ProofPW["compile"](b)(d)(e)(c[2])
          ) )
          : (a[0] == "cook") ? z_jAgda_ProofInput["Result"]["good"](
            z_jAgda_ProofCook["render"](b)(c[1])(c[2])
          )
          : undefined
      } )
      )(
        z_jAgda_Adapter["both"](z_jAgda_Adapter["allowed"](a)(d))(exports["allAllowed"](a)(e))
  ) } )
  : undefined;
exports["proof"] = a => b => c => (
    d => (d[0] == "good") ? exports["emit"](a)(b)(d[1])
  : (d[0] == "bad") ? d
  : undefined
  )(z_jAgda_ProofInput["check"](c));
exports["inductionDemo"] = z_jAgda_HilbertExamples["inductionTrace"];
exports["witnessDemo"] = z_jAgda_WitnessDemo["run"];
exports["arithmeticProof"] = z_jAgda_PWScript["run"];
exports["copyWitness"] = z_jAgda_WitnessArithmeticDemo["run"];

;export default exports;

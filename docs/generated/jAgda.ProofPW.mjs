import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Adapter  from "./jAgda.Adapter.mjs";
import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_Input  from "./jAgda.Input.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_ProofInput  from "./jAgda.ProofInput.mjs";

const exports = {};

exports["AtNumber"] = {};
exports["AtNumber"]["target"] = a => b => z_jAgda_PW["run"](z_jAgda_Adapter["pwFormula"](b))(a);
exports["AtNumber"]["rule"] = a => b => c => d => e => (d[0] == "axK") ? (c[0] == "imp") ? (f => g => agdaRTS.primSeq(f,g))(c[2])(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
      z_jAgda_Hilbert["Ax"]["K"](null)(null)
  ) )
  : undefined
  : (d[0] == "axS") ? (c[0] == "imp") ? (c[1][0] == "imp") ? (f => g => agdaRTS.primSeq(f,g))(c[1][2])(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
      z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
  ) )
  : undefined
  : undefined
  : (d[0] == "identity") ? (c[0] == "imp") ? z_jAgda_Hilbert["identity"](null)(
    z_jAgda_PW["translate"](z_jAgda_Adapter["pwFormula"](c[1]))(z_jAgda_PW["input"](a))
  )
  : undefined
  : (d[0] == "doubleNegation") ? (c[0] == "imp") ? (c[1][0] == "neg") ? (c[1][1][0] == "neg") ? z_jAgda_Hilbert["deduct"](null)(
    z_jAgda_PW["translate"](z_jAgda_Adapter["pwFormula"](c[1]))(z_jAgda_PW["input"](a))
  )(
    z_jAgda_PW["translate"](
      z_jAgda_Adapter["pwFormula"](c[1][1][1])
    )(z_jAgda_PW["input"](a))
  )(
    z_jAgda_Hilbert["_⊢_"]["mp"](
      z_jAgda_Hilbert["notP"](
        z_jAgda_Hilbert["notP"](
          z_jAgda_PW["translate"](
            z_jAgda_Adapter["pwFormula"](c[1][1][1])
          )(z_jAgda_PW["input"](a))
    ) ) )(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["DNE"](null))
    )(
      z_jAgda_Hilbert["deduct"](null)(
        z_jAgda_Hilbert["notP"](
          z_jAgda_PW["translate"](
            z_jAgda_Adapter["pwFormula"](c[1][1][1])
          )(z_jAgda_PW["input"](a))
      ) )(z_jAgda_PW["Prop"]["noP"])(
        z_jAgda_Hilbert["_⊢_"]["mp"](
          z_jAgda_PW["translate"](z_jAgda_Adapter["pwFormula"](c[1][1]))(z_jAgda_PW["input"](a))
        )(null)(
          z_jAgda_Hilbert["_⊢_"]["mp"](
            z_jAgda_PW["Prop"]["negP"](
              z_jAgda_PW["translate"](z_jAgda_Adapter["pwFormula"](c[1][1]))(z_jAgda_PW["input"](a))
          ) )(null)(
            z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["ne"](null))
          )(
            z_jAgda_Hilbert["_⊢_"]["hyp"](null)(
              z_jAgda_Hilbert["_∈_"]["there"](null)(null)(z_jAgda_Hilbert["_∈_"]["here"](null))
        ) ) )(
          z_jAgda_Hilbert["_⊢_"]["mp"](
            z_jAgda_Hilbert["notP"](
              z_jAgda_PW["translate"](
                z_jAgda_Adapter["pwFormula"](c[1][1][1])
              )(z_jAgda_PW["input"](a))
          ) )(null)(
            z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["ni"](null))
          )(
            z_jAgda_Hilbert["_⊢_"]["hyp"](null)(z_jAgda_Hilbert["_∈_"]["here"](null))
  ) ) ) ) )
  : undefined
  : undefined
  : undefined
  : (d[0] == "reflexivity") ? (f => g => agdaRTS.primSeq(f,g))(c)(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  )
  : (d[0] == "apply") ? z_jAgda_Hilbert["_⊢_"]["mp"](
    z_jAgda_PW["translate"](z_jAgda_Adapter["pwFormula"](d[1]))(z_jAgda_PW["input"](a))
  )(null)(
    e(z_jAgda_Input["Form"]["imp"](d[1])(c))(d[3])
  )(e(d[1])(d[4]))
  : undefined;
exports["AtNumber"]["line"] = a => b => c => d => e => (d[0] == "extend") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "_∷_": (f,g) => (e[0] == "here") ? exports["AtNumber"]["rule"](a)(null)(c)(d[4])(
          h => exports["AtNumber"]["line"](a)(g)(h)(d[3])
      )
      : (e[0] == "there") ? exports["AtNumber"]["line"](a)(g)(c)(d[3])(e[3])
      : undefined
  } )
  : undefined;
exports["compile"] = a => b => c => d => exports["AtNumber"]["line"](a)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](b)(c)
  )(b)(d)(
    z_jAgda_ProofInput["At"]["here"](null)
);
;export default exports;

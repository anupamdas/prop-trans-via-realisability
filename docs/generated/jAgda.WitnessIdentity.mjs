import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookCorrect  from "./jAgda.CookCorrect.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessCook  from "./jAgda.WitnessCook.mjs";
import z_jAgda_WitnessFinite  from "./jAgda.WitnessFinite.mjs";
import z_jAgda_WitnessIndexed  from "./jAgda.WitnessIndexed.mjs";
import z_jAgda_WitnessNet  from "./jAgda.WitnessNet.mjs";
import z_jAgda_WitnessSource  from "./jAgda.WitnessSource.mjs";

const exports = {};

exports["EqualityAxiom"] = {};
exports["nn"] = a => b => c => z_jAgda_Witness["ded"](null)(z_jAgda_Witness["neg"](b))(z_jAgda_Witness["F"]["bot"])(
    z_jAgda_Witness["Der"]["_·_"](b)(null)(
      z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
    )(
      z_jAgda_Witness["wk"](null)(b)(null)(c)
  ) );
exports["bothI"] = a => b => c => d => e => z_jAgda_Witness["ded"](null)(
    z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["neg"](c))
  )(z_jAgda_Witness["F"]["bot"])(
    z_jAgda_Witness["Der"]["_·_"](c)(null)(
      z_jAgda_Witness["Der"]["_·_"](b)(null)(
        z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
      )(
        z_jAgda_Witness["wk"](null)(b)(null)(d)
    ) )(
      z_jAgda_Witness["wk"](null)(c)(null)(e)
  ) );
exports["bothFalseR"] = a => b => c => d => z_jAgda_Witness["ded"](null)(
    z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"])(b)(c)
  )(z_jAgda_Witness["F"]["bot"])(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["neg"](c))
    )(null)(
      z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
    )(
      z_jAgda_Witness["under"](null)(z_jAgda_Witness["neg"](c))(null)(
        z_jAgda_Witness["wk"](null)(z_jAgda_Witness["neg"](c))(null)(d)
  ) ) );
exports["bothFalseL"] = a => b => c => d => z_jAgda_Witness["ded"](null)(
    z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"])(b)(c)
  )(z_jAgda_Witness["F"]["bot"])(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["neg"](c))
    )(null)(
      z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
    )(
      z_jAgda_Witness["ded"](null)(b)(z_jAgda_Witness["neg"](c))(
        z_jAgda_Witness["under"](null)(z_jAgda_Witness["F"]["bot"])(null)(
          z_jAgda_Witness["Der"]["_·_"](b)(null)(
            z_jAgda_Witness["wk"](null)(
              z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["F"]["bot"])
            )(null)(
              z_jAgda_Witness["wk"](null)(
                z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["F"]["bot"])
              )(null)(d)
          ) )(
            z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
  ) ) ) ) );
exports["orFalse"] = a => b => c => d => e => z_jAgda_Witness["ded"](null)(
    z_jAgda_Cook["BitOps"]["either"](z_jAgda_WitnessFinite["symOps"])(b)(c)
  )(z_jAgda_Witness["F"]["bot"])(
    z_jAgda_Witness["Der"]["_·_"](c)(null)(
      z_jAgda_Witness["wk"](null)(
        z_jAgda_Witness["F"]["_⇒_"](c)(z_jAgda_Witness["F"]["bot"])
      )(null)(e)
    )(
      z_jAgda_Witness["Der"]["_·_"](z_jAgda_Witness["neg"](b))(null)(
        z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
      )(
        z_jAgda_Witness["wk"](null)(z_jAgda_Witness["neg"](b))(null)(d)
  ) ) );
exports["xorSelf"] = a => b => z_jAgda_Witness["Der"]["_·_"](
    z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](b))(
      z_jAgda_Witness["neg"](
        z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(b)(b)
  ) ) )(null)(
    z_jAgda_Witness["Der"]["_·_"](
      z_jAgda_Witness["F"]["_⇒_"](b)(
        z_jAgda_Witness["neg"](
          z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(b)(b)
    ) ) )(null)(
      z_jAgda_Witness["Der"]["ax"](null)(
        z_jAgda_Witness["Axiom"]["cases"](null)(null)
    ) )(
      z_jAgda_Witness["ded"](null)(b)(
        z_jAgda_Witness["neg"](
          z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(b)(b)
      ) )(
        exports[
        "_NameId 96 (ModuleNameHash 15516636134801507922)"
        ]["positive"](null)(b)
  ) ) )(
    z_jAgda_Witness["ded"](null)(z_jAgda_Witness["neg"](b))(
      z_jAgda_Witness["neg"](
        z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(b)(b)
    ) )(
      exports[
      "_NameId 96 (ModuleNameHash 15516636134801507922)"
      ]["negative"](null)(b)
  ) );
exports[
"_NameId 96 (ModuleNameHash 15516636134801507922)"
] = {};
exports[
"_NameId 96 (ModuleNameHash 15516636134801507922)"
]["positive"] = a => b => exports["bothFalseR"](null)(
    z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](b))(b)
  )(
    z_jAgda_Witness["neg"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["neg"](b))
  ) ) )(
    exports["nn"](null)(
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["neg"](b))
    ) )(
      exports["bothI"](null)(b)(b)(
        z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
      )(
        z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
  ) ) );
exports[
"_NameId 96 (ModuleNameHash 15516636134801507922)"
]["negative"] = a => b => exports["bothFalseL"](null)(
    z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](b))(b)
  )(
    z_jAgda_Witness["neg"](
      z_jAgda_Witness["neg"](
        z_jAgda_Witness["F"]["_⇒_"](b)(z_jAgda_Witness["neg"](b))
  ) ) )(
    exports["orFalse"](null)(b)(b)(
      z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
    )(
      z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
  ) );
exports["eqSelf"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => z_jAgda_Witness["ident"](null)(
        z_jAgda_Cook["Word"]["any"](null)(
          z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
          )(
              c => z_jAgda_Witness["F"]["_⇒_"](c)(z_jAgda_Witness["F"]["bot"])
          )(
              c => d => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](c)(z_jAgda_Witness["neg"](d))
          ) )(
              c => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](c))
          )(
              c => d => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](c))(d)
              )(
                z_jAgda_Witness["neg"](
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["neg"](
                      z_jAgda_Witness["F"]["_⇒_"](c)(z_jAgda_Witness["neg"](d))
        ) ) ) ) ) ) )(b)
      ),
      "_∷_": (c,d) => exports["bothI"](null)(
        z_jAgda_Witness["neg"](
          z_jAgda_Witness["neg"](
            z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](c))(c)
            )(
              z_jAgda_Witness["neg"](
                z_jAgda_Witness["neg"](
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["F"]["_⇒_"](c)(z_jAgda_Witness["neg"](c))
      ) ) ) ) ) ) )(
        z_jAgda_Cook["Word"]["eqW"](null)(
          z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
          )(z_jAgda_Witness["neg"])(
              e => f => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["neg"](f))
          ) )(
              e => z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](e))
          )(
              e => f => z_jAgda_Witness["neg"](
              z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["neg"](e))(f)
              )(
                z_jAgda_Witness["neg"](
                  z_jAgda_Witness["neg"](
                    z_jAgda_Witness["neg"](
                      z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["neg"](f))
        ) ) ) ) ) ) )(d)(d)
      )(exports["xorSelf"](null)(c))(exports["eqSelf"](null)(d))
  } );
exports["borrowSelf"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => d,
      "_∷_": (e,f) => exports["borrowSelf"](null)(
        z_jAgda_Cook["BitOps"]["either"](z_jAgda_WitnessFinite["symOps"])(
          z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"])(
            z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(e)
          )(e)
        )(
          z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"])(
            z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(
              z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(e)(e)
          ) )(b)
      ) )(f)(
        exports["orFalse"](null)(
          z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"])(
            z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(e)
          )(e)
        )(
          z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"])(
            z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(
              z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(e)(e)
          ) )(b)
        )(
          exports["nn"](null)(
            z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(e)
            )(z_jAgda_Witness["neg"](e))
          )(
            z_jAgda_Witness["ident"](null)(
              z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(e)
        ) ) )(
          exports["bothFalseR"](null)(
            z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"])(
              z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"])(e)(e)
          ) )(b)(d)
  ) ) } );
exports["envWord"] = a => b => z_jAgda_WitnessCook["tab"](null)(a)(z_jAgda_Witness["bit"](null)(b));
exports["arith"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => exports["bothI"](null)(
        z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
      )(
        z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
      )(
        z_jAgda_Witness["ident"](null)(z_jAgda_Witness["F"]["bot"])
      )(
        z_jAgda_Witness["ident"](null)(z_jAgda_Witness["F"]["bot"])
      ),
      "_∷_": (c,d) => exports["bothI"](null)(
        z_jAgda_Witness["F"]["_⇒_"](
          z_jAgda_Cook["Word"]["borrow"](null)(
            z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
              z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
            )(
                e => z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["F"]["bot"])
            )(
                e => f => z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](e)(
                  z_jAgda_Witness["F"]["_⇒_"](f)(z_jAgda_Witness["F"]["bot"])
              ) )(z_jAgda_Witness["F"]["bot"])
            )(
                e => z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["F"]["bot"])
            ) )(
                e => f => z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](
                    z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["F"]["bot"])
                  )(f)
                )(
                  z_jAgda_Witness["F"]["_⇒_"](
                    z_jAgda_Witness["F"]["_⇒_"](
                      z_jAgda_Witness["F"]["_⇒_"](
                        z_jAgda_Witness["F"]["_⇒_"](e)(
                          z_jAgda_Witness["F"]["_⇒_"](f)(z_jAgda_Witness["F"]["bot"])
                      ) )(z_jAgda_Witness["F"]["bot"])
                    )(z_jAgda_Witness["F"]["bot"])
                  )(z_jAgda_Witness["F"]["bot"])
              ) )(z_jAgda_Witness["F"]["bot"])
          ) )(z_jAgda_Witness["F"]["bot"])(c)(c)
        )(z_jAgda_Witness["F"]["bot"])
      )(
        z_jAgda_Cook["Word"]["eqW"](null)(
          z_jAgda_Cook["kit"](z_jAgda_Witness["F"]["bot"])(
            z_jAgda_Witness["F"]["_⇒_"](z_jAgda_Witness["F"]["bot"])(z_jAgda_Witness["F"]["bot"])
          )(
              e => z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["F"]["bot"])
          )(
              e => f => z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](e)(
                z_jAgda_Witness["F"]["_⇒_"](f)(z_jAgda_Witness["F"]["bot"])
            ) )(z_jAgda_Witness["F"]["bot"])
          )(
              e => z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["F"]["bot"])
          ) )(
              e => f => z_jAgda_Witness["F"]["_⇒_"](
              z_jAgda_Witness["F"]["_⇒_"](
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](e)(z_jAgda_Witness["F"]["bot"])
                )(f)
              )(
                z_jAgda_Witness["F"]["_⇒_"](
                  z_jAgda_Witness["F"]["_⇒_"](
                    z_jAgda_Witness["F"]["_⇒_"](
                      z_jAgda_Witness["F"]["_⇒_"](e)(
                        z_jAgda_Witness["F"]["_⇒_"](f)(z_jAgda_Witness["F"]["bot"])
                    ) )(z_jAgda_Witness["F"]["bot"])
                  )(z_jAgda_Witness["F"]["bot"])
                )(z_jAgda_Witness["F"]["bot"])
            ) )(z_jAgda_Witness["F"]["bot"])
        ) )(c)(c)
      )(
        exports["borrowSelf"](null)(z_jAgda_Witness["F"]["bot"])(c)(
          z_jAgda_Witness["ident"](null)(z_jAgda_Witness["F"]["bot"])
      ) )(exports["eqSelf"](null)(c))
  } );
exports["realised"] = a => b => c => d => z_jAgda_WitnessSource["up"](exports["arith"](null)(c));
exports["G"] = {};
exports["G"]["both"] = z_jAgda_Cook["BitOps"]["both"](z_jAgda_WitnessFinite["symOps"]);
exports["G"]["either"] = z_jAgda_Cook["BitOps"]["either"](z_jAgda_WitnessFinite["symOps"]);
exports["G"]["invB"] = z_jAgda_Cook["BitOps"]["invB"](z_jAgda_WitnessFinite["symOps"]);
exports["G"]["o"] = z_jAgda_Cook["BitOps"]["o"](z_jAgda_WitnessFinite["symOps"]);
exports["G"]["parity"] = z_jAgda_Cook["BitOps"]["parity"](z_jAgda_WitnessFinite["symOps"]);
exports["G"]["z"] = z_jAgda_Cook["BitOps"]["z"](z_jAgda_WitnessFinite["symOps"]);
exports["Bits"] = {};
exports["Bits"]["addCarry"] = z_jAgda_Cook["Word"]["addCarry"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["Bits"]["any"] = z_jAgda_Cook["Word"]["any"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["Bits"]["borrow"] = z_jAgda_Cook["Word"]["borrow"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["Bits"]["eqW"] = z_jAgda_Cook["Word"]["eqW"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["Bits"]["guard"] = z_jAgda_Cook["Word"]["guard"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["Bits"]["mulW"] = z_jAgda_Cook["Word"]["mulW"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["Bits"]["plusW"] = z_jAgda_Cook["Word"]["plusW"](null)(z_jAgda_WitnessFinite["symOps"]);
exports["t"] = z_jAgda_Cook["Term"]["var"](0n);
exports["c"] = z_jAgda_Cook["Formula"]["eq"](z_jAgda_Cook["Term"]["var"](0n))(z_jAgda_Cook["Term"]["var"](1n));
exports["v"] = z_jAgda_Cook["Term"]["var"](0n);
exports["EqualityAxiom"]["copy"] = ["copy"];
exports["source"] = z_jAgda_WitnessFinite["Proof"]["gen"](null)(
    z_jAgda_WitnessFinite["Proof"]["MP"](
      z_jAgda_WitnessFinite["Form"]["matrixAt"](exports["t"])(exports["c"])(exports["v"])
    )(null)(
      z_jAgda_WitnessFinite["Proof"]["witnessIntro"](null)(null)(null)
    )(
      z_jAgda_WitnessFinite["Proof"]["extra"](null)(null)
  ) );
exports["compileCopy"] = z_jAgda_WitnessIndexed["compile"](null)(exports["t"])(exports["c"])(exports["realised"])(exports["source"]);

;export default exports;

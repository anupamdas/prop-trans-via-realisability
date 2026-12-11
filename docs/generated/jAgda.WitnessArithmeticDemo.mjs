import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";
import z_jAgda_WitnessCook  from "./jAgda.WitnessCook.mjs";
import z_jAgda_WitnessIdentity  from "./jAgda.WitnessIdentity.mjs";
import z_jAgda_WitnessIndexed  from "./jAgda.WitnessIndexed.mjs";
import z_jAgda_WitnessNet  from "./jAgda.WitnessNet.mjs";

const exports = {};

exports["index"] = a => b => (b[0] == "first") ? 0n
  : (b[0] == "next") ? (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(1n)(exports["index"](null)(b[2]))
  : undefined;
exports["wire"] = a => b => exports["_&_"]("g")(
    z_jAgda_Agda_Builtin_String["primShowNat"](
      z_jAgda_Agda_Builtin_Nat["_-_"](a)( (
          c => d => agdaRTS.uprimIntegerPlus(c,d)
        )(1n)(exports["index"](null)(b))
  ) ) );
exports["gate"] = a => b => (b[0] == "source") ? (b[1][0] == "low") ? "0"
  : (b[1][0] == "high") ? "1"
  : (b[1][0] == "pin") ? exports["_&_"]("x[")(
    exports["_&_"](
      z_jAgda_Agda_Builtin_String["primShowNat"](b[1][1])
    )("]")
  )
  : undefined
  : (b[0] == "imp") ? exports["_&_"]("(")(
    exports["_&_"](exports["wire"](a)(b[1]))(
      exports["_&_"](" → ")(
        exports["_&_"](exports["wire"](a)(b[2]))(")")
  ) ) )
  : (b[0] == "cond") ? exports["_&_"]("if(")(
    exports["_&_"](exports["wire"](a)(b[1]))(
      exports["_&_"](", ")(
        exports["_&_"](exports["wire"](a)(b[2]))(
          exports["_&_"](", ")(
            exports["_&_"](exports["wire"](a)(b[3]))(")")
  ) ) ) ) )
  : undefined;
exports["comma"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => "",
      "_∷_": (b,c) => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        c,
        {
          "[]": () => b,
          "_∷_": (d,e) => exports["_&_"](b)(
            exports["_&_"](", ")(exports["comma"](c))
  ) } ) } );
exports["showPrefix"] = a => b => c => d => (c == 0n) ? ""
  : (
    e => (d[0] == "out") ? ""
  : (d[0] == "put") ? exports["_&_"]("g")(
    exports["_&_"](
      z_jAgda_Agda_Builtin_String["primShowNat"](a)
    )(
      exports["_&_"](" = ")(
        exports["_&_"](exports["gate"](a)(d[1]))(
          exports["_&_"]("\n")(
            exports["showPrefix"]( (
                f => g => agdaRTS.uprimIntegerPlus(f,g)
              )(1n)(a)
            )(null)(e)(d[2])
  ) ) ) ) )
  : undefined
  )( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(c)(1n)
  );
exports["outputs"] = a => b => c => (c[0] == "out") ? exports["comma"](
    z_jAgda_WitnessCook["tab"](null)(b)(d => exports["wire"](a)(c[1](d)))
  )
  : (c[0] == "put") ? exports["outputs"]( (
      d => e => agdaRTS.uprimIntegerPlus(d,e)
    )(1n)(a)
  )(b)(c[2])
  : undefined;
exports["render"] = a => b => c => exports["_&_"](
    "Arithmetic theorem\n  ∀x ∃y ≤ x. y = x\n\n"
  )(
    exports["_&_"](
      "Source proof\n  1. At y = x, prove y ≤ x and y = x by ripple-borrow and bitwise reflexivity.\n"
    )(
      exports["_&_"](
        "  2. Apply bounded witness introduction.\n  3. Generalise over x.\n\n"
      )(
        exports["_&_"]("Witness width: ")(
          exports["_&_"](
            z_jAgda_Agda_Builtin_String["primShowNat"](b)
          )(
            exports["_&_"]("\n")(
              exports["_&_"]("Extracted gates: ")(
                exports["_&_"](
                  z_jAgda_Agda_Builtin_String["primShowNat"](
                    z_jAgda_WitnessNet["size"](null)(null)(c)
                ) )(
                  exports["_&_"]("\n")(
                    exports["_&_"](
                      "Output wires (least-significant bit first): ["
                    )(
                      exports["_&_"](exports["outputs"](0n)(a)(c))(
                        exports["_&_"]("]\n\n")(
                          exports["_&_"]("Gate listing (first 80 gates)\n")(
                            exports["showPrefix"](0n)(null)(80n)(c)
  ) ) ) ) ) ) ) ) ) ) ) ) );
exports["run"] = a => exports["render"](
    z_jAgda_WitnessIndexed["width"](z_jAgda_WitnessIdentity["t"])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["F"]["letter"])(z_jAgda_Cook["indices"](0n)(a))
      )(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) )(a)(
    z_jAgda_Agda_Builtin_Sigma["Σ"]["fst"](
      z_jAgda_WitnessIdentity["compileCopy"](
        z_jAgda_Cook["map"](null)(null)(z_jAgda_Witness["F"]["letter"])(z_jAgda_Cook["indices"](0n)(a))
  ) ) );
exports["_&_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];

;export default exports;

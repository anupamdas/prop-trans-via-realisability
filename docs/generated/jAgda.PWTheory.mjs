import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_NumericAxioms  from "./jAgda.NumericAxioms.mjs";
import z_jAgda_NumericSyntax  from "./jAgda.NumericSyntax.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWBridge  from "./jAgda.PWBridge.mjs";

const exports = {};

exports["compilePW"] = z_jAgda_PWBridge["translate-derivation"](null)(
    z_jAgda_NumericSyntax["numeric-sound"]
  );
exports["bounded-predecessor"] = z_jAgda_PWBridge["Derivation"]["genS"](null)(
    z_jAgda_PWBridge["Derivation"]["numericalS"](null)(
      z_jAgda_NumericSyntax["Numeric"]["pred"]
  ) );
exports["predecessor-proof"] = exports["compilePW"](z_jAgda_NumericAxioms["predecessor"])(exports["bounded-predecessor"]);
exports["unbounded-cut"] = z_jAgda_PWBridge["Derivation"]["mpS"](
    z_jAgda_PWBridge["First"]["all"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PWBridge["reflexive"](z_jAgda_PW["Term"]["var"](0n))
  ) ) )(null)(
    z_jAgda_PWBridge["Derivation"]["mpS"](
      z_jAgda_PWBridge["First"]["all"](
        z_jAgda_PWBridge["First"]["bounded"](z_jAgda_NumericAxioms["predecessor"])
    ) )(null)(
      z_jAgda_PWBridge["Derivation"]["kS"](null)(null)
    )(exports["bounded-predecessor"])
  )(
    z_jAgda_PWBridge["induction-example"](null)
  );
exports["oracle-congruence"] = z_jAgda_PWBridge["Derivation"]["equalityS"](
    z_jAgda_PWBridge["First"]["bounded"](
      z_jAgda_PW["Formula"]["rel"](z_jAgda_PW["Term"]["var"](0n))
) );
;export default exports;

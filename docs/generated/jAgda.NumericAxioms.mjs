import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertSource  from "./jAgda.HilbertSource.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Numeric"] = {};
exports["succT"] = a => z_jAgda_PW["Term"]["add"](z_jAgda_PW["Term"]["lit"](1n))(a);
exports["Numeric"]["nonzero"] = a => ["nonzero",a];
exports["Numeric"]["injective"] = a => b => ["injective",a,b];
exports["Numeric"]["add-zero"] = a => ["add-zero",a];
exports["Numeric"]["add-succ"] = a => b => ["add-succ",a,b];
exports["Numeric"]["mul-zero"] = a => ["mul-zero",a];
exports["Numeric"]["mul-succ"] = a => b => ["mul-succ",a,b];
exports["Numeric"]["below-zero"] = a => ["below-zero",a];
exports["Numeric"]["zero-below-succ"] = a => ["zero-below-succ",a];
exports["Numeric"]["lt-succ-elim"] = a => b => ["lt-succ-elim",a,b];
exports["Numeric"]["lt-succ-intro"] = a => b => ["lt-succ-intro",a,b];
exports["eq-proof"] = a => b => c => d => z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"]);
exports["last"] = a => (a == 0n) ? z_jAgda_Hilbert["Fin"]["fz"](null)
  : (
    b => z_jAgda_Hilbert["Fin"]["fs"](null)(exports["last"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["pred-at"] = a => b => c => d => e => f => g => h => (a == 0n) ? z_jAgda_Hilbert["weaken"](null)(null)(z_jAgda_PW["Prop"]["noP"])(g)(
    e(c)(i => j => j)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  ) )
  : (
    i => h(f)(j => k => k)(exports["last"](i))(f)(j => k => k)(
    exports["eq-proof"](null)(null)(null)(null)
  )
  )( (
      i => j => agdaRTS.uprimIntegerMinus(i,j)
    )(a)(1n)
  );
exports["numeric-sound"] = a => b => c => d => (b[0] == "nonzero") ? (e => f => g => g)
  : (b[0] == "injective") ? (e => f => g => g)
  : (b[0] == "pred") ? (
    e => exports["pred-at"](c(0n))(null)(e)
  )
  : (b[0] == "add-zero") ? exports["eq-proof"](null)(null)(null)(null)
  : (b[0] == "add-succ") ? exports["eq-proof"](null)(null)(null)(null)
  : (b[0] == "mul-zero") ? exports["eq-proof"](null)(null)(null)(null)
  : (b[0] == "mul-succ") ? exports["eq-proof"](null)(null)(null)(null)
  : (b[0] == "below-zero") ? (e => f => g => g)
  : (b[0] == "zero-below-succ") ? z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  : (b[0] == "lt-succ-elim") ? (e => f => g => g)
  : (b[0] == "lt-succ-intro") ? (e => f => g => g)
  : undefined;
exports["Z"] = z_jAgda_PW["Term"]["lit"](0n);
exports["x"] = z_jAgda_PW["Term"]["var"](0n);
exports["y"] = z_jAgda_PW["Term"]["var"](1n);
exports["predecessor"] = z_jAgda_PW["Formula"]["disj"](
    z_jAgda_PW["Formula"]["eq"](exports["x"])(exports["Z"])
  )(
    z_jAgda_PW["Formula"]["exB"](exports["x"])(
      z_jAgda_PW["Formula"]["eq"](exports["succT"](exports["x"]))(exports["y"])
  ) );
exports["Numeric"]["pred"] = ["pred"];

;export default exports;

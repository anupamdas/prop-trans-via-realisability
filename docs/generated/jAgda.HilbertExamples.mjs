import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertSource  from "./jAgda.HilbertSource.mjs";
import z_jAgda_HilbertTrace  from "./jAgda.HilbertTrace.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["EmptyTheory"] = {};
exports["noAxiom"] = a => b => undefined;
exports["idProof"] = a => b => c => z_jAgda_HilbertSource["Proof"]["mpRule"](null)(
    z_jAgda_HilbertSource["_implies_"](c)(
      z_jAgda_HilbertSource["_implies_"](c)(c)
  ) )(null)(
    z_jAgda_HilbertSource["Proof"]["mpRule"](null)(
      z_jAgda_HilbertSource["_implies_"](c)(
        z_jAgda_HilbertSource["_implies_"](
          z_jAgda_HilbertSource["_implies_"](c)(c)
        )(c)
    ) )(null)(
      z_jAgda_HilbertSource["Proof"]["sRule"](null)(c)(
        z_jAgda_HilbertSource["_implies_"](c)(c)
      )(c)
    )(
      z_jAgda_HilbertSource["Proof"]["kRule"](null)(c)(
        z_jAgda_HilbertSource["_implies_"](c)(c)
  ) ) )(
    z_jAgda_HilbertSource["Proof"]["kRule"](null)(c)(c)
  );
exports[
"_NameId 26 (ModuleNameHash 4367328400897211472)"
] = {};
exports[
"_NameId 26 (ModuleNameHash 4367328400897211472)"
]["nextAtom"] = a => z_jAgda_Hilbert["F"]["ground"](
    z_jAgda_PW["Prop"]["atomP"]( (
        b => c => agdaRTS.uprimIntegerPlus(b,c)
      )(1n)(a(0n))
  ) );
exports[
"_NameId 26 (ModuleNameHash 4367328400897211472)"
]["prev"] = a => z_jAgda_Hilbert["F"]["_⊃_"](
    z_jAgda_Hilbert["F"]["ground"](z_jAgda_PW["Prop"]["atomP"](a(0n)))
  )(
    z_jAgda_Hilbert["F"]["ground"](z_jAgda_PW["Prop"]["atomP"](a(0n)))
  );
exports["inductionTrace"] = a => z_jAgda_HilbertTrace["renderProof"](
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(z_jAgda_PW["run"](exports["body"])(a))(exports["inductionProof"](a));
exports["trace"] = a => z_jAgda_HilbertTrace["renderProof"](
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(a);
exports["body"] = z_jAgda_PW["Formula"]["imp"](
    z_jAgda_PW["Formula"]["rel"](z_jAgda_PW["Term"]["var"](0n))
  )(
    z_jAgda_PW["Formula"]["rel"](z_jAgda_PW["Term"]["var"](0n))
  );
exports[
"_NameId 26 (ModuleNameHash 4367328400897211472)"
]["next"] = z_jAgda_HilbertSource["_implies_"](
    exports[
    "_NameId 26 (ModuleNameHash 4367328400897211472)"
    ]["nextAtom"]
  )(
    exports[
    "_NameId 26 (ModuleNameHash 4367328400897211472)"
    ]["nextAtom"]
  );
exports["example"] = z_jAgda_HilbertSource["Proof"]["mpRule"](null)(
      a => z_jAgda_Hilbert["F"]["every"](
        b => z_jAgda_Hilbert["F"]["_⊃_"](
        z_jAgda_Hilbert["embed"](exports["body"])(z_jAgda_PW["extend"](b)(a))
      )(
        z_jAgda_Hilbert["embed"](exports["body"])(
          z_jAgda_PW["extend"]( (
              c => d => agdaRTS.uprimIntegerPlus(c,d)
            )(1n)(b)
          )(a)
  ) ) ) )(null)(
    z_jAgda_HilbertSource["Proof"]["mpRule"](null)(
        a => z_jAgda_Hilbert["embed"](exports["body"])(z_jAgda_PW["extend"](0n)(a))
    )(null)(
      z_jAgda_HilbertSource["Proof"]["indRule"](null)(exports["body"])
    )(
      exports["idProof"](null)(null)(
          a => z_jAgda_Hilbert["F"]["ground"](z_jAgda_PW["Prop"]["atomP"](0n))
  ) ) )(
    z_jAgda_HilbertSource["Proof"]["genRule"](null)(
      z_jAgda_HilbertSource["_implies_"](
        exports[
        "_NameId 26 (ModuleNameHash 4367328400897211472)"
        ]["prev"]
      )(
        exports[
        "_NameId 26 (ModuleNameHash 4367328400897211472)"
        ]["next"]
    ) )(
      z_jAgda_HilbertSource["Proof"]["mpRule"](null)(
        exports[
        "_NameId 26 (ModuleNameHash 4367328400897211472)"
        ]["next"]
      )(null)(
        z_jAgda_HilbertSource["Proof"]["kRule"](null)(
          exports[
          "_NameId 26 (ModuleNameHash 4367328400897211472)"
          ]["next"]
        )(
          exports[
          "_NameId 26 (ModuleNameHash 4367328400897211472)"
          ]["prev"]
      ) )(
        exports["idProof"](null)(null)(
          exports[
          "_NameId 26 (ModuleNameHash 4367328400897211472)"
          ]["nextAtom"]
  ) ) ) );
exports["inductionProof"] = z_jAgda_HilbertSource["compile"](null)(exports["noAxiom"])(exports["body"])(exports["example"]);

;export default exports;

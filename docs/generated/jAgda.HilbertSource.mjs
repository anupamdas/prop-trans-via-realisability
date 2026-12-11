import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Proof"] = {};
exports["_implies_"] = a => b => c => z_jAgda_Hilbert["F"]["_⊃_"](a(c))(b(c));
exports["tail"] = a => b => a( (
      c => d => agdaRTS.uprimIntegerPlus(c,d)
    )(1n)(b)
  );
exports["liftJ"] = a => b => a(exports["tail"](b));
exports["liftΓ"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => a,
      "_∷_": (b,c) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](exports["liftJ"](b))(exports["liftΓ"](c))
  } );
exports["forallJ"] = a => b => z_jAgda_Hilbert["F"]["every"](c => a(z_jAgda_PW["extend"](c)(b)));
exports["indJ"] = a => b => z_jAgda_Hilbert["F"]["_⊃_"](
    z_jAgda_Hilbert["embed"](a)(z_jAgda_PW["extend"](0n)(b))
  )(
    z_jAgda_Hilbert["F"]["_⊃_"](
      z_jAgda_Hilbert["F"]["every"](
          c => z_jAgda_Hilbert["F"]["_⊃_"](
          z_jAgda_Hilbert["embed"](a)(z_jAgda_PW["extend"](c)(b))
        )(
          z_jAgda_Hilbert["embed"](a)(
            z_jAgda_PW["extend"]( (
                d => e => agdaRTS.uprimIntegerPlus(d,e)
              )(1n)(c)
            )(b)
    ) ) ) )(
      z_jAgda_Hilbert["F"]["every"](
          c => z_jAgda_Hilbert["embed"](a)(z_jAgda_PW["extend"](c)(b))
  ) ) );
exports["Proof"]["assume"] = a => b => c => ["assume",a,b,c];
exports["Proof"]["kRule"] = a => b => c => ["kRule",a,b,c];
exports["Proof"]["sRule"] = a => b => c => d => ["sRule",a,b,c,d];
exports["Proof"]["dneRule"] = a => b => ["dneRule",a,b];
exports["Proof"]["instRule"] = a => b => c => ["instRule",a,b,c];
exports["Proof"]["distRule"] = a => b => c => ["distRule",a,b,c];
exports["Proof"]["mpRule"] = a => b => c => d => e => ["mpRule",a,b,c,d,e];
exports["Proof"]["genRule"] = a => b => c => ["genRule",a,b,c];
exports["Proof"]["indRule"] = a => b => ["indRule",a,b];
exports["Proof"]["arithmetic"] = a => b => c => ["arithmetic",a,b,c];
exports["Proof"]["nonlogical"] = a => b => c => ["nonlogical",a,b,c];
exports["raiseHyps"] = a => b => c => d => e => f => g => h => z_jAgda_Hilbert["future"](g(b))(null)(null)(e)(f(g)(h));
exports["liftHyps"] = a => b => c => d => e => f => g => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "_∷_": (h,i) => (g[0] == "here") ? e(h)(z_jAgda_Hilbert["_∈_"]["here"](null))
      : (g[0] == "there") ? exports["liftHyps"](i)(null)(null)(null)(
          j => k => e(j)(
          z_jAgda_Hilbert["_∈_"]["there"](null)(null)(k)
      ) )(null)(g[3])
      : undefined
  } );
exports["trueProof"] = a => b => c => z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"]);
exports["derive"] = a => b => c => d => e => f => g => h => (e[0] == "assume") ? h(c)(e[3])
  : (e[0] == "kRule") ? (
    i => j => k => l => m => n => z_jAgda_Hilbert["future"](e[2](f))(null)(null)(m)(k)
  )
  : (e[0] == "sRule") ? (
    i => j => k => l => m => n => o => p => q => k(o)(
    z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(m)(p)
  )(q)(o)(r => s => s)(n(o)(p)(q))
  )
  : (e[0] == "dneRule") ? (
    i => j => k => z_jAgda_Hilbert["stable"](e[2](f))(i)(k)
  )
  : (e[0] == "instRule") ? (
    i => j => k => k(i)(l => m => m)(z_jAgda_PW["evalT"](e[3])(f))
  )
  : (e[0] == "distRule") ? (
    i => j => k => l => m => n => o => p => q => k(o)(
    z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(m)(p)
  )(q)(o)(r => s => s)(
    z_jAgda_Hilbert["future"](e[2](f))(null)(null)(p)(n)
  )
  )
  : (e[0] == "mpRule") ? exports["derive"](null)(b)(exports["_implies_"](e[2])(c))(d)(e[4])(f)(g)(h)(g)(i => j => j)(
    exports["derive"](null)(b)(e[2])(d)(e[5])(f)(g)(h)
  )
  : (e[0] == "genRule") ? (
    i => j => k => exports["derive"](null)(exports["liftΓ"](b))(e[2])(d)(e[3])(z_jAgda_PW["extend"](k)(f))(i)(
    exports["liftHyps"](b)(null)(null)(null)(
      exports["raiseHyps"](null)(f)(null)(null)(j)(h)
  ) )
  )
  : (e[0] == "indRule") ? (
    i => j => k => l => m => n => o => z_jAgda_Hilbert["induct"](l)(
      p => z_jAgda_Hilbert["embed"](e[2])(z_jAgda_PW["extend"](p)(f))
  )(
      p => z_jAgda_PW["translate"](e[2])(z_jAgda_PW["extend"](p)(f))
  )(
      p => z_jAgda_Hilbert["bounded"](e[2])(z_jAgda_PW["extend"](p)(f))
  )(
    z_jAgda_Hilbert["future"](
      z_jAgda_Hilbert["embed"](e[2])(z_jAgda_PW["extend"](0n)(f))
    )(null)(null)(m)(k)
  )(n)(o)
  )
  : (e[0] == "arithmetic") ? z_jAgda_Hilbert["reflect"](z_jAgda_Hilbert["embed"](e[2])(f))(z_jAgda_PW["translate"](e[2])(f))(null)(z_jAgda_Hilbert["bounded"](e[2])(f))(
    exports["trueProof"](null)(null)(null)
  )
  : (e[0] == "nonlogical") ? d(c)(e[3])(f)(g)
  : undefined;
exports["emptyHyps"] = a => b => c => d => undefined;
exports["compile"] = a => b => c => d => e => z_jAgda_Hilbert["readback"](
    z_jAgda_Hilbert["embed"](c)(z_jAgda_PW["input"](e))
  )(z_jAgda_PW["run"](c)(e))(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(
    z_jAgda_Hilbert["bounded"](c)(z_jAgda_PW["input"](e))
  )(
    exports["derive"](null)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(
      exports["forallJ"](exports["embedJ"](c))
    )(b)(d)(f => 0n)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(exports["emptyHyps"](null)(null))(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(f => g => g)(e)
  );
exports["embedJ"] = z_jAgda_Hilbert["embed"];

;export default exports;

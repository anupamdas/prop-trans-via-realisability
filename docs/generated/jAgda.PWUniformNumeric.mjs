import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertBounds  from "./jAgda.HilbertBounds.mjs";
import z_jAgda_HilbertSound  from "./jAgda.HilbertSound.mjs";
import z_jAgda_NumericAxioms  from "./jAgda.NumericAxioms.mjs";
import z_jAgda_NumericSyntax  from "./jAgda.NumericSyntax.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWBridge  from "./jAgda.PWBridge.mjs";
import z_jAgda_PWEncoding  from "./jAgda.PWEncoding.mjs";
import z_jAgda_PWSize  from "./jAgda.PWSize.mjs";
import z_jAgda_PWUniform  from "./jAgda.PWUniform.mjs";
import z_jAgda_PWUniformBounded  from "./jAgda.PWUniformBounded.mjs";

const exports = {};

exports["height"] = a => b => c => (c[0] == "hyp") ? z_jAgda_PW["depth"](b)
  : (c[0] == "ax") ? z_jAgda_PW["depth"](b)
  : (c[0] == "mp") ? z_jAgda_PW["max"](
    exports["height"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
  )(exports["height"](null)(c[1])(c[4]))
  : undefined;
exports["fit"] = a => b => c => (c[0] == "hyp") ? z_jAgda_HilbertBounds["Fits"]["H"](null)(null)(
    z_jAgda_PW["≤refl"](z_jAgda_PW["depth"](b))
  )
  : (c[0] == "ax") ? z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(
    z_jAgda_PW["≤refl"](z_jAgda_PW["depth"](b))
  )
  : (c[0] == "mp") ? z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
    z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(c[3])(
      z_jAgda_PW["max-left"](
        exports["height"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
      )(exports["height"](null)(c[1])(c[4]))
    )(
      exports["fit"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
  ) )(
    z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(c[4])(
      z_jAgda_PW["max-right"](
        exports["height"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
      )(exports["height"](null)(c[1])(c[4]))
    )(exports["fit"](null)(c[1])(c[4]))
  )
  : undefined;
exports["largest"] = a => b => c => (c[0] == "hyp") ? z_jAgda_PWSize["mass"](b)
  : (c[0] == "ax") ? z_jAgda_PWSize["mass"](b)
  : (c[0] == "mp") ? z_jAgda_PW["max"](
    exports["largest"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
  )(exports["largest"](null)(c[1])(c[4]))
  : undefined;
exports["all-labels"] = a => b => c => (c[0] == "hyp") ? z_jAgda_PWEncoding["Labels"]["hypL"](null)(null)(null)(
    z_jAgda_PWEncoding["narrow-from-mass"](
      exports["largest"](null)(b)(
        z_jAgda_Hilbert["_⊢_"]["hyp"](null)(c[2])
    ) )(b)(
      z_jAgda_PW["≤refl"](z_jAgda_PWSize["mass"](b))
  ) )
  : (c[0] == "ax") ? z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(
    z_jAgda_PWEncoding["narrow-from-mass"](
      exports["largest"](null)(b)(
        z_jAgda_Hilbert["_⊢_"]["ax"](null)(c[2])
    ) )(b)(
      z_jAgda_PW["≤refl"](z_jAgda_PWSize["mass"](b))
  ) )
  : (c[0] == "mp") ? z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
    z_jAgda_PWEncoding["labels-mono"](
      exports["largest"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
    )(
      exports["largest"](null)(b)(
        z_jAgda_Hilbert["_⊢_"]["mp"](c[1])(null)(c[3])(c[4])
    ) )(null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])(
      z_jAgda_PW["max-left"](
        exports["largest"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
      )(exports["largest"](null)(c[1])(c[4]))
    )(
      exports["all-labels"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
  ) )(
    z_jAgda_PWEncoding["labels-mono"](exports["largest"](null)(c[1])(c[4]))(
      exports["largest"](null)(b)(
        z_jAgda_Hilbert["_⊢_"]["mp"](c[1])(null)(c[3])(c[4])
    ) )(null)(c[1])(c[4])(
      z_jAgda_PW["max-right"](
        exports["largest"](null)(z_jAgda_Hilbert["_⇒_"](c[1])(b))(c[3])
      )(exports["largest"](null)(c[1])(c[4]))
    )(
      exports["all-labels"](null)(c[1])(c[4])
  ) )
  : undefined;
exports["emptyTo"] = a => b => c => undefined;
exports["fixed"] = a => b => c => z_jAgda_PWUniform["family"](
    exports[
    "_NameId 76 (ModuleNameHash 15228621598840577473)"
    ]["out"](a)(null)(c)
  )(
    z_jAgda_PWUniform["by"](
      z_jAgda_PWSize["Poly"]["K"](
        z_jAgda_HilbertBounds["lines"](null)(null)(c)
    ) )(
      exports[
      "_NameId 76 (ModuleNameHash 15228621598840577473)"
      ]["cost"](null)(null)(c)
  ) )(exports["height"](null)(a)(c))(
      d => z_jAgda_HilbertBounds["weaken-depth"](null)(null)(null)(null)(null)(c)(exports["fit"](null)(a)(c))
  )(
    z_jAgda_PWSize["Poly"]["K"](exports["largest"](null)(a)(c))
  )(
      d => z_jAgda_PWEncoding["weaken-labels"](null)(null)(null)(null)(null)(c)(exports["all-labels"](null)(a)(c))
  );
exports[
"_NameId 76 (ModuleNameHash 15228621598840577473)"
] = {};
exports[
"_NameId 76 (ModuleNameHash 15228621598840577473)"
]["out"] = a => b => c => d => z_jAgda_Hilbert["weaken"](null)(null)(a)(exports["emptyTo"](null))(c);
exports[
"_NameId 76 (ModuleNameHash 15228621598840577473)"
]["cost"] = a => b => c => d => z_jAgda_PW["≤refl"](
    z_jAgda_HilbertBounds["lines"](null)(null)(c)
  );
exports["truthF"] = a => b => c => z_jAgda_PWUniform["retag"](null)(null)(null)(null)(
    exports["fixed"](z_jAgda_PW["Prop"]["yesP"])(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  ) );
exports["constant-rule"] = a => b => c => d => e => f => exports["truthF"](null)(null)(null);
exports["reflexive"] = a => b => z_jAgda_PWUniform["family"](
      c => z_jAgda_Hilbert["identity"](null)(z_jAgda_PW["constant"](a(c)))
  )(
    z_jAgda_PWUniform["by"](z_jAgda_PWSize["Poly"]["K"](5n))(
        c => z_jAgda_PW["≤refl"](
        z_jAgda_HilbertBounds["lines"](null)(null)(
          z_jAgda_Hilbert["identity"](null)(z_jAgda_PW["constant"](a(c)))
  ) ) ) )(4n)(
      c => z_jAgda_HilbertBounds["identity-depth"](null)(null)(null)(z_jAgda_PW["constant-depth"](a(c)))
  )(z_jAgda_PWSize["Poly"]["K"](0n))(
      c => z_jAgda_PWEncoding["id-labels"](null)(null)(null)(
      exports[
      "_NameId 178 (ModuleNameHash 15228621598840577473)"
      ]["atomic"](null)(null)(a(c))
  ) );
exports[
"_NameId 178 (ModuleNameHash 15228621598840577473)"
] = {};
exports[
"_NameId 178 (ModuleNameHash 15228621598840577473)"
]["atomic"] = a => b => c => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    c,
    {
      "false": () => z_jAgda_PWEncoding["Narrow"]["F"],
      "true": () => z_jAgda_PWEncoding["Narrow"]["T"]
  } );
exports["previous"] = a => (a == 0n) ? 0n
  : (
    b => c => agdaRTS.uprimIntegerMinus(b,c)
  )(a)(1n);
exports["previous≤"] = a => (b => c => agdaRTS.primSeq(b,c))(a)(
    z_jAgda_PW["≤refl"](exports["previous"](a))
  );
exports["Positive"] = {};
exports["Positive"]["e"] = a => b => c => d => z_jAgda_PW["input"]( (
      e => f => agdaRTS.uprimIntegerPlus(e,f)
    )(1n)(a(d))
  );
exports["Positive"]["eb"] = a => b => c => z_jAgda_PWUniform["bounded-by"](
    z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
      z_jAgda_PWUniform["Polynomial"]["expression"](b)
  ) )(
      d => e => z_jAgda_PW["≤trans"](null)(null)(null)(
      z_jAgda_PWSize["input-bound"]( (
          f => g => agdaRTS.uprimIntegerPlus(f,g)
        )(1n)(a(d))
      )(e)
    )(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWUniform["Polynomial"]["bounds"](b)(d)
  ) ) );
exports["Positive"]["witness"] = a => b => c => d => e => f => g => exports["Positive"][
  "_NameId 248 (ModuleNameHash 15228621598840577473)"
  ]["negateIt"](a)(b)(null)(d)(e)(null)(g)(z_jAgda_PWUniform["id"])(
      h => e(
      z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(h)
  ) )(h => i => j => j)(
    exports["Positive"][
    "_NameId 248 (ModuleNameHash 15228621598840577473)"
    ]["positive"](null)(null)(null)(null)(null)(null)(null)
  );
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
] = {};
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["u"] = a => b => c => d => e => f => g => h => a(z_jAgda_PWUniform["Map"]["act"](d)(h));
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["es"] = a => b => c => d => e => f => g => z_jAgda_PWUniform["atIndex"](
    exports["Positive"]["e"](a)(null)(null)
  )(d);
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["ed"] = a => b => c => d => e => f => g => z_jAgda_PWUniform["bind"](
    exports["Positive"][
    "_NameId 248 (ModuleNameHash 15228621598840577473)"
    ]["u"](a)(null)(null)(d)(null)(null)(null)
  )(
    exports["Positive"][
    "_NameId 248 (ModuleNameHash 15228621598840577473)"
    ]["es"](a)(null)(null)(d)(null)(null)(null)
  );
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["gate"] = a => b => c => d => e => f => g => h => z_jAgda_PW["translate"](exports["body"])(
    exports["Positive"][
    "_NameId 248 (ModuleNameHash 15228621598840577473)"
    ]["ed"](a)(null)(null)(d)(null)(null)(null)(h)
  );
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["positive"] = a => b => c => d => e => f => g => exports["truthF"](null)(null)(null);
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["negative"] = a => b => c => d => e => f => g => g(z_jAgda_PWUniform["id"])(
      h => e(
      z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(h)
  ) )(h => i => j => j)(
    exports["Positive"][
    "_NameId 248 (ModuleNameHash 15228621598840577473)"
    ]["u"](a)(null)(null)(d)(null)(null)(null)
  )(z_jAgda_PWUniform["pull"](null)(b)(d))(z_jAgda_PWUniform["id"])(
      h => e(
      z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(
        z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(h)
  ) ) )(h => i => j => j)(exports["truthF"](null)(null)(null));
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["env′"] = a => b => c => d => e => f => g => z_jAgda_PWUniform["env-bind"](null)(null)(z_jAgda_PWUniform["pull"](null)(b)(d))(
    z_jAgda_PWUniform["env-pull"](null)(exports["Positive"]["eb"](a)(b)(null))(d)
  );
exports["Positive"][
"_NameId 248 (ModuleNameHash 15228621598840577473)"
]["negateIt"] = a => b => c => d => e => f => g => z_jAgda_PWBridge["Both"]["forward"](
    z_jAgda_PWUniformBounded["spellingU"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["neg"](exports["body"])
    ) )(
      z_jAgda_PWBridge["notF"](
        z_jAgda_PWBridge["First"]["bounded"](exports["body"])
    ) )(
      z_jAgda_PWBridge["Spelling"]["not-form"](null)
    )(
      exports["Positive"][
      "_NameId 248 (ModuleNameHash 15228621598840577473)"
      ]["ed"](a)(null)(null)(d)(null)(null)(null)
    )(e)(
      exports["Positive"][
      "_NameId 248 (ModuleNameHash 15228621598840577473)"
      ]["env′"](a)(b)(null)(d)(null)(null)(null)
  ) )(
    exports["Positive"][
    "_NameId 248 (ModuleNameHash 15228621598840577473)"
    ]["negative"](a)(b)(null)(d)(e)(null)(g)
  );
exports["Positive"]["rightProof"] = a => b => c => z_jAgda_PWBridge["Both"]["backward"](
    z_jAgda_PWUniformBounded["spellingU"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["exB"](exports["x"])(exports["body"])
    ) )(
      z_jAgda_PWBridge["notF"](
        z_jAgda_PWBridge["asGuard"](exports["x"])(
          z_jAgda_PW["Formula"]["neg"](exports["body"])
    ) ) )(
      z_jAgda_PWBridge["Spelling"]["ex-form"](null)(null)
    )(
      exports["Positive"]["e"](a)(null)(null)
    )(c)(exports["Positive"]["eb"](a)(b)(null))
  )(
    exports["Positive"]["witness"](a)(b)(null)
  );
exports["Positive"]["result"] = a => b => c => z_jAgda_PWBridge["Both"]["backward"](
    z_jAgda_PWUniformBounded["spellingU"](
      z_jAgda_PWBridge["First"]["bounded"](
        z_jAgda_PW["Formula"]["disj"](exports["left"])(exports["right"])
    ) )(
      z_jAgda_PWBridge["First"]["arr"](
        z_jAgda_PWBridge["notF"](
          z_jAgda_PWBridge["First"]["bounded"](exports["left"])
      ) )(
        z_jAgda_PWBridge["First"]["bounded"](exports["right"])
    ) )(
      z_jAgda_PWBridge["Spelling"]["or-form"](null)(null)
    )(
      exports["Positive"]["e"](a)(null)(null)
    )(c)(exports["Positive"]["eb"](a)(b)(null))
  )(
      d => e => f => g => z_jAgda_PWUniform["weakenFamily"](
        h => z_jAgda_PW["translate"](exports["right"])(
        exports["Positive"]["e"](a)(null)(null)(h)
    ) )(null)(null)(d)(f)(
      exports["Positive"]["rightProof"](a)(b)(c)
  ) );
exports["select"] = a => b => c => d => (b == 0n) ? z_jAgda_Hilbert["weaken"](null)(null)(
    z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
  )(null)(c)
  : d;
exports["predecessorU"] = a => b => c => z_jAgda_PWUniform["family"](
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["output"](a)(b)(c)
  )(
    z_jAgda_PWUniform["by"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["budget"](a)(b)(c)
    )(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["size"](a)(b)(c)
  ) )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["ceiling′"](a)(b)(c)
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["covered"](a)(b)(c)
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["width′"](a)(b)(c)
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["cap"](a)(b)(c)
  );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
] = {};
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["n"] = a => b => c => d => a(d)(0n);
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["v"] = a => b => c => d => exports["previous"](
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["n"](a)(null)(null)(d)
  );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["pv"] = a => b => c => z_jAgda_PWUniform["by"](
    z_jAgda_PWUniform["NumericEnv"]["poly"](c)
  )(
      d => z_jAgda_PW["≤trans"](null)(null)(null)(
      exports["previous≤"](
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["n"](a)(null)(null)(d)
    ) )(
      z_jAgda_PWUniform["NumericEnv"]["bounded"](c)(d)(0n)
  ) );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["above"] = a => b => c => exports["Positive"]["result"](
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["v"](a)(null)(null)
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["pv"](a)(null)(c)
  )(b);
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["base"] = a => b => c => z_jAgda_Hilbert["readback"](
    z_jAgda_Hilbert["embed"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
  )(
    z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
  )(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(
    z_jAgda_Hilbert["bounded"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
  )(
    z_jAgda_NumericSyntax["numeric-sound"](
      z_jAgda_PWBridge["First"]["bounded"](z_jAgda_NumericAxioms["predecessor"])
    )(
      z_jAgda_NumericSyntax["Numeric"]["pred"]
    )(z_jAgda_PW["input"](0n))(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["ceiling′"] = a => b => c => z_jAgda_PW["max"](
    exports["height"](null)(
      z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
    )(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
  ) )(
    z_jAgda_PWUniform["Family"]["ceiling"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
  ) );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["budget"] = a => b => c => z_jAgda_PWSize["Poly"]["plus"](
    z_jAgda_PWSize["Poly"]["K"](
      z_jAgda_HilbertBounds["lines"](null)(null)(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
  ) ) )(
    z_jAgda_PWUniform["Polynomial"]["expression"](
      z_jAgda_PWUniform["Family"]["lines"](
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["above"](a)(b)(c)
  ) ) );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["output"] = a => b => c => d => exports["select"](null)(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["n"](a)(null)(null)(d)
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["base"](null)(null)(null)
  )(
    z_jAgda_PWUniform["Family"]["proof"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
    )(d)
  );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["shape"] = a => b => c => d => e => f => g => h => (f == 0n) ? z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(
    exports["select"](null)(0n)(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
    )(g)
  )(
    z_jAgda_PW["max-left"](
      exports["height"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
    ) )(e)
  )(
    z_jAgda_HilbertBounds["weaken-depth"](null)(null)(null)(null)(null)(
      z_jAgda_Hilbert["_⊢_"]["mp"](
        z_jAgda_Hilbert["_⇒_"](
          z_jAgda_Hilbert["_⇒_"](
            z_jAgda_PW["translate"](
              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
            )(z_jAgda_PW["input"](0n))
          )(z_jAgda_PW["Prop"]["noP"])
        )(
          z_jAgda_PW["translate"](
            z_jAgda_PW["Formula"]["exB"](z_jAgda_NumericAxioms["x"])(
              z_jAgda_PW["Formula"]["eq"](
                z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
              )(z_jAgda_NumericAxioms["y"])
          ) )(z_jAgda_PW["input"](0n))
      ) )(null)(
        z_jAgda_Hilbert["_⊢_"]["ax"](null)(
          z_jAgda_Hilbert["Ax"]["oi"](null)(null)
      ) )(
        z_jAgda_Hilbert["_⊢_"]["mp"](
          z_jAgda_Hilbert["_⇒_"](
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_PW["translate"](
                z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
              )(z_jAgda_PW["input"](0n))
            )(z_jAgda_PW["Prop"]["noP"])
          )(
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_PW["Prop"]["allP"](
                z_jAgda_PW["build"](
                  z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                )(0n)(
                    i => z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](
                        z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                      )(z_jAgda_NumericAxioms["y"])
                    )(
                      z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                  ) )(z_jAgda_PW["Prop"]["noP"])
            ) ) )(z_jAgda_PW["Prop"]["noP"])
        ) )(null)(
          z_jAgda_Hilbert["_⊢_"]["mp"](
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
              )(z_jAgda_PW["Prop"]["noP"])
            )(
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["Prop"]["allP"](
                    z_jAgda_PW["build"](
                      z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                    )(0n)(
                        i => z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](
                            z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                          )(z_jAgda_NumericAxioms["y"])
                        )(
                          z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                      ) )(z_jAgda_PW["Prop"]["noP"])
                ) ) )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["exB"](z_jAgda_NumericAxioms["x"])(
                    z_jAgda_PW["Formula"]["eq"](
                      z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                    )(z_jAgda_NumericAxioms["y"])
                ) )(z_jAgda_PW["input"](0n))
          ) ) )(null)(
            z_jAgda_Hilbert["_⊢_"]["ax"](null)(
              z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
          ) )(
            z_jAgda_Hilbert["_⊢_"]["mp"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["Prop"]["allP"](
                    z_jAgda_PW["build"](
                      z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                    )(0n)(
                        i => z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](
                            z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                          )(z_jAgda_NumericAxioms["y"])
                        )(
                          z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                      ) )(z_jAgda_PW["Prop"]["noP"])
                ) ) )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["exB"](z_jAgda_NumericAxioms["x"])(
                    z_jAgda_PW["Formula"]["eq"](
                      z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                    )(z_jAgda_NumericAxioms["y"])
                ) )(z_jAgda_PW["input"](0n))
            ) )(null)(
              z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                z_jAgda_Hilbert["Ax"]["K"](null)(null)
            ) )(
              z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                z_jAgda_Hilbert["Ax"]["ei"](
                  z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                )(0n)(
                    i => z_jAgda_PW["translate"](
                    z_jAgda_PW["Formula"]["eq"](
                      z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                    )(z_jAgda_NumericAxioms["y"])
                  )(
                    z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
        ) ) ) ) ) )(
          z_jAgda_Hilbert["_⊢_"]["mp"](
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
              )(z_jAgda_PW["Prop"]["noP"])
            )(
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_PW["Prop"]["allP"](
                  z_jAgda_PW["build"](
                    z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                  )(0n)(
                      i => z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](
                          z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                        )(z_jAgda_NumericAxioms["y"])
                      )(
                        z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                    ) )(z_jAgda_PW["Prop"]["noP"])
              ) ) )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
          ) ) )(null)(
            z_jAgda_Hilbert["_⊢_"]["mp"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["translate"](
                    z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                  )(z_jAgda_PW["input"](0n))
                )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["Prop"]["allP"](
                      z_jAgda_PW["build"](
                        z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                      )(0n)(
                          i => z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](
                              z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                            )(z_jAgda_NumericAxioms["y"])
                          )(
                            z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                        ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                ) )(
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["Prop"]["allP"](
                      z_jAgda_PW["build"](
                        z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                      )(0n)(
                          i => z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](
                              z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                            )(z_jAgda_NumericAxioms["y"])
                          )(
                            z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                        ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(z_jAgda_PW["Prop"]["noP"])
            ) ) )(null)(
              z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
            ) )(
              z_jAgda_Hilbert["_⊢_"]["mp"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(z_jAgda_PW["Prop"]["noP"])
                )(
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["Prop"]["allP"](
                      z_jAgda_PW["build"](
                        z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                      )(0n)(
                          i => z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](
                              z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                            )(z_jAgda_NumericAxioms["y"])
                          )(
                            z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                        ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
              ) ) )(null)(
                z_jAgda_Hilbert["_⊢_"]["mp"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["Prop"]["allP"](
                          z_jAgda_PW["build"](
                            z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                          )(0n)(
                              i => z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](
                                  z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                )(z_jAgda_NumericAxioms["y"])
                              )(
                                z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                            ) )(z_jAgda_PW["Prop"]["noP"])
                      ) ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                    ) )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                      ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(z_jAgda_PW["Prop"]["noP"])
                ) ) ) )(null)(
                  z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                    z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
                ) )(
                  z_jAgda_Hilbert["_⊢_"]["mp"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["Prop"]["allP"](
                          z_jAgda_PW["build"](
                            z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                          )(0n)(
                              i => z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](
                                  z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                )(z_jAgda_NumericAxioms["y"])
                              )(
                                z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                            ) )(z_jAgda_PW["Prop"]["noP"])
                      ) ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                    ) )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                      ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(null)(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["K"](null)(null)
                  ) )(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
              ) ) ) )(
                z_jAgda_Hilbert["_⊢_"]["mp"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
                ) )(null)(
                  z_jAgda_Hilbert["_⊢_"]["mp"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                        )(z_jAgda_PW["input"](0n))
                      )(z_jAgda_PW["Prop"]["noP"])
                    )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                            )(z_jAgda_PW["input"](0n))
                          )(z_jAgda_PW["Prop"]["noP"])
                  ) ) ) )(null)(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
                  ) )(
                    z_jAgda_Hilbert["_⊢_"]["mp"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                            )(z_jAgda_PW["input"](0n))
                          )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(null)(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["K"](null)(null)
                    ) )(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["K"](null)(null)
                ) ) ) )(
                  z_jAgda_Hilbert["_⊢_"]["mp"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                        )(z_jAgda_PW["input"](0n))
                      )(z_jAgda_PW["Prop"]["noP"])
                    )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(null)(
                    z_jAgda_Hilbert["_⊢_"]["mp"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                              )(z_jAgda_PW["input"](0n))
                            )(z_jAgda_PW["Prop"]["noP"])
                          )(
                            z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                              )(z_jAgda_PW["input"](0n))
                            )(z_jAgda_PW["Prop"]["noP"])
                        ) )(
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                            )(z_jAgda_PW["input"](0n))
                          )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(null)(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
                    ) )(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["K"](null)(null)
                  ) ) )(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["K"](null)(null)
          ) ) ) ) ) )(
            z_jAgda_Hilbert["_⊢_"]["mp"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["translate"](
                    z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                  )(z_jAgda_PW["input"](0n))
                )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
            ) )(null)(
              z_jAgda_Hilbert["_⊢_"]["mp"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(z_jAgda_PW["Prop"]["noP"])
                )(
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["Prop"]["allP"](
                        z_jAgda_PW["build"](
                          z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                        )(0n)(
                            i => z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](
                                z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                              )(z_jAgda_NumericAxioms["y"])
                            )(
                              z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                          ) )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
              ) ) ) )(null)(
                z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                  z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
              ) )(
                z_jAgda_Hilbert["_⊢_"]["mp"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["Prop"]["allP"](
                        z_jAgda_PW["build"](
                          z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                        )(0n)(
                            i => z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](
                                z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                              )(z_jAgda_NumericAxioms["y"])
                            )(
                              z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                          ) )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                ) ) )(null)(
                  z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                    z_jAgda_Hilbert["Ax"]["K"](null)(null)
                ) )(
                  z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                    z_jAgda_Hilbert["Ax"]["K"](null)(null)
            ) ) ) )(
              z_jAgda_Hilbert["_⊢_"]["mp"](
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
              )(null)(
                z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                  z_jAgda_Hilbert["Ax"]["K"](null)(null)
              ) )(
                z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
    ) ) ) ) ) )(
      exports["fit"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
  ) ) )
  : z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(
    exports["select"](null)(f)(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
    )(g)
  )(z_jAgda_PW["max-right"](6n)(e))(h);
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["covered"] = a => b => c => d => exports[
  "_NameId 338 (ModuleNameHash 15228621598840577473)"
  ]["shape"](null)(null)(null)(null)(
    z_jAgda_PWUniform["Family"]["ceiling"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
  ) )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["n"](a)(null)(null)(d)
  )(
    z_jAgda_PWUniform["Family"]["proof"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
    )(d)
  )(
    z_jAgda_PWUniform["Family"]["fits"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
    )(d)
  );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["costs"] = a => b => c => d => e => f => g => h => (f == 0n) ? z_jAgda_PWSize["≤sum-left"](
    z_jAgda_HilbertBounds["lines"](null)(null)(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
  ) )(null)
  : z_jAgda_PW["≤trans"](null)(null)(null)(h)(
    z_jAgda_PWSize["≤sum-right"](
      z_jAgda_HilbertBounds["lines"](null)(null)(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
    ) )(e)
  );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["size"] = a => b => c => d => exports[
  "_NameId 338 (ModuleNameHash 15228621598840577473)"
  ]["costs"](null)(null)(null)(null)(
    z_jAgda_PWSize["value"](
      z_jAgda_PWUniform["Polynomial"]["expression"](
        z_jAgda_PWUniform["Family"]["lines"](
          exports[
          "_NameId 338 (ModuleNameHash 15228621598840577473)"
          ]["above"](a)(b)(c)
    ) ) )(z_jAgda_PWUniform["norm"](d))
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["n"](a)(null)(null)(d)
  )(null)(
    z_jAgda_PWUniform["Polynomial"]["bounds"](
      z_jAgda_PWUniform["Family"]["lines"](
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["above"](a)(b)(c)
    ) )(d)
  );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["width′"] = a => b => c => z_jAgda_PWSize["Poly"]["plus"](
    z_jAgda_PWSize["Poly"]["K"](
      exports["largest"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
  ) ) )(
    z_jAgda_PWUniform["Family"]["width"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
  ) );
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["shape-width"] = a => b => c => d => e => f => g => h => (f == 0n) ? z_jAgda_PWEncoding["labels-mono"](
    exports["largest"](null)(
      z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
    )(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
  ) )( (
      i => j => agdaRTS.uprimIntegerPlus(i,j)
    )(
      exports["largest"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
    ) )(e)
  )(null)(
    z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
  )(
    exports["select"](null)(0n)(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
    )(g)
  )(
    z_jAgda_PWSize["≤sum-left"](
      exports["largest"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
    ) )(null)
  )(
    z_jAgda_PWEncoding["weaken-labels"](null)(null)(null)(null)(null)(
      z_jAgda_Hilbert["_⊢_"]["mp"](
        z_jAgda_Hilbert["_⇒_"](
          z_jAgda_Hilbert["_⇒_"](
            z_jAgda_PW["translate"](
              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
            )(z_jAgda_PW["input"](0n))
          )(z_jAgda_PW["Prop"]["noP"])
        )(
          z_jAgda_PW["translate"](
            z_jAgda_PW["Formula"]["exB"](z_jAgda_NumericAxioms["x"])(
              z_jAgda_PW["Formula"]["eq"](
                z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
              )(z_jAgda_NumericAxioms["y"])
          ) )(z_jAgda_PW["input"](0n))
      ) )(null)(
        z_jAgda_Hilbert["_⊢_"]["ax"](null)(
          z_jAgda_Hilbert["Ax"]["oi"](null)(null)
      ) )(
        z_jAgda_Hilbert["_⊢_"]["mp"](
          z_jAgda_Hilbert["_⇒_"](
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_PW["translate"](
                z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
              )(z_jAgda_PW["input"](0n))
            )(z_jAgda_PW["Prop"]["noP"])
          )(
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_PW["Prop"]["allP"](
                z_jAgda_PW["build"](
                  z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                )(0n)(
                    i => z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](
                        z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                      )(z_jAgda_NumericAxioms["y"])
                    )(
                      z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                  ) )(z_jAgda_PW["Prop"]["noP"])
            ) ) )(z_jAgda_PW["Prop"]["noP"])
        ) )(null)(
          z_jAgda_Hilbert["_⊢_"]["mp"](
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
              )(z_jAgda_PW["Prop"]["noP"])
            )(
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["Prop"]["allP"](
                    z_jAgda_PW["build"](
                      z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                    )(0n)(
                        i => z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](
                            z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                          )(z_jAgda_NumericAxioms["y"])
                        )(
                          z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                      ) )(z_jAgda_PW["Prop"]["noP"])
                ) ) )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["exB"](z_jAgda_NumericAxioms["x"])(
                    z_jAgda_PW["Formula"]["eq"](
                      z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                    )(z_jAgda_NumericAxioms["y"])
                ) )(z_jAgda_PW["input"](0n))
          ) ) )(null)(
            z_jAgda_Hilbert["_⊢_"]["ax"](null)(
              z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
          ) )(
            z_jAgda_Hilbert["_⊢_"]["mp"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["Prop"]["allP"](
                    z_jAgda_PW["build"](
                      z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                    )(0n)(
                        i => z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](
                            z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                          )(z_jAgda_NumericAxioms["y"])
                        )(
                          z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                      ) )(z_jAgda_PW["Prop"]["noP"])
                ) ) )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["exB"](z_jAgda_NumericAxioms["x"])(
                    z_jAgda_PW["Formula"]["eq"](
                      z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                    )(z_jAgda_NumericAxioms["y"])
                ) )(z_jAgda_PW["input"](0n))
            ) )(null)(
              z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                z_jAgda_Hilbert["Ax"]["K"](null)(null)
            ) )(
              z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                z_jAgda_Hilbert["Ax"]["ei"](
                  z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                )(0n)(
                    i => z_jAgda_PW["translate"](
                    z_jAgda_PW["Formula"]["eq"](
                      z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                    )(z_jAgda_NumericAxioms["y"])
                  )(
                    z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
        ) ) ) ) ) )(
          z_jAgda_Hilbert["_⊢_"]["mp"](
            z_jAgda_Hilbert["_⇒_"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
              )(z_jAgda_PW["Prop"]["noP"])
            )(
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_PW["Prop"]["allP"](
                  z_jAgda_PW["build"](
                    z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                  )(0n)(
                      i => z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](
                          z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                        )(z_jAgda_NumericAxioms["y"])
                      )(
                        z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                    ) )(z_jAgda_PW["Prop"]["noP"])
              ) ) )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
          ) ) )(null)(
            z_jAgda_Hilbert["_⊢_"]["mp"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["translate"](
                    z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                  )(z_jAgda_PW["input"](0n))
                )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["Prop"]["allP"](
                      z_jAgda_PW["build"](
                        z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                      )(0n)(
                          i => z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](
                              z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                            )(z_jAgda_NumericAxioms["y"])
                          )(
                            z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                        ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                ) )(
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["Prop"]["allP"](
                      z_jAgda_PW["build"](
                        z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                      )(0n)(
                          i => z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](
                              z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                            )(z_jAgda_NumericAxioms["y"])
                          )(
                            z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                        ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(z_jAgda_PW["Prop"]["noP"])
            ) ) )(null)(
              z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
            ) )(
              z_jAgda_Hilbert["_⊢_"]["mp"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(z_jAgda_PW["Prop"]["noP"])
                )(
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["Prop"]["allP"](
                      z_jAgda_PW["build"](
                        z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                      )(0n)(
                          i => z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](
                              z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                            )(z_jAgda_NumericAxioms["y"])
                          )(
                            z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                        ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
              ) ) )(null)(
                z_jAgda_Hilbert["_⊢_"]["mp"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["Prop"]["allP"](
                          z_jAgda_PW["build"](
                            z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                          )(0n)(
                              i => z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](
                                  z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                )(z_jAgda_NumericAxioms["y"])
                              )(
                                z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                            ) )(z_jAgda_PW["Prop"]["noP"])
                      ) ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                    ) )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                      ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(z_jAgda_PW["Prop"]["noP"])
                ) ) ) )(null)(
                  z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                    z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
                ) )(
                  z_jAgda_Hilbert["_⊢_"]["mp"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["Prop"]["allP"](
                          z_jAgda_PW["build"](
                            z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                          )(0n)(
                              i => z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](
                                  z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                )(z_jAgda_NumericAxioms["y"])
                              )(
                                z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                            ) )(z_jAgda_PW["Prop"]["noP"])
                      ) ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                    ) )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                      ) )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(null)(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["K"](null)(null)
                  ) )(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
              ) ) ) )(
                z_jAgda_Hilbert["_⊢_"]["mp"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                    )(z_jAgda_PW["Prop"]["noP"])
                ) )(null)(
                  z_jAgda_Hilbert["_⊢_"]["mp"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                        )(z_jAgda_PW["input"](0n))
                      )(z_jAgda_PW["Prop"]["noP"])
                    )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                            )(z_jAgda_PW["input"](0n))
                          )(z_jAgda_PW["Prop"]["noP"])
                  ) ) ) )(null)(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
                  ) )(
                    z_jAgda_Hilbert["_⊢_"]["mp"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["Prop"]["allP"](
                            z_jAgda_PW["build"](
                              z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                            )(0n)(
                                i => z_jAgda_Hilbert["_⇒_"](
                                z_jAgda_PW["translate"](
                                  z_jAgda_PW["Formula"]["eq"](
                                    z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                                  )(z_jAgda_NumericAxioms["y"])
                                )(
                                  z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                              ) )(z_jAgda_PW["Prop"]["noP"])
                        ) ) )(
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                            )(z_jAgda_PW["input"](0n))
                          )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(null)(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["K"](null)(null)
                    ) )(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["K"](null)(null)
                ) ) ) )(
                  z_jAgda_Hilbert["_⊢_"]["mp"](
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_PW["translate"](
                          z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                        )(z_jAgda_PW["input"](0n))
                      )(z_jAgda_PW["Prop"]["noP"])
                    )(
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                  ) ) )(null)(
                    z_jAgda_Hilbert["_⊢_"]["mp"](
                      z_jAgda_Hilbert["_⇒_"](
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_PW["translate"](
                            z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                          )(z_jAgda_PW["input"](0n))
                        )(z_jAgda_PW["Prop"]["noP"])
                      )(
                        z_jAgda_Hilbert["_⇒_"](
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                              )(z_jAgda_PW["input"](0n))
                            )(z_jAgda_PW["Prop"]["noP"])
                          )(
                            z_jAgda_Hilbert["_⇒_"](
                              z_jAgda_PW["translate"](
                                z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                              )(z_jAgda_PW["input"](0n))
                            )(z_jAgda_PW["Prop"]["noP"])
                        ) )(
                          z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                            )(z_jAgda_PW["input"](0n))
                          )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(null)(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
                    ) )(
                      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                        z_jAgda_Hilbert["Ax"]["K"](null)(null)
                  ) ) )(
                    z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                      z_jAgda_Hilbert["Ax"]["K"](null)(null)
          ) ) ) ) ) )(
            z_jAgda_Hilbert["_⊢_"]["mp"](
              z_jAgda_Hilbert["_⇒_"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_PW["translate"](
                    z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                  )(z_jAgda_PW["input"](0n))
                )(z_jAgda_PW["Prop"]["noP"])
              )(
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
            ) )(null)(
              z_jAgda_Hilbert["_⊢_"]["mp"](
                z_jAgda_Hilbert["_⇒_"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(z_jAgda_PW["Prop"]["noP"])
                )(
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["Prop"]["allP"](
                        z_jAgda_PW["build"](
                          z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                        )(0n)(
                            i => z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](
                                z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                              )(z_jAgda_NumericAxioms["y"])
                            )(
                              z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                          ) )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
              ) ) ) )(null)(
                z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                  z_jAgda_Hilbert["Ax"]["S"](null)(null)(null)
              ) )(
                z_jAgda_Hilbert["_⊢_"]["mp"](
                  z_jAgda_Hilbert["_⇒_"](
                    z_jAgda_PW["translate"](
                      z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                    )(z_jAgda_PW["input"](0n))
                  )(
                    z_jAgda_Hilbert["_⇒_"](
                      z_jAgda_PW["Prop"]["allP"](
                        z_jAgda_PW["build"](
                          z_jAgda_PW["evalT"](z_jAgda_NumericAxioms["x"])(z_jAgda_PW["input"](0n))
                        )(0n)(
                            i => z_jAgda_Hilbert["_⇒_"](
                            z_jAgda_PW["translate"](
                              z_jAgda_PW["Formula"]["eq"](
                                z_jAgda_NumericAxioms["succT"](z_jAgda_NumericAxioms["x"])
                              )(z_jAgda_NumericAxioms["y"])
                            )(
                              z_jAgda_PW["extend"](i)(z_jAgda_PW["input"](0n))
                          ) )(z_jAgda_PW["Prop"]["noP"])
                    ) ) )(
                      z_jAgda_PW["translate"](
                        z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                      )(z_jAgda_PW["input"](0n))
                ) ) )(null)(
                  z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                    z_jAgda_Hilbert["Ax"]["K"](null)(null)
                ) )(
                  z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                    z_jAgda_Hilbert["Ax"]["K"](null)(null)
            ) ) ) )(
              z_jAgda_Hilbert["_⊢_"]["mp"](
                z_jAgda_PW["translate"](
                  z_jAgda_PW["Formula"]["eq"](z_jAgda_NumericAxioms["x"])(z_jAgda_NumericAxioms["Z"])
                )(z_jAgda_PW["input"](0n))
              )(null)(
                z_jAgda_Hilbert["_⊢_"]["ax"](null)(
                  z_jAgda_Hilbert["Ax"]["K"](null)(null)
              ) )(
                z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
    ) ) ) ) ) )(
      exports["all-labels"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
  ) ) )
  : z_jAgda_PWEncoding["labels-mono"](e)( (
      i => j => agdaRTS.uprimIntegerPlus(i,j)
    )(
      exports["largest"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
    ) )(e)
  )(null)(
    z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](f))
  )(
    exports["select"](null)(f)(
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["base"](null)(null)(null)
    )(g)
  )(
    z_jAgda_PWSize["≤sum-right"](
      exports["largest"](null)(
        z_jAgda_PW["translate"](z_jAgda_NumericAxioms["predecessor"])(z_jAgda_PW["input"](0n))
      )(
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["base"](null)(null)(null)
    ) )(e)
  )(h);
exports[
"_NameId 338 (ModuleNameHash 15228621598840577473)"
]["cap"] = a => b => c => d => exports[
  "_NameId 338 (ModuleNameHash 15228621598840577473)"
  ]["shape-width"](null)(null)(null)(null)(
    z_jAgda_PWSize["value"](
      z_jAgda_PWUniform["Family"]["width"](
        exports[
        "_NameId 338 (ModuleNameHash 15228621598840577473)"
        ]["above"](a)(b)(c)
    ) )(z_jAgda_PWUniform["norm"](d))
  )(
    exports[
    "_NameId 338 (ModuleNameHash 15228621598840577473)"
    ]["n"](a)(null)(null)(d)
  )(
    z_jAgda_PWUniform["Family"]["proof"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
    )(d)
  )(
    z_jAgda_PWUniform["Family"]["labels"](
      exports[
      "_NameId 338 (ModuleNameHash 15228621598840577473)"
      ]["above"](a)(b)(c)
    )(d)
  );
exports["numeric"] = a => b => c => d => e => (b[0] == "nonzero") ? (a[0] == "bounded") ? (a[1][0] == "neg") ? (a[1][1][0] == "eq") ? (f => g => agdaRTS.primSeq(f,g))(a[1][1][1])(
    exports["fixed"](
      z_jAgda_PW["Prop"]["negP"](z_jAgda_PW["Prop"]["noP"])
    )(null)(
      z_jAgda_Hilbert["_⊢_"]["mp"](
        z_jAgda_Hilbert["notP"](z_jAgda_PW["Prop"]["noP"])
      )(null)(
        z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["ni"](null))
      )(
        z_jAgda_Hilbert["identity"](null)(z_jAgda_PW["Prop"]["noP"])
  ) ) )
  : undefined
  : undefined
  : undefined
  : (b[0] == "injective") ? (a[0] == "bounded") ? (a[1][0] == "imp") ? (a[1][1][0] == "eq") ? (a[1][1][1][0] == "add") ? (a[1][1][2][0] == "add") ? exports["reflexive"](
      f => (
      g => h => agdaRTS.uprimIntegerEqual(g,h)
    )(
      z_jAgda_PW["evalT"](a[1][1][1][2])(c(f))
    )(
      z_jAgda_PW["evalT"](a[1][1][2][2])(c(f))
  ) )(null)
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "pred") ? exports["predecessorU"](c)(d)(e)
  : (b[0] == "add-zero") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (f => g => agdaRTS.primSeq(f,g))(a[1][1])(
    exports["constant-rule"](null)(null)(null)(null)(null)(null)
  )
  : undefined
  : undefined
  : (b[0] == "add-succ") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (a[1][1][0] == "add") ? (f => g => agdaRTS.primSeq(f,g))(a[1][1][2])(
    exports["constant-rule"](null)(null)(null)(null)(null)(null)
  )
  : undefined
  : undefined
  : undefined
  : (b[0] == "mul-zero") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (f => g => agdaRTS.primSeq(f,g))(a[1][1])(
    exports["constant-rule"](null)(null)(null)(null)(null)(null)
  )
  : undefined
  : undefined
  : (b[0] == "mul-succ") ? (a[0] == "bounded") ? (a[1][0] == "eq") ? (a[1][1][0] == "mul") ? (f => g => agdaRTS.primSeq(f,g))(a[1][1][2])(
    exports["constant-rule"](null)(null)(null)(null)(null)(null)
  )
  : undefined
  : undefined
  : undefined
  : (b[0] == "below-zero") ? (a[0] == "bounded") ? (a[1][0] == "neg") ? (f => g => agdaRTS.primSeq(f,g))(a[1][1])(
    z_jAgda_PWUniform["retag"](null)(null)(null)(null)(
      exports["fixed"](
        z_jAgda_PW["Prop"]["negP"](
          z_jAgda_PW["constant"](
            z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
      ) ) )(null)(
        z_jAgda_Hilbert["_⊢_"]["mp"](
          z_jAgda_Hilbert["notP"](
            z_jAgda_PW["constant"](
              z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
        ) ) )(null)(
          z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["ni"](null))
        )(
          z_jAgda_Hilbert["identity"](null)(
            z_jAgda_PW["constant"](
              z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  ) ) ) ) ) )
  : undefined
  : undefined
  : (b[0] == "zero-below-succ") ? (a[0] == "bounded") ? (a[1][0] == "lt") ? (f => g => agdaRTS.primSeq(f,g))(a[1][2])(
    exports["fixed"](z_jAgda_PW["Prop"]["yesP"])(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  ) )
  : undefined
  : undefined
  : (b[0] == "lt-succ-elim") ? (a[0] == "bounded") ? (a[1][0] == "imp") ? (a[1][1][0] == "lt") ? (a[1][1][1][0] == "add") ? (a[1][1][2][0] == "add") ? exports["reflexive"](
      f => (
      g => h => agdaRTS.uprimIntegerLessThan(g,h)
    )(
      z_jAgda_PW["evalT"](a[1][1][1][2])(c(f))
    )(
      z_jAgda_PW["evalT"](a[1][1][2][2])(c(f))
  ) )(null)
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : (b[0] == "lt-succ-intro") ? (a[0] == "bounded") ? (a[1][0] == "imp") ? (a[1][1][0] == "lt") ? exports["reflexive"](
      f => (
      g => h => agdaRTS.uprimIntegerLessThan(g,h)
    )(z_jAgda_PW["evalT"](a[1][1][1])(c(f)))(z_jAgda_PW["evalT"](a[1][1][2])(c(f)))
  )(null)
  : undefined
  : undefined
  : undefined
  : undefined;
exports["x"] = z_jAgda_PW["Term"]["var"](0n);
exports["y"] = z_jAgda_PW["Term"]["var"](1n);
exports["left"] = z_jAgda_PW["Formula"]["eq"](exports["x"])(z_jAgda_PW["Term"]["lit"](0n));
exports["body"] = z_jAgda_PW["Formula"]["eq"](
    z_jAgda_PWBridge["successor"](exports["x"])
  )(exports["y"]);
exports["right"] = z_jAgda_PW["Formula"]["exB"](exports["x"])(exports["body"]);

;export default exports;

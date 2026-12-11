import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertBounds  from "./jAgda.HilbertBounds.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";
import z_jAgda_PWBridge  from "./jAgda.PWBridge.mjs";
import z_jAgda_PWEncoding  from "./jAgda.PWEncoding.mjs";
import z_jAgda_PWSize  from "./jAgda.PWSize.mjs";
import z_jAgda_PWUniform  from "./jAgda.PWUniform.mjs";
import z_jAgda_PWWidthBoundedOps  from "./jAgda.PWWidthBoundedOps.mjs";

const exports = {};

exports["Converts"] = {};
exports["Converts"]["readBack"] = a => (a[0] == "converts") ? a[1]
  : undefined;
exports["Converts"]["reflect"] = a => (a[0] == "converts") ? a[2]
  : undefined;
exports["converts"] = a => b => ["converts",a,b];
exports["leaf"] = a => exports["converts"](b => c => d => e => e)(b => c => d => e => e);
exports["arrow"] = a => b => c => d => e => f => exports["converts"](
    exports[
    "_NameId 84 (ModuleNameHash 6572110738942894159)"
    ]["out"](null)(null)(c)(d)(e)(f)
  )(
    exports[
    "_NameId 84 (ModuleNameHash 6572110738942894159)"
    ]["into"](null)(null)(c)(d)(e)(f)
  );
exports[
"_NameId 84 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 84 (ModuleNameHash 6572110738942894159)"
]["out"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWUniform["discharge"](null)(k => z_jAgda_PW["translate"](c)(g(k)))(k => z_jAgda_PW["translate"](d)(g(k)))(z_jAgda_PW["rank"](c))(
      k => z_jAgda_PW["depth-bound"](c)(g(k))
  )(
    z_jAgda_PWUniform["small-formula"](c)(g)(i)
  )(
    exports["Converts"]["readBack"](f)(g)(
      exports[
      "_NameId 84 (ModuleNameHash 6572110738942894159)"
      ][
      "_NameId 102 (ModuleNameHash 6572110738942894159)"
      ]["next"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)
    )(i)(
      j(z_jAgda_PWUniform["id"])(
          k => z_jAgda_Agda_Builtin_List["List"]["_∷_"](z_jAgda_PW["translate"](c)(g(k)))(
          h(
            z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(k)
      ) ) )(
          k => l => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
      )(
        exports["Converts"]["reflect"](e)(g)(
          exports[
          "_NameId 84 (ModuleNameHash 6572110738942894159)"
          ][
          "_NameId 102 (ModuleNameHash 6572110738942894159)"
          ]["next"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)
        )(i)(
          z_jAgda_PWUniform["assumption"](null)(null)(z_jAgda_PW["rank"](c))(
              k => z_jAgda_PW["depth-bound"](c)(g(k))
          )(
            z_jAgda_PWUniform["small-formula"](c)(g)(i)
  ) ) ) ) );
exports[
"_NameId 84 (ModuleNameHash 6572110738942894159)"
][
"_NameId 102 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 84 (ModuleNameHash 6572110738942894159)"
][
"_NameId 102 (ModuleNameHash 6572110738942894159)"
]["next"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_Agda_Builtin_List["List"]["_∷_"](z_jAgda_PW["translate"](c)(g(k)))(h(k));
exports[
"_NameId 84 (ModuleNameHash 6572110738942894159)"
]["into"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["Converts"]["reflect"](f)(z_jAgda_PWUniform["atIndex"](g)(k))(l)(
    z_jAgda_PWUniform["env-pull"](null)(i)(k)
  )(
    z_jAgda_PWUniform["cut"](
        o => z_jAgda_PW["translate"](c)(
        g(z_jAgda_PWUniform["Map"]["act"](k)(o))
    ) )(
        o => z_jAgda_PW["translate"](d)(z_jAgda_PWUniform["atIndex"](g)(k)(o))
    )(null)(
      z_jAgda_PWUniform["weakenFamily"](
          o => z_jAgda_PW["translate"](z_jAgda_PW["Formula"]["imp"](c)(d))(g(o))
      )(null)(null)(k)(m)(j)
    )(
      exports["Converts"]["readBack"](e)(z_jAgda_PWUniform["atIndex"](g)(k))(l)(
        z_jAgda_PWUniform["env-pull"](null)(i)(k)
      )(n)
  ) );
exports["axFamily"] = a => b => c => d => e => f => z_jAgda_PWUniform["axiom"](null)(null)( (
      g => h => agdaRTS.uprimIntegerPlus(g,h)
    )(1n)(
      exports[
      "_NameId 164 (ModuleNameHash 6572110738942894159)"
      ]["d"](a)(b)(null)(null)(null)(null)
  ) )(g => f(c(g)))(
      g => z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
      z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["depth-bound"](a)(c(g)))(
        z_jAgda_PW["max-left"](z_jAgda_PW["rank"](a))(z_jAgda_PW["rank"](b))
    ) )(
      z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["depth-bound"](b)(c(g)))(
        z_jAgda_PW["max-right"](z_jAgda_PW["rank"](a))(z_jAgda_PW["rank"](b))
  ) ) )(
    z_jAgda_PWUniform["small-imp"](g => z_jAgda_PW["translate"](a)(c(g)))(g => z_jAgda_PW["translate"](b)(c(g)))(
      z_jAgda_PWUniform["small-formula"](a)(c)(e)
    )(
      z_jAgda_PWUniform["small-formula"](b)(c)(e)
  ) );
exports[
"_NameId 164 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 164 (ModuleNameHash 6572110738942894159)"
]["d"] = a => b => c => d => e => f => z_jAgda_PW["max"](z_jAgda_PW["rank"](a))(z_jAgda_PW["rank"](b));
exports["equiv"] = a => b => c => d => e => f => exports["converts"](
      g => h => i => j => z_jAgda_PWUniform["cut"](k => z_jAgda_PW["translate"](b)(g(k)))(k => z_jAgda_PW["translate"](c)(g(k)))(null)(
      exports["axFamily"](b)(c)(g)(null)(i)(e)
    )(
      exports["Converts"]["readBack"](d)(g)(h)(i)(j)
  ) )(
      g => h => i => j => exports["Converts"]["reflect"](d)(g)(h)(i)(
      z_jAgda_PWUniform["cut"](k => z_jAgda_PW["translate"](c)(g(k)))(k => z_jAgda_PW["translate"](b)(g(k)))(null)(
        exports["axFamily"](c)(b)(g)(null)(i)(f)
      )(j)
  ) );
exports["guard"] = a => z_jAgda_PW["Formula"]["lt"](z_jAgda_PW["Term"]["var"](0n))(
    z_jAgda_PWBridge["renameT"](
        b => (
        c => d => agdaRTS.uprimIntegerPlus(c,d)
      )(1n)(b)
    )(a)
  );
exports["trueAx"] = a => b => z_jAgda_Hilbert["Ax"]["truth"];
exports["to≤"] = a => b => c => (a == 0n) ? z_jAgda_PW["_≤_"]["s≤"](null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))
  : (
    d => z_jAgda_PW["_≤_"]["s≤"](null)(null)(exports["to≤"](d)(null)(null))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(a)(1n)
  );
exports["ReadAll"] = {};
exports["ReadAll"]["n"] = a => b => c => d => e => f => g => h => i => z_jAgda_PW["evalT"](a)(e(i));
exports["ReadAll"]["g"] = a => b => c => d => e => f => g => h => i => z_jAgda_PW["translate"](exports["guard"](a))(
    z_jAgda_PW["extend"](z_jAgda_PWUniform["head"](i))(e(z_jAgda_PWUniform["drop"](i)))
  );
exports["ReadAll"]["m"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["translate"](c)(z_jAgda_PW["extend"](j)(e(i)));
exports["ReadAll"]["Γ'"] = a => b => c => d => e => f => g => h => i => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
    exports["ReadAll"]["g"](a)(null)(null)(null)(e)(null)(null)(null)(i)
  )(f(z_jAgda_PWUniform["drop"](i)));
exports["ReadAll"]["e'"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["bind"](z_jAgda_PWUniform["head"])(
    z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["tailMap"])
  );
exports["ReadAll"]["g-depth"] = a => b => c => d => e => f => g => h => i => z_jAgda_PW["depth-bound"](exports["guard"](a))(
    exports["ReadAll"]["e'"](null)(null)(null)(null)(e)(null)(null)(null)(i)
  );
exports["ReadAll"]["guardSmall"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["small-formula"](exports["guard"](a))(
    exports["ReadAll"]["e'"](null)(null)(null)(null)(e)(null)(null)(null)
  )(
    z_jAgda_PWUniform["env-bind"](null)(null)(z_jAgda_PWUniform["head-bound"])(
      z_jAgda_PWUniform["env-pull"](null)(g)(z_jAgda_PWUniform["tailMap"])
  ) );
exports["ReadAll"]["pieces"] = a => b => c => d => e => f => g => h => exports["Converts"]["readBack"](d)(
    exports["ReadAll"]["e'"](null)(null)(null)(null)(e)(null)(null)(null)
  )(
    exports["ReadAll"]["Γ'"](a)(null)(null)(null)(e)(f)(null)(null)
  )(
    z_jAgda_PWUniform["env-bind"](null)(null)(z_jAgda_PWUniform["head-bound"])(
      z_jAgda_PWUniform["env-pull"](null)(g)(z_jAgda_PWUniform["tailMap"])
  ) )(
    h(z_jAgda_PWUniform["tailMap"])(
        i => f(
        z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["tailMap"])(i)
    ) )(i => j => k => k)(z_jAgda_PWUniform["head"])(z_jAgda_PWUniform["head-bound"])(z_jAgda_PWUniform["id"])(
        i => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        z_jAgda_PW["translate"](
          z_jAgda_PW["Formula"]["lt"](z_jAgda_PW["Term"]["var"](0n))(
            z_jAgda_PWBridge["renameT"](
                j => (
                k => l => agdaRTS.uprimIntegerPlus(k,l)
              )(1n)(j)
            )(a)
        ) )(
          z_jAgda_PWUniform["atIndex"](
            z_jAgda_PWUniform["bind"](z_jAgda_PWUniform["head"])(
              z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["tailMap"])
          ) )(z_jAgda_PWUniform["id"])(i)
      ) )(
        f(
          z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["tailMap"])(
            z_jAgda_PWUniform["Map"]["act"](z_jAgda_PWUniform["id"])(i)
    ) ) ) )(
        i => j => z_jAgda_Hilbert["_∈_"]["there"](null)(null)
    )(
      z_jAgda_PWUniform["assumption"](null)(null)(0n)(
        exports["ReadAll"]["g-depth"](a)(null)(null)(null)(e)(null)(null)(null)
      )(
        exports["ReadAll"]["guardSmall"](a)(null)(null)(null)(e)(null)(g)(null)
  ) ) );
exports["ReadAll"]["links"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["discharge"](null)(
      i => z_jAgda_PW["constant"]( (
        j => k => agdaRTS.uprimIntegerLessThan(j,k)
      )(z_jAgda_PWUniform["head"](i))(
        z_jAgda_PW["evalT"](
          z_jAgda_PWBridge["renameT"](
              j => (
              k => l => agdaRTS.uprimIntegerPlus(k,l)
            )(1n)(j)
          )(a)
        )(
          z_jAgda_PW["extend"](z_jAgda_PWUniform["head"](i))(
            z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["tailMap"])(i)
  ) ) ) ) )(
      i => exports["ReadAll"]["m"](null)(null)(c)(null)(e)(null)(null)(null)(z_jAgda_PWUniform["drop"](i))(z_jAgda_PWUniform["head"](i))
  )(0n)(
    exports["ReadAll"]["g-depth"](a)(null)(null)(null)(e)(null)(null)(null)
  )(
    exports["ReadAll"]["guardSmall"](a)(null)(null)(null)(e)(null)(g)(null)
  )(
    exports["ReadAll"]["pieces"](a)(null)(null)(d)(e)(f)(g)(h)
  );
exports["ReadAll"]["polynomialRange"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["term-feasible"](a)(e)(g);
exports["ReadAll"]["lp"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["Polynomial"]["expression"](
    z_jAgda_PWUniform["Family"]["lines"](
      exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
  ) );
exports["ReadAll"]["np"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["Polynomial"]["expression"](
    exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
  );
exports["ReadAll"]["augmented"] = a => b => c => d => e => f => g => h => z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
    z_jAgda_PWSize["Poly"]["plus"](
      exports["ReadAll"]["np"](a)(null)(null)(null)(e)(null)(g)(null)
    )(z_jAgda_PWSize["Poly"]["X"])
  );
exports["ReadAll"]["budget"] = a => b => c => d => e => f => g => h => z_jAgda_PWSize["compose"](
    exports["ReadAll"]["lp"](a)(null)(c)(d)(e)(f)(g)(h)
  )(
    exports["ReadAll"]["augmented"](a)(null)(null)(null)(e)(null)(g)(null)
  );
exports["ReadAll"]["single"] = a => b => c => d => e => f => g => h => z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](1n))(
    z_jAgda_PWSize["Poly"]["plus"](
      exports["ReadAll"]["budget"](a)(null)(c)(d)(e)(f)(g)(h)
    )(z_jAgda_PWSize["Poly"]["K"](1n))
  );
exports["ReadAll"]["total"] = a => b => c => d => e => f => g => h => z_jAgda_PWSize["Poly"]["plus"](
    z_jAgda_PWSize["Poly"]["times"](
      exports["ReadAll"]["np"](a)(null)(null)(null)(e)(null)(g)(null)
    )(
      z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](3n))(
        exports["ReadAll"]["single"](a)(null)(c)(d)(e)(f)(g)(h)
  ) ) )(z_jAgda_PWSize["Poly"]["K"](1n));
exports["ReadAll"]["limit"] = a => b => c => d => e => f => g => h => z_jAgda_PW["max"](z_jAgda_PW["rank"](c))(
    z_jAgda_PWUniform["Family"]["ceiling"](
      exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
  ) );
exports["ReadAll"]["at"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_Hilbert["index"](null)(0n)(j);
exports["ReadAll"]["piece"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_Hilbert["_⊢_"]["mp"](
    z_jAgda_PW["constant"]( (
        k => l => agdaRTS.uprimIntegerLessThan(k,l)
      )(
        z_jAgda_PWUniform["head"](
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
          )(i)
      ) )(
        z_jAgda_PW["evalT"](
          z_jAgda_PWBridge["renameT"](
              k => (
              l => m => agdaRTS.uprimIntegerPlus(l,m)
            )(1n)(k)
          )(a)
        )(
          z_jAgda_PW["extend"](
            z_jAgda_PWUniform["head"](
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
              )(i)
          ) )(
            z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["tailMap"])(
              z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
              )(i)
  ) ) ) ) ) )(null)(
    z_jAgda_PWUniform["Family"]["proof"](
      exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
    )(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
      )(i)
  ) )(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(exports["trueAx"](null)(null))
  );
exports["ReadAll"]["piece-fit"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
    z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(
      z_jAgda_PWUniform["Family"]["proof"](
        exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
        )(i)
    ) )(
      z_jAgda_PW["max-right"](z_jAgda_PW["rank"](c))(
        z_jAgda_PWUniform["Family"]["ceiling"](
          exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
    ) ) )(
      z_jAgda_PWUniform["Family"]["fits"](
        exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
        )(i)
  ) ) )(
    z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        exports["ReadAll"]["g-depth"](a)(null)(null)(null)(e)(null)(null)(null)(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
          )(i)
      ) )(z_jAgda_PW["_≤_"]["z≤"](null))
  ) );
exports["ReadAll"]["piece-size"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["_≤_"]["s≤"](null)(null)(
    z_jAgda_PWSize["sum-mono"](null)(
      z_jAgda_PWSize["value"](
        exports["ReadAll"]["lp"](a)(null)(c)(d)(e)(f)(g)(h)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )( (
            k => l => agdaRTS.uprimIntegerPlus(k,l)
          )(1n)(
            z_jAgda_PWSize["value"](
              z_jAgda_PWSize["compose"](z_jAgda_PWSize["term-majorant"](a))(
                z_jAgda_PWUniform["NumericEnv"]["poly"](g)
            ) )(z_jAgda_PWUniform["norm"](i))
        ) )(z_jAgda_PWUniform["norm"](i))
    ) )(null)(1n)(
      z_jAgda_PW["≤trans"](null)(null)(null)(
        z_jAgda_PWUniform["Polynomial"]["bounds"](
          z_jAgda_PWUniform["Family"]["lines"](
            exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
        ) )(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
          )(i)
      ) )(
        z_jAgda_PWUniform["poly-mono"](
          exports["ReadAll"]["lp"](a)(null)(c)(d)(e)(f)(g)(h)
        )(
          z_jAgda_PWUniform["norm"](
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](
              exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
            )(i)
        ) )( (
            k => l => agdaRTS.uprimIntegerPlus(k,l)
          )( (
              k => l => agdaRTS.uprimIntegerPlus(k,l)
            )(1n)(
              z_jAgda_PWSize["value"](
                z_jAgda_PWSize["compose"](z_jAgda_PWSize["term-majorant"](a))(
                  z_jAgda_PWUniform["NumericEnv"]["poly"](g)
              ) )(z_jAgda_PWUniform["norm"](i))
          ) )(z_jAgda_PWUniform["norm"](i))
        )(
          z_jAgda_PW["_≤_"]["s≤"](null)(null)(
            z_jAgda_PWSize["sum-mono"](null)(
              z_jAgda_PWSize["value"](
                z_jAgda_PWUniform["Polynomial"]["expression"](
                  exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
              ) )(z_jAgda_PWUniform["norm"](i))
            )(null)(z_jAgda_PWUniform["norm"](i))(
              z_jAgda_PW["≤trans"](null)(null)(null)(
                z_jAgda_PW["≤refl"](z_jAgda_Hilbert["index"](null)(0n)(j))
              )(
                z_jAgda_PW["≤trans"](null)(null)(null)(
                  exports["to≤"](
                    exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
                  )(null)(null)
                )(
                  z_jAgda_PWUniform["Polynomial"]["bounds"](
                    exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
                  )(i)
            ) ) )(
              z_jAgda_PW["≤refl"](z_jAgda_PWUniform["norm"](i))
    ) ) ) ) )(z_jAgda_PW["≤refl"](1n))
  );
exports["ReadAll"]["result"] = a => b => c => d => e => f => g => h => z_jAgda_PWUniform["family"](
    exports["ReadAll"][
    "_NameId 394 (ModuleNameHash 6572110738942894159)"
    ]["collect"](a)(null)(c)(d)(e)(f)(g)(h)
  )(
    z_jAgda_PWUniform["by"](
      exports["ReadAll"]["total"](a)(null)(c)(d)(e)(f)(g)(h)
    )(
      exports["ReadAll"][
      "_NameId 394 (ModuleNameHash 6572110738942894159)"
      ]["count"](a)(null)(c)(d)(e)(f)(g)(h)
  ) )( (
      i => j => agdaRTS.uprimIntegerPlus(i,j)
    )(3n)(
      exports["ReadAll"]["limit"](a)(null)(c)(d)(e)(f)(g)(h)
  ) )(
    exports["ReadAll"][
    "_NameId 394 (ModuleNameHash 6572110738942894159)"
    ]["covered"](a)(null)(c)(d)(e)(f)(g)(h)
  )(
    exports["ReadAll"][
    "_NameId 394 (ModuleNameHash 6572110738942894159)"
    ]["capPoly"](a)(null)(c)(d)(e)(f)(g)(h)
  )(
    exports["ReadAll"][
    "_NameId 394 (ModuleNameHash 6572110738942894159)"
    ]["capOK"](a)(null)(c)(d)(e)(f)(g)(h)
  );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
] = {};
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["collect"] = a => b => c => d => e => f => g => h => i => z_jAgda_Hilbert["collect"](null)(
    exports["ReadAll"]["n"](a)(null)(null)(null)(e)(null)(null)(null)(i)
  )(0n)(
    exports["ReadAll"]["m"](null)(null)(c)(null)(e)(null)(null)(null)(i)
  )(
    exports["ReadAll"]["piece"](a)(null)(c)(d)(e)(f)(g)(h)(i)
  );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["count"] = a => b => c => d => e => f => g => h => i => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_HilbertBounds["collect-lines"](null)(
      exports["ReadAll"]["n"](a)(null)(null)(null)(e)(null)(null)(null)(i)
    )(0n)(
      exports["ReadAll"]["m"](null)(null)(c)(null)(e)(null)(null)(null)(i)
    )(
      exports["ReadAll"]["piece"](a)(null)(c)(d)(e)(f)(g)(h)(i)
    )(
      z_jAgda_PWSize["value"](
        exports["ReadAll"]["single"](a)(null)(c)(d)(e)(f)(g)(h)
      )(z_jAgda_PWUniform["norm"](i))
    )(
      exports["ReadAll"]["piece-size"](a)(null)(c)(d)(e)(f)(g)(h)(i)
  ) )(
    z_jAgda_PWSize["sum-mono"](null)( (
        j => k => agdaRTS.uprimIntegerMultiply(j,k)
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Polynomial"]["expression"](
            exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
        ) )(z_jAgda_PWUniform["norm"](i))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](3n))(
            exports["ReadAll"]["single"](a)(null)(c)(d)(e)(f)(g)(h)
        ) )(z_jAgda_PWUniform["norm"](i))
    ) )(null)(
      z_jAgda_PWSize["value"](z_jAgda_PWSize["Poly"]["K"](1n))(z_jAgda_PWUniform["norm"](i))
    )(
      z_jAgda_PWSize["prod-mono"](null)(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Polynomial"]["expression"](
            exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
        ) )(z_jAgda_PWUniform["norm"](i))
      )(null)(
        z_jAgda_PWSize["value"](
          z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](3n))(
            exports["ReadAll"]["single"](a)(null)(c)(d)(e)(f)(g)(h)
        ) )(z_jAgda_PWUniform["norm"](i))
      )(
        z_jAgda_PWUniform["Polynomial"]["bounds"](
          exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
        )(i)
      )(
        z_jAgda_PW["≤refl"]( (
            j => k => agdaRTS.uprimIntegerPlus(j,k)
          )(3n)(
            z_jAgda_PWSize["value"](
              exports["ReadAll"]["single"](a)(null)(c)(d)(e)(f)(g)(h)
            )(z_jAgda_PWUniform["norm"](i))
    ) ) ) )(z_jAgda_PW["≤refl"](1n))
  );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["covered"] = a => b => c => d => e => f => g => h => i => z_jAgda_HilbertBounds["collect-depth"](null)(
    z_jAgda_PW["max"](z_jAgda_PW["rank"](c))(
      z_jAgda_PWUniform["Family"]["ceiling"](
        exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
  ) ) )(
    exports["ReadAll"]["n"](a)(null)(null)(null)(e)(null)(null)(null)(i)
  )(0n)(null)(
    exports["ReadAll"]["piece"](a)(null)(c)(d)(e)(f)(g)(h)(i)
  )(
      j => z_jAgda_PW["≤trans"](null)(null)(null)(
      z_jAgda_PW["depth-bound"](c)(z_jAgda_PW["extend"](j)(e(i)))
    )(
      z_jAgda_PW["max-left"](z_jAgda_PW["rank"](c))(
        z_jAgda_PWUniform["Family"]["ceiling"](
          exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
  ) ) ) )(
    exports["ReadAll"]["piece-fit"](a)(null)(c)(d)(e)(f)(g)(h)(i)
  );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["capPoly"] = a => b => c => d => e => f => g => h => z_jAgda_PWSize["Poly"]["plus"](
    exports["ReadAll"]["np"](a)(null)(null)(null)(e)(null)(g)(null)
  )(
    z_jAgda_PWSize["compose"](
      z_jAgda_PWUniform["Family"]["width"](
        exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
    ) )(
      exports["ReadAll"]["augmented"](a)(null)(null)(null)(e)(null)(g)(null)
  ) );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["cap"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWSize["value"](
    exports["ReadAll"][
    "_NameId 394 (ModuleNameHash 6572110738942894159)"
    ]["capPoly"](a)(null)(c)(d)(e)(f)(g)(h)
  )(z_jAgda_PWUniform["norm"](i));
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["room"] = a => b => c => d => e => f => g => h => i => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_PWUniform["Polynomial"]["bounds"](
      exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
    )(i)
  )(
    z_jAgda_PWSize["≤sum-left"](
      z_jAgda_PWSize["value"](
        z_jAgda_PWUniform["Polynomial"]["expression"](
          exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
      ) )(z_jAgda_PWUniform["norm"](i))
    )(null)
  );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["child"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_PWUniform["poly-mono"](
      z_jAgda_PWUniform["Family"]["width"](
        exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
    ) )( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(z_jAgda_Hilbert["index"](null)(0n)(j))
      )(z_jAgda_PWUniform["norm"](i))
    )( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(1n)(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Polynomial"]["expression"](
              exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
          ) )(z_jAgda_PWUniform["norm"](i))
      ) )(z_jAgda_PWUniform["norm"](i))
    )(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PWSize["sum-mono"](null)(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Polynomial"]["expression"](
              exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
          ) )(z_jAgda_PWUniform["norm"](i))
        )(null)(z_jAgda_PWUniform["norm"](i))(
          z_jAgda_PW["≤trans"](null)(null)(null)(
            z_jAgda_PW["≤refl"](z_jAgda_Hilbert["index"](null)(0n)(j))
          )(
            z_jAgda_PW["≤trans"](null)(null)(null)(
              exports["to≤"](
                exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
              )(null)(null)
            )(
              z_jAgda_PWUniform["Polynomial"]["bounds"](
                exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
              )(i)
        ) ) )(
          z_jAgda_PW["≤refl"](z_jAgda_PWUniform["norm"](i))
  ) ) ) )(
    z_jAgda_PWSize["≤sum-right"](
      z_jAgda_PWSize["value"](
        z_jAgda_PWSize["compose"](z_jAgda_PWSize["term-majorant"](a))(
          z_jAgda_PWUniform["NumericEnv"]["poly"](g)
      ) )(z_jAgda_PWUniform["norm"](i))
    )(
      z_jAgda_PWSize["value"](
        z_jAgda_PWUniform["Family"]["width"](
          exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
      ) )( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )( (
            k => l => agdaRTS.uprimIntegerPlus(k,l)
          )(1n)(
            z_jAgda_PWSize["value"](
              z_jAgda_PWUniform["Polynomial"]["expression"](
                exports["ReadAll"]["polynomialRange"](a)(null)(null)(null)(e)(null)(g)(null)
            ) )(z_jAgda_PWUniform["norm"](i))
        ) )(z_jAgda_PWUniform["norm"](i))
  ) ) );
exports["ReadAll"][
"_NameId 394 (ModuleNameHash 6572110738942894159)"
]["capOK"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWEncoding["collect-labels"](null)(null)(
    exports["ReadAll"]["n"](a)(null)(null)(null)(e)(null)(null)(null)(i)
  )(null)(null)(
    exports["ReadAll"]["piece"](a)(null)(c)(d)(e)(f)(g)(h)(i)
  )(
    exports["ReadAll"][
    "_NameId 394 (ModuleNameHash 6572110738942894159)"
    ]["room"](a)(null)(null)(null)(e)(null)(g)(null)(i)
  )(
      j => z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
      z_jAgda_PWEncoding["labels-mono"](
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Family"]["width"](
            exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
        ) )(
          z_jAgda_PWUniform["norm"](
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](
              exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
            )(i)
      ) ) )(
        exports["ReadAll"][
        "_NameId 394 (ModuleNameHash 6572110738942894159)"
        ]["cap"](a)(null)(c)(d)(e)(f)(g)(h)(i)
      )(null)(
        z_jAgda_Hilbert["_⇒_"](
          z_jAgda_PW["constant"]( (
              k => l => agdaRTS.uprimIntegerLessThan(k,l)
            )(
              z_jAgda_PWUniform["head"](
                z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                  exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
                )(i)
            ) )(
              z_jAgda_PW["evalT"](
                z_jAgda_PWBridge["renameT"](
                    k => (
                    l => m => agdaRTS.uprimIntegerPlus(l,m)
                  )(1n)(k)
                )(a)
              )(
                z_jAgda_PW["extend"](
                  z_jAgda_PWUniform["head"](
                    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                      exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
                    )(i)
                ) )(
                  z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["tailMap"])(
                    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
                      exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
                    )(i)
        ) ) ) ) ) )(
          exports["ReadAll"]["m"](null)(null)(c)(null)(e)(null)(null)(null)(i)(z_jAgda_Hilbert["index"](null)(0n)(j))
      ) )(
        z_jAgda_PWUniform["Family"]["proof"](
          exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
        )(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
          )(i)
      ) )(
        exports["ReadAll"][
        "_NameId 394 (ModuleNameHash 6572110738942894159)"
        ]["child"](a)(null)(c)(d)(e)(f)(g)(h)(i)(j)
      )(
        z_jAgda_PWUniform["Family"]["labels"](
          exports["ReadAll"]["links"](a)(null)(c)(d)(e)(f)(g)(h)
        )(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            exports["ReadAll"]["at"](null)(null)(null)(null)(null)(null)(null)(null)(null)(j)
          )(i)
    ) ) )(
      z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(
        z_jAgda_PWWidthBoundedOps["truth"](null)(null)(null)
  ) ) );
exports["Limited"] = {};
exports["Limited"]["derivation"] = a => (a[0] == "limited") ? a[1]
  : undefined;
exports["Limited"]["count"] = a => (a[0] == "limited") ? a[2]
  : undefined;
exports["Limited"]["covered"] = a => (a[0] == "limited") ? a[3]
  : undefined;
exports["limited"] = a => b => c => ["limited",a,b,c];
exports["transportLimited"] = a => b => c => d => e => f => g => g;
exports["asFalse"] = a => b => c => d => c;
exports["Project"] = {};
exports["Project"]["size"] = a => b => c => d => e => f => g => h => i => j => k => l => m => (
    n => o => agdaRTS.uprimIntegerPlus(n,o)
  )( (
      n => o => agdaRTS.uprimIntegerPlus(n,o)
    )( (
        n => o => agdaRTS.uprimIntegerPlus(n,o)
      )(5n)(
        z_jAgda_HilbertBounds["lines"](null)(null)(f)
    ) )(
      z_jAgda_HilbertBounds["lines"](null)(null)(g)
  ) )( (
      n => o => agdaRTS.uprimIntegerMultiply(n,o)
    )(b)(2n)
  );
exports["Project"]["height"] = a => b => c => d => e => f => g => h => i => j => k => l => m => (
    n => o => agdaRTS.uprimIntegerPlus(n,o)
  )(3n)(
    z_jAgda_PW["max"](z_jAgda_PW["max"](l)(h))(i)
  );
exports["Project"]["based"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_PW["max"](l)(h);
exports["Project"]["branch"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["limited"](
    exports["Project"][
    "_NameId 546 (ModuleNameHash 6572110738942894159)"
    ]["proj"](null)(b)(c)(d)(null)(f)(null)(null)(null)(null)(null)(null)(null)(null)
  )(
    exports["Project"][
    "_NameId 546 (ModuleNameHash 6572110738942894159)"
    ]["lens"](null)(b)(c)(d)(null)(f)(null)(null)(null)(null)(null)(null)(null)(null)
  )(
    exports["Project"][
    "_NameId 546 (ModuleNameHash 6572110738942894159)"
    ]["fit"](null)(b)(c)(d)(null)(f)(null)(h)(i)(j)(null)(l)(m)(null)
  );
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
] = {};
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
]["j"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_PWBridge["asFin"](null)(c)(null);
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
]["proj"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_Hilbert["project"](null)(b)(0n)(d)(
    exports["Project"][
    "_NameId 546 (ModuleNameHash 6572110738942894159)"
    ]["j"](null)(null)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
  )(f);
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
]["lens"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_HilbertBounds["project-lines"](null)(b)(0n)(d)(
      exports["Project"][
      "_NameId 546 (ModuleNameHash 6572110738942894159)"
      ]["j"](null)(null)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
    )(f)
  )(
    z_jAgda_PWSize["≤sum-left"]( (
        o => p => agdaRTS.uprimIntegerPlus(o,p)
      )(
        z_jAgda_HilbertBounds["lines"](null)(null)(f)
      )( (
          o => p => agdaRTS.uprimIntegerMultiply(o,p)
        )(b)(2n)
    ) )(null)
  );
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
]["low"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(f)(z_jAgda_PW["max-right"](l)(h))(j);
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
]["allRanks"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => z_jAgda_PW["≤trans"](null)(null)(null)(m(o))(z_jAgda_PW["max-left"](l)(h));
exports["Project"][
"_NameId 546 (ModuleNameHash 6572110738942894159)"
]["fit"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(
    z_jAgda_Hilbert["project"](null)(b)(0n)(d)(
      exports["Project"][
      "_NameId 546 (ModuleNameHash 6572110738942894159)"
      ]["j"](null)(null)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
    )(f)
  )(
    z_jAgda_PW["_≤_"]["s≤"](null)(null)(
      z_jAgda_PW["_≤_"]["s≤"](null)(null)(
        z_jAgda_PW["max-left"](
          exports["Project"]["based"](null)(null)(null)(null)(null)(null)(null)(h)(null)(null)(null)(l)(null)
        )(i)
  ) ) )(
    z_jAgda_HilbertBounds["project-depth"](null)(null)(b)(0n)(null)(
      exports["Project"][
      "_NameId 546 (ModuleNameHash 6572110738942894159)"
      ]["j"](null)(null)(c)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)
    )(null)(
      exports["Project"][
      "_NameId 546 (ModuleNameHash 6572110738942894159)"
      ]["allRanks"](null)(null)(null)(null)(null)(null)(null)(h)(null)(null)(null)(l)(m)(null)
    )(
      exports["Project"][
      "_NameId 546 (ModuleNameHash 6572110738942894159)"
      ]["low"](null)(null)(null)(null)(null)(f)(null)(h)(null)(j)(null)(l)(null)(null)
  ) );
exports["Project"]["outside"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => exports["limited"](
    exports["Project"][
    "_NameId 574 (ModuleNameHash 6572110738942894159)"
    ]["blasted"](null)(null)(c)(d)(null)(g)(null)(null)(null)(null)(null)(null)(null)
  )(
    exports["Project"][
    "_NameId 574 (ModuleNameHash 6572110738942894159)"
    ]["lens"](null)(b)(null)(null)(f)(g)(null)(null)(null)(null)(null)(null)(null)
  )(
    exports["Project"][
    "_NameId 574 (ModuleNameHash 6572110738942894159)"
    ]["fit"](null)(null)(c)(null)(null)(g)(h)(i)(null)(k)(l)(m)(null)
  );
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
] = {};
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["goal"] = a => b => c => d => e => f => g => h => i => j => k => l => m => d(c);
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["b"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_PW["max"](
    exports["Project"]["based"](null)(null)(null)(null)(null)(null)(null)(g)(null)(null)(null)(k)(null)
  )(h);
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["goalBound"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_PW["≤trans"](null)(null)(null)(l(c))(
    z_jAgda_PW["≤trans"](null)(null)(null)(z_jAgda_PW["max-left"](k)(g))(
      z_jAgda_PW["max-left"](
        exports["Project"]["based"](null)(null)(null)(null)(null)(null)(null)(g)(null)(null)(null)(k)(null)
      )(h)
  ) );
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["ng"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_Hilbert["notP"](
    exports["Project"][
    "_NameId 574 (ModuleNameHash 6572110738942894159)"
    ]["goal"](null)(null)(c)(d)(null)(null)(null)(null)(null)(null)(null)(null)(null)
  );
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["ngBound"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
    exports["Project"][
    "_NameId 574 (ModuleNameHash 6572110738942894159)"
    ]["goalBound"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)(k)(l)(null)
  )(z_jAgda_PW["_≤_"]["z≤"](null));
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["nngBound"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
    exports["Project"][
    "_NameId 574 (ModuleNameHash 6572110738942894159)"
    ]["ngBound"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)(k)(l)(null)
  )(z_jAgda_PW["_≤_"]["z≤"](null));
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["blasted"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_Hilbert["_⊢_"]["mp"](
    z_jAgda_Hilbert["notP"](
      z_jAgda_Hilbert["notP"](
        exports["Project"][
        "_NameId 574 (ModuleNameHash 6572110738942894159)"
        ]["goal"](null)(null)(c)(d)(null)(null)(null)(null)(null)(null)(null)(null)(null)
  ) ) )(null)(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["DNE"](null))
  )(
    z_jAgda_Hilbert["_⊢_"]["mp"](z_jAgda_PW["Prop"]["noP"])(null)(
      z_jAgda_Hilbert["_⊢_"]["ax"](null)(
        z_jAgda_Hilbert["Ax"]["K"](null)(null)
    ) )(f)
  );
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["lens"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_PW["≤trans"](null)(null)(null)(
    z_jAgda_PW["≤refl"]( (
        n => o => agdaRTS.uprimIntegerPlus(n,o)
      )(4n)(
        z_jAgda_HilbertBounds["lines"](null)(null)(f)
  ) ) )(
    z_jAgda_PWSize["≤sum-right"]( (
        n => o => agdaRTS.uprimIntegerPlus(n,o)
      )(
        z_jAgda_HilbertBounds["lines"](null)(null)(e)
      )( (
          n => o => agdaRTS.uprimIntegerMultiply(n,o)
        )(b)(2n)
    ) )( (
        n => o => agdaRTS.uprimIntegerPlus(n,o)
      )(5n)(
        z_jAgda_HilbertBounds["lines"](null)(null)(f)
  ) ) );
exports["Project"][
"_NameId 574 (ModuleNameHash 6572110738942894159)"
]["fit"] = a => b => c => d => e => f => g => h => i => j => k => l => m => z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
    z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(
      z_jAgda_HilbertBounds["arr-depth"](null)(null)(null)(
        exports["Project"][
        "_NameId 574 (ModuleNameHash 6572110738942894159)"
        ]["nngBound"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)(k)(l)(null)
      )(
        exports["Project"][
        "_NameId 574 (ModuleNameHash 6572110738942894159)"
        ]["goalBound"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)(k)(l)(null)
  ) ) )(
    z_jAgda_HilbertBounds["Fits"]["M"](null)(null)(null)(null)(
      z_jAgda_HilbertBounds["Fits"]["A"](null)(null)(
        z_jAgda_HilbertBounds["K-depth"](null)(null)(null)(z_jAgda_PW["_≤_"]["z≤"](null))(
          exports["Project"][
          "_NameId 574 (ModuleNameHash 6572110738942894159)"
          ]["ngBound"](null)(null)(c)(null)(null)(null)(g)(h)(null)(null)(k)(l)(null)
    ) ) )(
      z_jAgda_HilbertBounds["fit-mono"](null)(null)(null)(null)(f)(
        z_jAgda_PW["max-right"](
          exports["Project"]["based"](null)(null)(null)(null)(null)(null)(null)(g)(null)(null)(null)(k)(null)
        )(h)
      )(j)
  ) );
exports["Project"]["branchLabels"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => z_jAgda_PWWidthBoundedOps["inherited"](null)(null)(b)(0n)(d)(
    z_jAgda_PWBridge["asFin"](null)(c)(null)
  )(f)(o);
exports["Project"][
"_NameId 608 (ModuleNameHash 6572110738942894159)"
] = {};
exports["Project"][
"_NameId 608 (ModuleNameHash 6572110738942894159)"
]["via"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => s => t => u => v => w => w;
exports["Project"]["outsideLabels"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
    z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(
      z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(
        z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(
          z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(o)(z_jAgda_PWEncoding["Narrow"]["F"])
        )(z_jAgda_PWEncoding["Narrow"]["F"])
      )(o)
  ) )(
    z_jAgda_PWEncoding["Labels"]["mp"](null)(null)(null)(null)(null)(
      z_jAgda_PWEncoding["Labels"]["ax"](null)(null)(null)(
        z_jAgda_PWEncoding["K-narrow"](null)(null)(null)(z_jAgda_PWEncoding["Narrow"]["F"])(
          z_jAgda_PWEncoding["Narrow"]["I"](null)(null)(o)(z_jAgda_PWEncoding["Narrow"]["F"])
    ) ) )(p)
  );
exports["projectFamily"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWUniform["family"](
      j => exports["Limited"]["derivation"](
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["piece"](a)(b)(c)(null)(e)(null)(null)(h)(i)(j)
  ) )(
    z_jAgda_PWUniform["by"](
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["cost"](a)(null)(c)(null)(null)(f)(null)(h)(i)
    )(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["size"](a)(b)(c)(null)(e)(f)(null)(h)(i)
  ) )(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["height′"](null)(b)(null)(null)(null)(null)(null)(h)(i)
  )(
      j => exports["Limited"]["covered"](
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["piece"](a)(b)(c)(null)(e)(null)(null)(h)(i)(j)
  ) )(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["widthPoly"](null)(b)(c)(null)(e)(f)(g)(h)(i)
  )(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["allLabels"](a)(b)(c)(null)(e)(f)(g)(h)(i)
  );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["n"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["evalT"](a)(c(j));
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["m"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_PW["translate"](b)(z_jAgda_PW["extend"](k)(c(j)));
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["gd"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["translate"](exports["guard"](a))(z_jAgda_PW["extend"](e(j))(c(j)));
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["band"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWUniform["term-feasible"](a)(c)(f);
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["cost"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWSize["Poly"]["plus"](
    z_jAgda_PWSize["Poly"]["plus"](
      z_jAgda_PWSize["Poly"]["times"](
        z_jAgda_PWUniform["Polynomial"]["expression"](
          exports[
          "_NameId 676 (ModuleNameHash 6572110738942894159)"
          ]["band"](a)(null)(c)(null)(null)(f)(null)(null)(null)
      ) )(z_jAgda_PWSize["Poly"]["K"](2n))
    )(
      z_jAgda_PWUniform["Polynomial"]["expression"](
        z_jAgda_PWUniform["Family"]["lines"](h)
  ) ) )(
    z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](5n))(
      z_jAgda_PWUniform["Polynomial"]["expression"](
        z_jAgda_PWUniform["Family"]["lines"](i)
  ) ) );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["At"] = {};
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["At"]["size"] = a => b => c => d => e => f => g => h => i => j => exports["Project"]["size"](null)(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["n"](a)(null)(c)(null)(null)(null)(null)(null)(null)(j)
  )(null)(null)(null)(
    z_jAgda_PWUniform["Family"]["proof"](h)(j)
  )(
    z_jAgda_PWUniform["Family"]["proof"](i)(j)
  )(null)(null)(null)(null)(null)(null);
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["height′"] = a => b => c => d => e => f => g => h => i => (
    j => k => agdaRTS.uprimIntegerPlus(j,k)
  )(3n)(
    z_jAgda_PW["max"](
      z_jAgda_PW["max"](z_jAgda_PW["rank"](b))(
        z_jAgda_PWUniform["Family"]["ceiling"](h)
    ) )(
      z_jAgda_PWUniform["Family"]["ceiling"](i)
  ) );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["piece"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWBridge["boolCase"]( (
      k => l => agdaRTS.uprimIntegerLessThan(k,l)
    )(e(j))(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["n"](a)(null)(c)(null)(null)(null)(null)(null)(null)(j)
  ) )(null)(
    exports["Project"]["branch"](null)(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["n"](a)(null)(c)(null)(null)(null)(null)(null)(null)(j)
    )(e(j))(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["m"](null)(b)(c)(null)(null)(null)(null)(null)(null)(j)
    )(null)(
      z_jAgda_PWUniform["Family"]["proof"](h)(j)
    )(null)(
      z_jAgda_PWUniform["Family"]["ceiling"](h)
    )(
      z_jAgda_PWUniform["Family"]["ceiling"](i)
    )(
      z_jAgda_PWUniform["Family"]["fits"](h)(j)
    )(null)(z_jAgda_PW["rank"](b))(
        k => z_jAgda_PW["depth-bound"](b)(z_jAgda_PW["extend"](k)(c(j)))
  ) )(
      k => exports["Project"]["outside"](null)(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["n"](a)(null)(c)(null)(null)(null)(null)(null)(null)(j)
    )(e(j))(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["m"](null)(b)(c)(null)(null)(null)(null)(null)(null)(j)
    )(null)(
      z_jAgda_PWUniform["Family"]["proof"](h)(j)
    )(
      z_jAgda_PWUniform["Family"]["proof"](i)(j)
    )(
      z_jAgda_PWUniform["Family"]["ceiling"](h)
    )(
      z_jAgda_PWUniform["Family"]["ceiling"](i)
    )(null)(
      z_jAgda_PWUniform["Family"]["fits"](i)(j)
    )(z_jAgda_PW["rank"](b))(
        l => z_jAgda_PW["depth-bound"](b)(z_jAgda_PW["extend"](l)(c(j)))
    )(null)
  );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["size"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PW["≤trans"](null)(null)(null)(
    exports["Limited"]["count"](
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["piece"](a)(b)(c)(null)(e)(null)(null)(h)(i)(j)
  ) )(
    z_jAgda_PWSize["sum-mono"](null)( (
        k => l => agdaRTS.uprimIntegerPlus(k,l)
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Polynomial"]["expression"](
            z_jAgda_PWUniform["Family"]["lines"](h)
        ) )(z_jAgda_PWUniform["norm"](j))
      )( (
          k => l => agdaRTS.uprimIntegerMultiply(k,l)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Polynomial"]["expression"](
              exports[
              "_NameId 676 (ModuleNameHash 6572110738942894159)"
              ]["band"](a)(null)(c)(null)(null)(f)(null)(null)(null)
          ) )(z_jAgda_PWUniform["norm"](j))
        )(
          z_jAgda_PWSize["value"](z_jAgda_PWSize["Poly"]["K"](2n))(z_jAgda_PWUniform["norm"](j))
    ) ) )(null)(
      z_jAgda_PWSize["value"](
        z_jAgda_PWSize["Poly"]["plus"](z_jAgda_PWSize["Poly"]["K"](5n))(
          z_jAgda_PWUniform["Polynomial"]["expression"](
            z_jAgda_PWUniform["Family"]["lines"](i)
      ) ) )(z_jAgda_PWUniform["norm"](j))
    )(
      z_jAgda_PWSize["sum-mono"](null)( (
          k => l => agdaRTS.uprimIntegerMultiply(k,l)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Polynomial"]["expression"](
              exports[
              "_NameId 676 (ModuleNameHash 6572110738942894159)"
              ]["band"](a)(null)(c)(null)(null)(f)(null)(null)(null)
          ) )(z_jAgda_PWUniform["norm"](j))
        )(
          z_jAgda_PWSize["value"](z_jAgda_PWSize["Poly"]["K"](2n))(z_jAgda_PWUniform["norm"](j))
      ) )(null)(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Polynomial"]["expression"](
            z_jAgda_PWUniform["Family"]["lines"](h)
        ) )(z_jAgda_PWUniform["norm"](j))
      )(
        z_jAgda_PWSize["prod-mono"](null)(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Polynomial"]["expression"](
              exports[
              "_NameId 676 (ModuleNameHash 6572110738942894159)"
              ]["band"](a)(null)(c)(null)(null)(f)(null)(null)(null)
          ) )(z_jAgda_PWUniform["norm"](j))
        )(null)(
          z_jAgda_PWSize["value"](z_jAgda_PWSize["Poly"]["K"](2n))(z_jAgda_PWUniform["norm"](j))
        )(
          z_jAgda_PWUniform["Polynomial"]["bounds"](
            exports[
            "_NameId 676 (ModuleNameHash 6572110738942894159)"
            ]["band"](a)(null)(c)(null)(null)(f)(null)(null)(null)
          )(j)
        )(z_jAgda_PW["≤refl"](2n))
      )(
        z_jAgda_PWUniform["Polynomial"]["bounds"](
          z_jAgda_PWUniform["Family"]["lines"](h)
        )(j)
    ) )(
      z_jAgda_PWSize["sum-mono"](null)(5n)(null)(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Polynomial"]["expression"](
            z_jAgda_PWUniform["Family"]["lines"](i)
        ) )(z_jAgda_PWUniform["norm"](j))
      )(z_jAgda_PW["≤refl"](5n))(
        z_jAgda_PWUniform["Polynomial"]["bounds"](
          z_jAgda_PWUniform["Family"]["lines"](i)
        )(j)
  ) ) );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["matrix-bound"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWUniform["mass-feasible"](b)(z_jAgda_PWUniform["bind"](e)(c))(
    z_jAgda_PWUniform["env-bind"](null)(null)(g)(f)
  );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["widthPoly"] = a => b => c => d => e => f => g => h => i => z_jAgda_PWSize["Poly"]["plus"](
    z_jAgda_PWSize["Poly"]["plus"](
      z_jAgda_PWUniform["Family"]["width"](h)
    )(
      z_jAgda_PWUniform["Family"]["width"](i)
  ) )(
    z_jAgda_PWUniform["Polynomial"]["expression"](
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["matrix-bound"](null)(b)(c)(null)(e)(f)(g)(null)(null)
  ) );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["cap"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWSize["value"](
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["widthPoly"](null)(b)(c)(null)(e)(f)(g)(h)(i)
  )(z_jAgda_PWUniform["norm"](j));
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["flatCap"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWEncoding["labels-mono"](
    z_jAgda_PWSize["value"](
      z_jAgda_PWUniform["Family"]["width"](h)
    )(z_jAgda_PWUniform["norm"](j))
  )(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["cap"](null)(b)(c)(null)(e)(f)(g)(h)(i)(j)
  )(null)(
    z_jAgda_PW["translate"](z_jAgda_PW["Formula"]["allB"](a)(b))(c(j))
  )(
    z_jAgda_PWUniform["Family"]["proof"](h)(j)
  )(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      z_jAgda_PWSize["≤sum-left"](
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Family"]["width"](h)
        )(z_jAgda_PWUniform["norm"](j))
      )(null)
    )(
      z_jAgda_PWSize["≤sum-left"]( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](h)
          )(z_jAgda_PWUniform["norm"](j))
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](i)
          )(z_jAgda_PWUniform["norm"](j))
      ) )(null)
  ) )(
    z_jAgda_PWUniform["Family"]["labels"](h)(j)
  );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["guardCap"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWEncoding["labels-mono"](
    z_jAgda_PWSize["value"](
      z_jAgda_PWUniform["Family"]["width"](i)
    )(z_jAgda_PWUniform["norm"](j))
  )(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["cap"](null)(b)(c)(null)(e)(f)(g)(h)(i)(j)
  )(null)(
    z_jAgda_PW["translate"](exports["guard"](a))(z_jAgda_PW["extend"](e(j))(c(j)))
  )(
    z_jAgda_PWUniform["Family"]["proof"](i)(j)
  )(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      z_jAgda_PWSize["≤sum-right"](
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Family"]["width"](h)
        )(z_jAgda_PWUniform["norm"](j))
      )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Family"]["width"](i)
        )(z_jAgda_PWUniform["norm"](j))
    ) )(
      z_jAgda_PWSize["≤sum-left"]( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](h)
          )(z_jAgda_PWUniform["norm"](j))
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](i)
          )(z_jAgda_PWUniform["norm"](j))
      ) )(null)
  ) )(
    z_jAgda_PWUniform["Family"]["labels"](i)(j)
  );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["goalCap"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_PWEncoding["narrow-from-mass"](
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["cap"](null)(b)(c)(null)(e)(f)(g)(h)(i)(j)
  )(
    exports[
    "_NameId 676 (ModuleNameHash 6572110738942894159)"
    ]["m"](null)(b)(c)(null)(null)(null)(null)(null)(null)(j)(e(j))
  )(
    z_jAgda_PW["≤trans"](null)(null)(null)(
      z_jAgda_PWUniform["Polynomial"]["bounds"](
        exports[
        "_NameId 676 (ModuleNameHash 6572110738942894159)"
        ]["matrix-bound"](null)(b)(c)(null)(e)(f)(g)(null)(null)
      )(j)
    )(
      z_jAgda_PWSize["≤sum-right"]( (
          k => l => agdaRTS.uprimIntegerPlus(k,l)
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](h)
          )(z_jAgda_PWUniform["norm"](j))
        )(
          z_jAgda_PWSize["value"](
            z_jAgda_PWUniform["Family"]["width"](i)
          )(z_jAgda_PWUniform["norm"](j))
      ) )(
        z_jAgda_PWSize["value"](
          z_jAgda_PWUniform["Polynomial"]["expression"](
            exports[
            "_NameId 676 (ModuleNameHash 6572110738942894159)"
            ]["matrix-bound"](null)(b)(c)(null)(e)(f)(g)(null)(null)
        ) )(z_jAgda_PWUniform["norm"](j))
  ) ) );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["split"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    l,
    {
      "false": () => p(null),
      "true": () => o(null)
  } );
exports[
"_NameId 676 (ModuleNameHash 6572110738942894159)"
]["allLabels"] = a => b => c => d => e => f => g => h => i => j => exports[
  "_NameId 676 (ModuleNameHash 6572110738942894159)"
  ]["split"](null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)( (
      k => l => agdaRTS.uprimIntegerLessThan(k,l)
    )(e(j))(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["n"](a)(null)(c)(null)(null)(null)(null)(null)(null)(j)
  ) )(null)(null)(
    exports["Project"]["branchLabels"](null)(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["n"](a)(null)(c)(null)(null)(null)(null)(null)(null)(j)
    )(e(j))(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["m"](null)(b)(c)(null)(null)(null)(null)(null)(null)(j)
    )(null)(
      z_jAgda_PWUniform["Family"]["proof"](h)(j)
    )(null)(null)(null)(null)(null)(null)(null)(null)(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["flatCap"](a)(b)(c)(null)(e)(f)(g)(h)(i)(j)
  ) )(
      k => exports["Project"]["outsideLabels"](null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["goalCap"](null)(b)(c)(null)(e)(f)(g)(h)(i)(j)
    )(
      exports[
      "_NameId 676 (ModuleNameHash 6572110738942894159)"
      ]["guardCap"](a)(b)(c)(null)(e)(f)(g)(h)(i)(j)
    )(null)
  );
exports["quantified"] = a => b => c => d => exports["converts"](
    exports["ReadAll"]["result"](a)(null)(c)(d)
  )(
    exports[
    "_NameId 826 (ModuleNameHash 6572110738942894159)"
    ]["into"](a)(null)(c)(d)
  );
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
]["into"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => exports["Converts"]["reflect"](d)(
    z_jAgda_PWUniform["bind"](
        r => l(z_jAgda_PWUniform["Map"]["act"](n)(r))
    )(
      z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["_∘_"](i)(n))
  ) )(o)(
    z_jAgda_PWUniform["env-bind"](null)(null)(z_jAgda_PWUniform["pull"](null)(m)(n))(
      exports[
      "_NameId 826 (ModuleNameHash 6572110738942894159)"
      ][
      "_NameId 862 (ModuleNameHash 6572110738942894159)"
      ]["bound′"](null)(null)(null)(null)(null)(null)(g)(null)(i)(null)(null)(null)(null)(n)(null)(null)(null)
  ) )(
    exports["projectFamily"](a)(c)(
      exports[
      "_NameId 826 (ModuleNameHash 6572110738942894159)"
      ][
      "_NameId 862 (ModuleNameHash 6572110738942894159)"
      ]["e′"](null)(null)(null)(null)(e)(null)(null)(null)(i)(null)(null)(null)(null)(n)(null)(null)(null)
    )(null)(
      exports[
      "_NameId 826 (ModuleNameHash 6572110738942894159)"
      ][
      "_NameId 862 (ModuleNameHash 6572110738942894159)"
      ]["x′"](null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(null)(l)(null)(n)(null)(null)(null)
    )(
      exports[
      "_NameId 826 (ModuleNameHash 6572110738942894159)"
      ][
      "_NameId 862 (ModuleNameHash 6572110738942894159)"
      ]["bound′"](null)(null)(null)(null)(null)(null)(g)(null)(i)(null)(null)(null)(null)(n)(null)(null)(null)
    )(z_jAgda_PWUniform["pull"](null)(m)(n))(
      exports[
      "_NameId 826 (ModuleNameHash 6572110738942894159)"
      ][
      "_NameId 862 (ModuleNameHash 6572110738942894159)"
      ]["fl′"](a)(null)(c)(null)(e)(null)(null)(h)(i)(null)(k)(null)(null)(n)(null)(p)(null)
    )(q)
  );
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
][
"_NameId 862 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
][
"_NameId 862 (ModuleNameHash 6572110738942894159)"
]["e′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => z_jAgda_PWUniform["atIndex"](e)(z_jAgda_PWUniform["_∘_"](i)(n));
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
][
"_NameId 862 (ModuleNameHash 6572110738942894159)"
]["x′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => l(z_jAgda_PWUniform["Map"]["act"](n)(r));
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
][
"_NameId 862 (ModuleNameHash 6572110738942894159)"
]["bound′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => z_jAgda_PWUniform["env-pull"](null)(g)(z_jAgda_PWUniform["_∘_"](i)(n));
exports[
"_NameId 826 (ModuleNameHash 6572110738942894159)"
][
"_NameId 862 (ModuleNameHash 6572110738942894159)"
]["fl′"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => z_jAgda_PWUniform["weakenFamily"](
      r => z_jAgda_PW["translate"](z_jAgda_PW["Formula"]["allB"](a)(c))(e(r))
  )(null)(null)(z_jAgda_PWUniform["_∘_"](i)(n))(
      r => z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(
      k(z_jAgda_PWUniform["Map"]["act"](n)(r))
    )(p(r))
  )(h);
exports["rightSpelling"] = a => b => c => (c[0] == "implies-form") ? (a[0] == "imp") ? (b[0] == "arr") ? (d => e => agdaRTS.primSeq(d,e))(b[1])(
    (d => e => agdaRTS.primSeq(d,e))(b[2])(
      exports["arrow"](null)(null)(a[1])(a[2])(exports["leaf"](null))(exports["leaf"](null))
  ) )
  : undefined
  : undefined
  : (c[0] == "not-form") ? (a[0] == "neg") ? (b[0] == "arr") ? (d => e => agdaRTS.primSeq(d,e))(b[1])(
    exports["equiv"](null)(
      z_jAgda_PW["Formula"]["imp"](a[1])(z_jAgda_PW["Formula"]["bot"])
    )(a)(
      exports["arrow"](null)(null)(a[1])(z_jAgda_PW["Formula"]["bot"])(exports["leaf"](null))(exports["leaf"](null))
    )(
        d => z_jAgda_Hilbert["Ax"]["ni"](null)
    )(
        d => z_jAgda_Hilbert["Ax"]["ne"](null)
  ) )
  : undefined
  : undefined
  : (c[0] == "and-form") ? (a[0] == "conj") ? (b[0] == "arr") ? (b[1][0] == "arr") ? (d => e => agdaRTS.primSeq(d,e))(b[1][1])(
    (b[1][2][0] == "arr") ? (d => e => agdaRTS.primSeq(d,e))(b[1][2][1])(
      exports["equiv"](null)(
        z_jAgda_PW["Formula"]["imp"](
          z_jAgda_PW["Formula"]["imp"](a[1])(
            z_jAgda_PW["Formula"]["imp"](a[2])(z_jAgda_PW["Formula"]["bot"])
        ) )(z_jAgda_PW["Formula"]["bot"])
      )(a)(
        exports["arrow"](null)(null)(
          z_jAgda_PW["Formula"]["imp"](a[1])(
            z_jAgda_PW["Formula"]["imp"](a[2])(z_jAgda_PW["Formula"]["bot"])
        ) )(z_jAgda_PW["Formula"]["bot"])(
          exports["arrow"](null)(null)(a[1])(
            z_jAgda_PW["Formula"]["imp"](a[2])(z_jAgda_PW["Formula"]["bot"])
          )(exports["leaf"](null))(
            exports["arrow"](null)(null)(a[2])(z_jAgda_PW["Formula"]["bot"])(exports["leaf"](null))(exports["leaf"](null))
        ) )(exports["leaf"](null))
      )(
          d => z_jAgda_Hilbert["Ax"]["ci"](null)(null)
      )(
          d => z_jAgda_Hilbert["Ax"]["ce"](null)(null)
    ) )
    : undefined
  )
  : undefined
  : undefined
  : undefined
  : (c[0] == "or-form") ? (a[0] == "disj") ? (b[0] == "arr") ? (b[1][0] == "arr") ? (d => e => agdaRTS.primSeq(d,e))(b[1][1])(
    (d => e => agdaRTS.primSeq(d,e))(b[2])(
      exports["equiv"](null)(
        z_jAgda_PW["Formula"]["imp"](
          z_jAgda_PW["Formula"]["imp"](a[1])(z_jAgda_PW["Formula"]["bot"])
        )(a[2])
      )(a)(
        exports["arrow"](null)(null)(
          z_jAgda_PW["Formula"]["imp"](a[1])(z_jAgda_PW["Formula"]["bot"])
        )(a[2])(
          exports["arrow"](null)(null)(a[1])(z_jAgda_PW["Formula"]["bot"])(exports["leaf"](null))(exports["leaf"](null))
        )(exports["leaf"](null))
      )(
          d => z_jAgda_Hilbert["Ax"]["oi"](null)(null)
      )(
          d => z_jAgda_Hilbert["Ax"]["oe"](null)(null)
  ) ) )
  : undefined
  : undefined
  : undefined
  : (c[0] == "all-form") ? (a[0] == "allB") ? (b[0] == "all") ? (b[1][0] == "arr") ? (d => e => agdaRTS.primSeq(d,e))(b[1][2])(
    exports["quantified"](a[1])(null)(a[2])(exports["leaf"](null))
  )
  : undefined
  : undefined
  : undefined
  : (c[0] == "ex-form") ? (a[0] == "exB") ? (b[0] == "arr") ? (b[1][0] == "all") ? (b[1][1][0] == "arr") ? (b[1][1][2][0] == "bounded") ? (d => e => agdaRTS.primSeq(d,e))(b[1][1][2][1])(
    exports["equiv"](null)(
      z_jAgda_PW["Formula"]["imp"](
        z_jAgda_PW["Formula"]["allB"](a[1])(
          z_jAgda_PW["Formula"]["imp"](a[2])(z_jAgda_PW["Formula"]["bot"])
      ) )(z_jAgda_PW["Formula"]["bot"])
    )(a)(
      exports[
      "_NameId 918 (ModuleNameHash 6572110738942894159)"
      ]["intermediate"](a[1])(a[2])
    )(
        d => z_jAgda_Hilbert["Ax"]["ei"](z_jAgda_PW["evalT"](a[1])(d))(0n)(
          e => z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](e)(d))
    ) )(
        d => z_jAgda_Hilbert["Ax"]["ee"](z_jAgda_PW["evalT"](a[1])(d))(0n)(
          e => z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](e)(d))
  ) ) )
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined;
exports[
"_NameId 918 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 918 (ModuleNameHash 6572110738942894159)"
]["nc"] = a => b => exports["equiv"](null)(z_jAgda_PW["Formula"]["neg"](b))(
    z_jAgda_PW["Formula"]["imp"](b)(z_jAgda_PW["Formula"]["bot"])
  )(exports["leaf"](null))(
      c => z_jAgda_Hilbert["Ax"]["ne"](null)
  )(
      c => z_jAgda_Hilbert["Ax"]["ni"](null)
  );
exports[
"_NameId 918 (ModuleNameHash 6572110738942894159)"
]["intermediate"] = a => b => exports["arrow"](null)(null)(
    z_jAgda_PW["Formula"]["allB"](a)(
      z_jAgda_PW["Formula"]["imp"](b)(z_jAgda_PW["Formula"]["bot"])
  ) )(z_jAgda_PW["Formula"]["bot"])(
    exports["quantified"](a)(null)(
      z_jAgda_PW["Formula"]["imp"](b)(z_jAgda_PW["Formula"]["bot"])
    )(
      exports[
      "_NameId 918 (ModuleNameHash 6572110738942894159)"
      ]["nc"](null)(b)
  ) )(exports["leaf"](null));
exports["spellingU"] = a => b => c => d => e => f => (a[0] == "bounded") ? z_jAgda_PWBridge["both"](
    exports["Converts"]["reflect"](
      exports[
      "_NameId 958 (ModuleNameHash 6572110738942894159)"
      ]["c"](a[1])(b)(c)(null)(null)(null)
    )(d)(e)(f)
  )(
    exports["Converts"]["readBack"](
      exports[
      "_NameId 958 (ModuleNameHash 6572110738942894159)"
      ]["c"](a[1])(b)(c)(null)(null)(null)
    )(d)(e)(f)
  )
  : undefined;
exports[
"_NameId 958 (ModuleNameHash 6572110738942894159)"
] = {};
exports[
"_NameId 958 (ModuleNameHash 6572110738942894159)"
]["c"] = a => b => c => d => e => f => exports["rightSpelling"](a)(b)(c);

;export default exports;

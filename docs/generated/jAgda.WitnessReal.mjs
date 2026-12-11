import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Witness  from "./jAgda.Witness.mjs";

const exports = {};

exports["WithTag"] = {};
exports["idIncl"] = a => b => c => c;
exports["WithTag"]["keep"] = a => b => ["keep",a,b];
exports["WithTag"]["template"] = a => ["template",a];
exports["renameT"] = a => b => c => d => e => f => g => (g[0] == "ordinary") ? z_jAgda_Witness["Tagged"]["ordinary"](null)(f(d)(g[2]))
  : (g[0] == "schema") ? z_jAgda_Witness["Tagged"]["schema"](null)(g[2])
  : (g[0] == "apply") ? z_jAgda_Witness["Tagged"]["apply"](g[1])(null)(
    exports["renameT"](null)(null)(null)(z_jAgda_Witness["F"]["_⇒_"](g[1])(d))(null)(f)(g[3])
  )(
    exports["renameT"](null)(null)(null)(g[1])(null)(f)(g[4])
  )
  : (g[0] == "letLine") ? z_jAgda_Witness["Tagged"]["letLine"](g[1])(null)(
    exports["renameT"](null)(null)(null)(g[1])(null)(f)(g[3])
  )(
    exports["renameT"](null)(null)(null)(d)(null)(
      z_jAgda_Witness["lift"](null)(null)(null)(f)
    )(g[4])
  )
  : (g[0] == "tag") ? g
  : undefined;
exports["tagLines"] = a => b => c => d => e => f => g => (g[0] == "hyp") ? f(d)(g[2])
  : (g[0] == "ax") ? z_jAgda_Witness["Tagged"]["schema"](null)(g[2])
  : (g[0] == "_·_") ? z_jAgda_Witness["Tagged"]["apply"](g[1])(null)(
    exports["tagLines"](null)(null)(null)(z_jAgda_Witness["F"]["_⇒_"](g[1])(d))(null)(f)(g[3])
  )(
    exports["tagLines"](null)(null)(null)(g[1])(null)(f)(g[4])
  )
  : (g[0] == "name") ? z_jAgda_Witness["Tagged"]["letLine"](g[1])(null)(
    exports["tagLines"](null)(null)(null)(g[1])(null)(f)(g[3])
  )(
    exports["tagLines"](null)(null)(null)(d)(null)(
      exports[
      "_NameId 134 (ModuleNameHash 4690111523049080295)"
      ]["ext"](null)(null)(null)(null)(null)(f)(null)(null)(null)
    )(g[4])
  )
  : undefined;
exports[
"_NameId 134 (ModuleNameHash 4690111523049080295)"
] = {};
exports[
"_NameId 134 (ModuleNameHash 4690111523049080295)"
]["ext"] = a => b => c => d => e => f => g => h => i => j => k => (k[0] == "here") ? z_jAgda_Witness["Tagged"]["ordinary"](null)(k)
  : (k[0] == "old") ? exports["renameT"](null)(null)(null)(j)(null)(z_jAgda_Witness["Extend"]["old"])(f(j)(k[2]))
  : undefined;
exports["instanceRefuter"] = a => b => c => d => e => f => g => h => i => z_jAgda_Witness["Der"]["_·_"](z_jAgda_Witness["at"](null)(c)(f))(null)(
    z_jAgda_Witness["Der"]["hyp"](null)(
      h(
        z_jAgda_Witness["neg"](z_jAgda_Witness["at"](null)(c)(f))
      )(
        e(
          z_jAgda_Witness["neg"](z_jAgda_Witness["at"](null)(c)(f))
        )(exports["WithTag"]["template"](f))
  ) ) )(i);
exports["probe"] = a => b => c => d => exports["tagLines"](null)(null)(null)(z_jAgda_Witness["F"]["bot"])(null)(
    exports[
    "_NameId 176 (ModuleNameHash 4690111523049080295)"
    ]["classify"](null)(null)(null)(null)
  )(
    d(null)(exports["WithTag"]["keep"])(
      exports["instanceRefuter"](null)(null)(c)
  ) );
exports[
"_NameId 176 (ModuleNameHash 4690111523049080295)"
] = {};
exports[
"_NameId 176 (ModuleNameHash 4690111523049080295)"
]["classify"] = a => b => c => d => e => f => (f[0] == "keep") ? z_jAgda_Witness["Tagged"]["ordinary"](null)(f[2])
  : (f[0] == "template") ? z_jAgda_Witness["Tagged"]["tag"](f[1])
  : undefined;
exports["readExists"] = a => b => c => d => z_jAgda_Witness["extract"](a)(null)(c)(exports["probe"](null)(null)(c)(d));
exports["reflectExists"] = a => b => c => d => e => f => g => (d[0] == "_,_") ? g(e)(h => i => i)(d[1])(e)(h => i => i)(
    z_jAgda_Witness["rename"](null)(null)(z_jAgda_Witness["at"](null)(c)(d[1]))(f)(d[2])
  )
  : undefined;
exports["induction"] = a => b => c => d => e => z_jAgda_Witness["runRegister"](a)(null)(c)(
    exports["probe"](null)(null)(
      c(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
    ) )(d)
  )(
    exports[
    "_NameId 264 (ModuleNameHash 4690111523049080295)"
    ]["getStep"](null)(null)(c)(null)(e)
  );
exports[
"_NameId 264 (ModuleNameHash 4690111523049080295)"
] = {};
exports[
"_NameId 264 (ModuleNameHash 4690111523049080295)"
]["getStep"] = a => b => c => d => e => f => g => h => exports["probe"](null)(null)(
    c(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](f)(g)
  ) )(
    e(f)(g)(null)(z_jAgda_Witness["Extend"]["old"])(
      exports["reflectExists"](null)(null)(c(g))(
        z_jAgda_Agda_Builtin_Sigma["_,_"](h)(
          z_jAgda_Witness["Der"]["hyp"](null)(z_jAgda_Witness["Extend"]["here"])
  ) ) ) );
exports["inductionRealiser"] = a => b => c => d => e => f => g => exports["reflectExists"](null)(null)(c(f))(
    exports["induction"](a)(null)(c)(d)(e)(f)
  )(null);

;export default exports;

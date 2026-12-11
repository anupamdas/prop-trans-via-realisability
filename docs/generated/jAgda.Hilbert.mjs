import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["Ax"] = {};
exports["_∈_"] = {};
exports["_⊢_"] = {};
exports["Fin"] = {};
exports["F"] = {};
exports["Bounded"] = {};
exports["notP"] = a => exports["_⇒_"](a)(z_jAgda_PW["Prop"]["noP"]);
exports["Ax"]["K"] = a => b => ["K",a,b];
exports["Ax"]["S"] = a => b => c => ["S",a,b,c];
exports["Ax"]["DNE"] = a => ["DNE",a];
exports["Ax"]["cons-and"] = a => b => ["cons-and",a,b];
exports["Ax"]["head-and"] = a => b => ["head-and",a,b];
exports["Ax"]["tail-and"] = a => b => ["tail-and",a,b];
exports["Ax"]["ni"] = a => ["ni",a];
exports["Ax"]["ne"] = a => ["ne",a];
exports["Ax"]["ci"] = a => b => ["ci",a,b];
exports["Ax"]["ce"] = a => b => ["ce",a,b];
exports["Ax"]["oi"] = a => b => ["oi",a,b];
exports["Ax"]["oe"] = a => b => ["oe",a,b];
exports["Ax"]["ei"] = a => b => c => ["ei",a,b,c];
exports["Ax"]["ee"] = a => b => c => ["ee",a,b,c];
exports["_∈_"]["here"] = a => ["here",a];
exports["_∈_"]["there"] = a => b => c => ["there",a,b,c];
exports["_⊢_"]["hyp"] = a => b => ["hyp",a,b];
exports["_⊢_"]["ax"] = a => b => ["ax",a,b];
exports["_⊢_"]["mp"] = a => b => c => d => ["mp",a,b,c,d];
exports["same"] = a => b => c => d => d;
exports["_then_"] = a => b => c => d => e => f => g => h => f(g)(e(g)(h));
exports["weaken"] = a => b => c => d => e => (e[0] == "hyp") ? exports["_⊢_"]["hyp"](null)(d(c)(e[2]))
  : (e[0] == "ax") ? exports["_⊢_"]["ax"](null)(e[2])
  : (e[0] == "mp") ? exports["_⊢_"]["mp"](e[1])(null)(
    exports["weaken"](null)(null)(exports["_⇒_"](e[1])(c))(d)(e[3])
  )(
    exports["weaken"](null)(null)(e[1])(d)(e[4])
  )
  : undefined;
exports["identity"] = a => b => exports["_⊢_"]["mp"](
    exports["_⇒_"](b)(exports["_⇒_"](b)(b))
  )(null)(
    exports["_⊢_"]["mp"](
      exports["_⇒_"](b)(
        exports["_⇒_"](exports["_⇒_"](b)(b))(b)
    ) )(null)(
      exports["_⊢_"]["ax"](null)(exports["Ax"]["S"](null)(null)(null))
    )(
      exports["_⊢_"]["ax"](null)(exports["Ax"]["K"](null)(null))
  ) )(
    exports["_⊢_"]["ax"](null)(exports["Ax"]["K"](null)(null))
  );
exports["deduct"] = a => b => c => d => (d[0] == "hyp") ? (d[2][0] == "here") ? exports["identity"](null)(b)
  : (d[2][0] == "there") ? exports["_⊢_"]["mp"](c)(null)(
    exports["_⊢_"]["ax"](null)(exports["Ax"]["K"](null)(null))
  )(exports["_⊢_"]["hyp"](null)(d[2][3]))
  : undefined
  : (d[0] == "ax") ? exports["_⊢_"]["mp"](c)(null)(
    exports["_⊢_"]["ax"](null)(exports["Ax"]["K"](null)(null))
  )(exports["_⊢_"]["ax"](null)(d[2]))
  : (d[0] == "mp") ? exports["_⊢_"]["mp"](exports["_⇒_"](b)(d[1]))(null)(
    exports["_⊢_"]["mp"](
      exports["_⇒_"](b)(exports["_⇒_"](d[1])(c))
    )(null)(
      exports["_⊢_"]["ax"](null)(exports["Ax"]["S"](null)(null)(null))
    )(
      exports["deduct"](null)(b)(exports["_⇒_"](d[1])(c))(d[3])
  ) )(
    exports["deduct"](null)(b)(d[1])(d[4])
  )
  : undefined;
exports["Fin"]["fz"] = a => ["fz",a];
exports["Fin"]["fs"] = a => b => ["fs",a,b];
exports["index"] = a => b => c => (c[0] == "fz") ? b
  : (c[0] == "fs") ? exports["index"](null)( (
      d => e => agdaRTS.uprimIntegerPlus(d,e)
    )(1n)(b)
  )(c[2])
  : undefined;
exports["collect"] = a => b => c => d => e => (b == 0n) ? exports["_⊢_"]["ax"](null)(exports["Ax"]["nil-and"])
  : (
    f => exports["_⊢_"]["mp"](
    z_jAgda_PW["Prop"]["allP"](
      z_jAgda_PW["build"](f)( (
          g => h => agdaRTS.uprimIntegerPlus(g,h)
        )(1n)(c)
      )(d)
  ) )(null)(
    exports["_⊢_"]["mp"](d(c))(null)(
      exports["_⊢_"]["ax"](null)(exports["Ax"]["cons-and"](null)(null))
    )(e(exports["Fin"]["fz"](null)))
  )(
    exports["collect"](null)(f)( (
        g => h => agdaRTS.uprimIntegerPlus(g,h)
      )(1n)(c)
    )(d)(g => e(exports["Fin"]["fs"](null)(g)))
  )
  )( (
      f => g => agdaRTS.uprimIntegerMinus(f,g)
    )(b)(1n)
  );
exports["project"] = a => b => c => d => e => f => (
    g => (e[0] == "fz") ? exports["_⊢_"]["mp"](
    z_jAgda_PW["Prop"]["allP"](
      z_jAgda_PW["Props"]["consP"](
        d(
          exports["index"](null)(c)(exports["Fin"]["fz"](null))
      ) )(
        z_jAgda_PW["build"](g)( (
            h => i => agdaRTS.uprimIntegerPlus(h,i)
          )(1n)(c)
        )(d)
  ) ) )(null)(
    exports["_⊢_"]["ax"](null)(exports["Ax"]["head-and"](null)(null))
  )(f)
  : (e[0] == "fs") ? exports["project"](null)(g)( (
      h => i => agdaRTS.uprimIntegerPlus(h,i)
    )(1n)(c)
  )(d)(e[2])(
    exports["_⊢_"]["mp"](
      z_jAgda_PW["Prop"]["allP"](
        z_jAgda_PW["Props"]["consP"](d(c))(
          z_jAgda_PW["build"](g)( (
              h => i => agdaRTS.uprimIntegerPlus(h,i)
            )(1n)(c)
          )(d)
    ) ) )(null)(
      exports["_⊢_"]["ax"](null)(exports["Ax"]["tail-and"](null)(null))
    )(f)
  )
  : undefined
  )( (
      g => h => agdaRTS.uprimIntegerMinus(g,h)
    )(b)(1n)
  );
exports["F"]["ground"] = a => ["ground",a];
exports["F"]["_⊃_"] = a => b => ["_⊃_",a,b];
exports["F"]["every"] = a => ["every",a];
exports["F"]["words"] = a => ["words",a];
exports["F"]["finite"] = a => b => c => ["finite",a,b,c];
exports["neg"] = a => exports["F"]["_⊃_"](a)(
    exports["F"]["ground"](z_jAgda_PW["Prop"]["noP"])
  );
exports["future"] = a => b => c => d => e => (a[0] == "ground") ? exports["weaken"](null)(null)(a[1])(d)(e)
  : (a[0] == "_⊃_") ? (
    f => g => e(f)(
    exports["_then_"](null)(null)(null)(null)(d)(g)
  )
  )
  : (a[0] == "every") ? (
    f => g => e(f)(
    exports["_then_"](null)(null)(null)(null)(d)(g)
  )
  )
  : (a[0] == "words") ? (
    f => g => e(f)(
    exports["_then_"](null)(null)(null)(null)(d)(g)
  )
  )
  : (a[0] == "finite") ? (
    f => g => e(f)(
    exports["_then_"](null)(null)(null)(null)(d)(g)
  )
  )
  : undefined;
exports["stable"] = a => b => c => (a[0] == "ground") ? exports["_⊢_"]["mp"](
    exports["notP"](exports["notP"](a[1]))
  )(null)(
    exports["_⊢_"]["ax"](null)(exports["Ax"]["DNE"](null))
  )(
    exports["deduct"](null)(exports["notP"](a[1]))(z_jAgda_PW["Prop"]["noP"])(
      c(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](
          z_jAgda_PW["Prop"]["impP"](a[1])(z_jAgda_PW["Prop"]["noP"])
        )(b)
      )(
          d => exports["_∈_"]["there"](null)(null)
      )(
          d => e => exports["_⊢_"]["mp"](a[1])(null)(
          exports["_⊢_"]["hyp"](null)(
            e(
              exports["_⇒_"](a[1])(z_jAgda_PW["Prop"]["noP"])
            )(exports["_∈_"]["here"](null))
  ) ) ) ) )
  : (a[0] == "_⊃_") ? (
    d => e => f => exports["stable"](a[2])(d)(
      g => h => i => c(g)(
      exports["_then_"](null)(null)(null)(null)(e)(h)
    )(
        j => k => l => i(j)(k)(
        l(j)(m => n => n)(
          exports["future"](a[1])(null)(null)(
            exports["_then_"](null)(null)(null)(null)(h)(k)
          )(f)
  ) ) ) )
  )
  : (a[0] == "every") ? (
    d => e => f => exports["stable"](a[1](f))(d)(
      g => h => i => c(g)(
      exports["_then_"](null)(null)(null)(null)(e)(h)
    )(
        j => k => l => i(j)(k)(l(j)(m => n => n)(f))
  ) )
  )
  : (a[0] == "words") ? (
    d => e => f => exports["stable"](a[1](f))(d)(
      g => h => i => c(g)(
      exports["_then_"](null)(null)(null)(null)(e)(h)
    )(
        j => k => l => i(j)(k)(l(j)(m => n => n)(f))
  ) )
  )
  : (a[0] == "finite") ? (
    d => e => f => exports["stable"](a[3](exports["index"](null)(a[2])(f)))(d)(
      g => h => i => c(g)(
      exports["_then_"](null)(null)(null)(null)(e)(h)
    )(
        j => k => l => i(j)(k)(l(j)(m => n => n)(f))
  ) )
  )
  : undefined;
exports["Bounded"]["bAtom"] = a => ["bAtom",a];
exports["Bounded"]["bArr"] = a => b => c => d => e => f => ["bArr",a,b,c,d,e,f];
exports["Bounded"]["bFinite"] = a => b => c => d => e => ["bFinite",a,b,c,d,e];
exports["Bounded"]["bEquiv"] = a => b => c => d => e => f => ["bEquiv",a,b,c,d,e,f];
exports["readback"] = a => b => c => d => e => (d[0] == "bAtom") ? e
  : (d[0] == "bArr") ? (a[0] == "_⊃_") ? (b[0] == "impP") ? exports["deduct"](null)(b[1])(b[2])(
    exports["readback"](a[2])(b[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(c)
    )(d[6])(
      e(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](b[1])(c)
      )(
          f => exports["_∈_"]["there"](null)(null)
      )(
        exports["reflect"](a[1])(b[1])(null)(d[5])(
          exports["_⊢_"]["hyp"](null)(exports["_∈_"]["here"](null))
  ) ) ) )
  : undefined
  : undefined
  : (d[0] == "bFinite") ? (a[0] == "finite") ? exports["collect"](null)(a[1])(a[2])(d[2])(
      f => exports["readback"](a[3](exports["index"](null)(a[2])(f)))(d[2](exports["index"](null)(a[2])(f)))(c)(d[5](exports["index"](null)(a[2])(f)))(e(c)(g => h => h)(f))
  )
  : undefined
  : (d[0] == "bEquiv") ? exports["_⊢_"]["mp"](d[2])(null)(exports["_⊢_"]["ax"](null)(d[5]))(
    exports["readback"](a)(d[2])(c)(d[4])(e)
  )
  : undefined;
exports["reflect"] = a => b => c => d => e => (d[0] == "bAtom") ? e
  : (d[0] == "bArr") ? (a[0] == "_⊃_") ? (b[0] == "impP") ? (
    f => g => h => exports["reflect"](a[2])(b[2])(null)(d[6])(
    exports["_⊢_"]["mp"](b[1])(null)(
      exports["weaken"](null)(null)(exports["_⇒_"](b[1])(b[2]))(g)(e)
    )(
      exports["readback"](a[1])(b[1])(f)(d[5])(h)
  ) )
  )
  : undefined
  : undefined
  : (d[0] == "bFinite") ? (a[0] == "finite") ? (
    f => g => h => exports["reflect"](a[3](exports["index"](null)(a[2])(h)))(d[2](exports["index"](null)(a[2])(h)))(null)(d[5](exports["index"](null)(a[2])(h)))(
    exports["project"](null)(a[1])(a[2])(d[2])(h)(
      exports["weaken"](null)(null)(
        z_jAgda_PW["Prop"]["allP"](z_jAgda_PW["build"](a[1])(a[2])(d[2]))
      )(g)(e)
  ) )
  )
  : undefined
  : (d[0] == "bEquiv") ? exports["reflect"](a)(d[2])(null)(d[4])(
    exports["_⊢_"]["mp"](b)(null)(exports["_⊢_"]["ax"](null)(d[6]))(e)
  )
  : undefined;
exports["embed"] = a => b => (a[0] == "top") ? exports["F"]["ground"](z_jAgda_PW["Prop"]["yesP"])
  : (a[0] == "bot") ? exports["F"]["ground"](z_jAgda_PW["Prop"]["noP"])
  : (a[0] == "eq") ? exports["F"]["ground"](z_jAgda_PW["translate"](a)(b))
  : (a[0] == "lt") ? exports["F"]["ground"](z_jAgda_PW["translate"](a)(b))
  : (a[0] == "rel") ? exports["F"]["ground"](z_jAgda_PW["translate"](a)(b))
  : (a[0] == "neg") ? exports["neg"](exports["embed"](a[1])(b))
  : (a[0] == "conj") ? exports["neg"](
    exports["F"]["_⊃_"](exports["embed"](a[1])(b))(
      exports["neg"](exports["embed"](a[2])(b))
  ) )
  : (a[0] == "disj") ? exports["F"]["_⊃_"](
    exports["neg"](exports["embed"](a[1])(b))
  )(exports["embed"](a[2])(b))
  : (a[0] == "imp") ? exports["F"]["_⊃_"](exports["embed"](a[1])(b))(exports["embed"](a[2])(b))
  : (a[0] == "allB") ? exports["F"]["finite"](z_jAgda_PW["evalT"](a[1])(b))(0n)(
      c => exports["embed"](a[2])(z_jAgda_PW["extend"](c)(b))
  )
  : (a[0] == "exB") ? exports["neg"](
    exports["F"]["finite"](z_jAgda_PW["evalT"](a[1])(b))(0n)(
        c => exports["neg"](
        exports["embed"](a[2])(z_jAgda_PW["extend"](c)(b))
  ) ) )
  : undefined;
exports["bounded"] = a => b => (a[0] == "top") ? exports["Bounded"]["bAtom"](null)
  : (a[0] == "bot") ? exports["Bounded"]["bAtom"](null)
  : (a[0] == "eq") ? exports["Bounded"]["bAtom"](null)
  : (a[0] == "lt") ? exports["Bounded"]["bAtom"](null)
  : (a[0] == "rel") ? exports["Bounded"]["bAtom"](null)
  : (a[0] == "neg") ? exports["Bounded"]["bEquiv"](null)(
    exports["_⇒_"](z_jAgda_PW["translate"](a[1])(b))(z_jAgda_PW["Prop"]["noP"])
  )(null)(
    exports["Bounded"]["bArr"](null)(null)(null)(null)(exports["bounded"](a[1])(b))(exports["Bounded"]["bAtom"](null))
  )(exports["Ax"]["ni"](null))(exports["Ax"]["ne"](null))
  : (a[0] == "conj") ? exports["Bounded"]["bEquiv"](null)(
    exports["_⇒_"](
      exports["_⇒_"](z_jAgda_PW["translate"](a[1])(b))(
        exports["_⇒_"](z_jAgda_PW["translate"](a[2])(b))(z_jAgda_PW["Prop"]["noP"])
    ) )(z_jAgda_PW["Prop"]["noP"])
  )(null)(
    exports["Bounded"]["bArr"](null)(null)(null)(null)(
      exports["Bounded"]["bArr"](null)(null)(null)(null)(exports["bounded"](a[1])(b))(
        exports["Bounded"]["bArr"](null)(null)(null)(null)(exports["bounded"](a[2])(b))(exports["Bounded"]["bAtom"](null))
    ) )(exports["Bounded"]["bAtom"](null))
  )(exports["Ax"]["ci"](null)(null))(exports["Ax"]["ce"](null)(null))
  : (a[0] == "disj") ? exports["Bounded"]["bEquiv"](null)(
    exports["_⇒_"](
      exports["_⇒_"](z_jAgda_PW["translate"](a[1])(b))(z_jAgda_PW["Prop"]["noP"])
    )(z_jAgda_PW["translate"](a[2])(b))
  )(null)(
    exports["Bounded"]["bArr"](null)(null)(null)(null)(
      exports["Bounded"]["bArr"](null)(null)(null)(null)(exports["bounded"](a[1])(b))(exports["Bounded"]["bAtom"](null))
    )(exports["bounded"](a[2])(b))
  )(exports["Ax"]["oi"](null)(null))(exports["Ax"]["oe"](null)(null))
  : (a[0] == "imp") ? exports["Bounded"]["bArr"](null)(null)(null)(null)(exports["bounded"](a[1])(b))(exports["bounded"](a[2])(b))
  : (a[0] == "allB") ? exports["Bounded"]["bFinite"](null)(
      c => z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](c)(b))
  )(null)(null)(
      c => exports["bounded"](a[2])(z_jAgda_PW["extend"](c)(b))
  )
  : (a[0] == "exB") ? exports["Bounded"]["bEquiv"](null)(
    exports["_⇒_"](
      z_jAgda_PW["Prop"]["allP"](
        z_jAgda_PW["build"](z_jAgda_PW["evalT"](a[1])(b))(0n)(
            c => exports["_⇒_"](
            z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](c)(b))
          )(z_jAgda_PW["Prop"]["noP"])
    ) ) )(z_jAgda_PW["Prop"]["noP"])
  )(null)(
    exports["Bounded"]["bArr"](null)(null)(null)(null)(
      exports["Bounded"]["bFinite"](null)(
          c => exports["_⇒_"](
          z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](c)(b))
        )(z_jAgda_PW["Prop"]["noP"])
      )(null)(null)(
          c => exports["Bounded"]["bArr"](null)(null)(null)(null)(
          exports["bounded"](a[2])(z_jAgda_PW["extend"](c)(b))
        )(exports["Bounded"]["bAtom"](null))
    ) )(exports["Bounded"]["bAtom"](null))
  )(
    exports["Ax"]["ei"](z_jAgda_PW["evalT"](a[1])(b))(0n)(
        c => z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](c)(b))
  ) )(
    exports["Ax"]["ee"](z_jAgda_PW["evalT"](a[1])(b))(0n)(
        c => z_jAgda_PW["translate"](a[2])(z_jAgda_PW["extend"](c)(b))
  ) )
  : undefined;
exports["chain"] = a => b => c => d => e => (e == 0n) ? c
  : (
    f => exports["_⊢_"]["mp"](b(f))(null)(d(f))(exports["chain"](null)(b)(c)(d)(f))
  )( (
      f => g => agdaRTS.uprimIntegerMinus(f,g)
    )(e)(1n)
  );
exports["induct"] = a => b => c => d => e => f => g => h => i => exports["reflect"](b(i))(c(i))(null)(d(i))(
    exports["chain"](null)(c)(
      exports["weaken"](null)(null)(c(0n))(h)(
        exports["readback"](b(0n))(c(0n))(a)(d(0n))(e)
    ) )(
        j => exports["deduct"](null)(c(j))(
        c( (
            k => l => agdaRTS.uprimIntegerPlus(k,l)
          )(1n)(j)
      ) )(
        exports["readback"](
          b( (
              k => l => agdaRTS.uprimIntegerPlus(k,l)
            )(1n)(j)
        ) )(
          c( (
              k => l => agdaRTS.uprimIntegerPlus(k,l)
            )(1n)(j)
        ) )(
          z_jAgda_Agda_Builtin_List["List"]["_∷_"](c(j))(g)
        )(
          d( (
              k => l => agdaRTS.uprimIntegerPlus(k,l)
            )(1n)(j)
        ) )(
          f(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](c(j))(g)
          )(
            exports["_then_"](null)(null)(null)(null)(h)(
                k => exports["_∈_"]["there"](null)(null)
          ) )(j)(
            z_jAgda_Agda_Builtin_List["List"]["_∷_"](c(j))(g)
          )(k => l => l)(
            exports["reflect"](b(j))(c(j))(null)(d(j))(
              exports["_⊢_"]["hyp"](null)(exports["_∈_"]["here"](null))
    ) ) ) ) )(i)
  );
exports["_⇒_"] = z_jAgda_PW["Prop"]["impP"];
exports["Ax"]["truth"] = ["truth"];
exports["Ax"]["nil-and"] = ["nil-and"];

;export default exports;

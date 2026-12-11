import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Hilbert  from "./jAgda.Hilbert.mjs";
import z_jAgda_HilbertSource  from "./jAgda.HilbertSource.mjs";
import z_jAgda_PW  from "./jAgda.PW.mjs";

const exports = {};

exports["First"] = {};
exports["Match"] = {};
exports["Spelling"] = {};
exports["Derivation"] = {};
exports["renameT"] = a => b => (b[0] == "lit") ? b
  : (b[0] == "var") ? z_jAgda_PW["Term"]["var"](a(b[1]))
  : (b[0] == "add") ? z_jAgda_PW["Term"]["add"](exports["renameT"](a)(b[1]))(exports["renameT"](a)(b[2]))
  : (b[0] == "mul") ? z_jAgda_PW["Term"]["mul"](exports["renameT"](a)(b[1]))(exports["renameT"](a)(b[2]))
  : undefined;
exports["subT"] = a => b => (b[0] == "lit") ? b
  : (b[0] == "var") ? a(b[1])
  : (b[0] == "add") ? z_jAgda_PW["Term"]["add"](exports["subT"](a)(b[1]))(exports["subT"](a)(b[2]))
  : (b[0] == "mul") ? z_jAgda_PW["Term"]["mul"](exports["subT"](a)(b[1]))(exports["subT"](a)(b[2]))
  : undefined;
exports["lift"] = a => b => (b == 0n) ? z_jAgda_PW["Term"]["var"](0n)
  : (
    c => exports["renameT"](
      d => (
      e => f => agdaRTS.uprimIntegerPlus(e,f)
    )(1n)(d)
  )(a(c))
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(b)(1n)
  );
exports["plug"] = a => b => (b == 0n) ? a
  : (c => z_jAgda_PW["Term"]["var"](c))( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(b)(1n)
  );
exports["subB"] = a => b => (b[0] == "top") ? b
  : (b[0] == "bot") ? b
  : (b[0] == "eq") ? z_jAgda_PW["Formula"]["eq"](exports["subT"](a)(b[1]))(exports["subT"](a)(b[2]))
  : (b[0] == "lt") ? z_jAgda_PW["Formula"]["lt"](exports["subT"](a)(b[1]))(exports["subT"](a)(b[2]))
  : (b[0] == "rel") ? z_jAgda_PW["Formula"]["rel"](exports["subT"](a)(b[1]))
  : (b[0] == "neg") ? z_jAgda_PW["Formula"]["neg"](exports["subB"](a)(b[1]))
  : (b[0] == "conj") ? z_jAgda_PW["Formula"]["conj"](exports["subB"](a)(b[1]))(exports["subB"](a)(b[2]))
  : (b[0] == "disj") ? z_jAgda_PW["Formula"]["disj"](exports["subB"](a)(b[1]))(exports["subB"](a)(b[2]))
  : (b[0] == "imp") ? z_jAgda_PW["Formula"]["imp"](exports["subB"](a)(b[1]))(exports["subB"](a)(b[2]))
  : (b[0] == "allB") ? z_jAgda_PW["Formula"]["allB"](exports["subT"](a)(b[1]))(
    exports["subB"](exports["lift"](a))(b[2])
  )
  : (b[0] == "exB") ? z_jAgda_PW["Formula"]["exB"](exports["subT"](a)(b[1]))(
    exports["subB"](exports["lift"](a))(b[2])
  )
  : undefined;
exports["First"]["bounded"] = a => ["bounded",a];
exports["First"]["arr"] = a => b => ["arr",a,b];
exports["First"]["all"] = a => ["all",a];
exports["meaning"] = a => (a[0] == "bounded") ? z_jAgda_Hilbert["embed"](a[1])
  : (a[0] == "arr") ? z_jAgda_HilbertSource["_implies_"](exports["meaning"](a[1]))(exports["meaning"](a[2]))
  : (a[0] == "all") ? z_jAgda_HilbertSource["forallJ"](exports["meaning"](a[1]))
  : undefined;
exports["sub"] = a => b => (b[0] == "bounded") ? exports["First"]["bounded"](exports["subB"](a)(b[1]))
  : (b[0] == "arr") ? exports["First"]["arr"](exports["sub"](a)(b[1]))(exports["sub"](a)(b[2]))
  : (b[0] == "all") ? exports["First"]["all"](
    exports["sub"](exports["lift"](a))(b[1])
  )
  : undefined;
exports["Both"] = {};
exports["Both"]["forward"] = a => (a[0] == "both") ? a[1]
  : undefined;
exports["Both"]["backward"] = a => (a[0] == "both") ? a[2]
  : undefined;
exports["both"] = a => b => ["both",a,b];
exports["transport"] = a => b => c => d => e => e;
exports["substitution"] = a => b => c => d => e => f => (a[0] == "bounded") ? exports["both"](
      g => z_jAgda_Hilbert["reflect"](z_jAgda_Hilbert["embed"](a[1])(d))(z_jAgda_PW["translate"](a[1])(d))(null)(z_jAgda_Hilbert["bounded"](a[1])(d))(
      z_jAgda_Hilbert["readback"](
        z_jAgda_Hilbert["embed"](exports["subB"](b)(a[1]))(c)
      )(
        z_jAgda_PW["translate"](exports["subB"](b)(a[1]))(c)
      )(f)(
        z_jAgda_Hilbert["bounded"](exports["subB"](b)(a[1]))(c)
      )(g)
  ) )(
      g => z_jAgda_Hilbert["reflect"](
      z_jAgda_Hilbert["embed"](exports["subB"](b)(a[1]))(c)
    )(
      z_jAgda_PW["translate"](exports["subB"](b)(a[1]))(c)
    )(null)(
      z_jAgda_Hilbert["bounded"](exports["subB"](b)(a[1]))(c)
    )(
      z_jAgda_Hilbert["readback"](z_jAgda_Hilbert["embed"](a[1])(d))(z_jAgda_PW["translate"](a[1])(d))(f)(z_jAgda_Hilbert["bounded"](a[1])(d))(g)
  ) )
  : (a[0] == "arr") ? exports["both"](
      g => h => i => j => exports["Both"]["forward"](
      exports["substitution"](a[2])(b)(c)(d)(null)(h)
    )(
      g(h)(i)(
        exports["Both"]["backward"](
          exports["substitution"](a[1])(b)(c)(d)(null)(h)
        )(j)
  ) ) )(
      g => h => i => j => exports["Both"]["backward"](
      exports["substitution"](a[2])(b)(c)(d)(null)(h)
    )(
      g(h)(i)(
        exports["Both"]["forward"](
          exports["substitution"](a[1])(b)(c)(d)(null)(h)
        )(j)
  ) ) )
  : (a[0] == "all") ? exports["both"](
      g => h => i => j => exports["Both"]["forward"](
      exports["substitution"](a[1])(exports["lift"](b))(z_jAgda_PW["extend"](j)(c))(z_jAgda_PW["extend"](j)(d))(null)(h)
    )(g(h)(i)(j))
  )(
      g => h => i => j => exports["Both"]["backward"](
      exports["substitution"](a[1])(exports["lift"](b))(z_jAgda_PW["extend"](j)(c))(z_jAgda_PW["extend"](j)(d))(null)(h)
    )(g(h)(i)(j))
  )
  : undefined;
exports["explode"] = a => b => c => z_jAgda_Hilbert["stable"](a)(b)(
      d => e => f => z_jAgda_Hilbert["weaken"](null)(null)(z_jAgda_PW["Prop"]["noP"])(e)(c)
  );
exports["Match"]["equal"] = a => ["equal",a];
exports["Match"]["unequal"] = a => ["unequal",a];
exports["compare"] = a => b => (a == 0n) ? (b == 0n) ? exports["Match"]["equal"](null)
  : exports["Match"]["unequal"](null)
  : (
    c => (b == 0n) ? exports["Match"]["unequal"](null)
  : (d => exports["compare"](c)(d))( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["equals"] = a => b => z_jAgda_Hilbert["embed"](z_jAgda_PW["Formula"]["eq"](a)(b));
exports["inst"] = a => b => exports["sub"](exports["plug"](b))(a);
exports["substitutive"] = a => b => c => d => e => f => g => h => i => j => k => (
    l => (l[0] == "equal") ? exports["Both"]["backward"](
    exports["substitution"](a)(exports["plug"](c))(d)(
      z_jAgda_PW["extend"](z_jAgda_PW["evalT"](c)(d))(d)
    )(null)(i)
  )(
    exports["Both"]["forward"](
      exports["substitution"](a)(exports["plug"](b))(d)(
        z_jAgda_PW["extend"](z_jAgda_PW["evalT"](b)(d))(d)
      )(null)(i)
    )(k)
  )
  : (l[0] == "unequal") ? exports["explode"](
    exports["meaning"](exports["inst"](a)(c))(d)
  )(i)(
    z_jAgda_Hilbert["weaken"](null)(null)(z_jAgda_PW["Prop"]["noP"])(j)(h)
  )
  : undefined
  )(
    exports["compare"](z_jAgda_PW["evalT"](b)(d))(z_jAgda_PW["evalT"](c)(d))
  );
exports[
"_NameId 836 (ModuleNameHash 2101509548577083922)"
] = {};
exports[
"_NameId 836 (ModuleNameHash 2101509548577083922)"
]["coerce"] = a => b => c => d => e => f => g => h => i => j => k => l => m => n => o => p => q => r => s => s;
exports["asFin"] = a => b => c => (b == 0n) ? z_jAgda_Hilbert["Fin"]["fz"](null)
  : (
    d => z_jAgda_Hilbert["Fin"]["fs"](null)(exports["asFin"](null)(d)(null))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["At"] = a => b => z_jAgda_Hilbert["F"]["every"](
      c => z_jAgda_Hilbert["F"]["_⊃_"](
      z_jAgda_Hilbert["F"]["ground"](
        z_jAgda_PW["constant"]( (
            d => e => agdaRTS.uprimIntegerLessThan(d,e)
          )(c)(a)
    ) ) )(b(c))
  );
exports["boolCase"] = a => b => c => d => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => d(null),
      "true": () => c(null)
  } );
exports["castAt"] = a => b => c => d => e => f => f;
exports["guard-to-finite"] = a => b => c => d => e => f => g => d(e)(f)(z_jAgda_Hilbert["index"](null)(0n)(g))(e)(h => i => i)(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  );
exports["finite-to-guard"] = a => b => c => d => e => f => g => h => i => j => exports["boolCase"]( (
      k => l => agdaRTS.uprimIntegerLessThan(k,l)
    )(g)(a)
  )(null)(
      k => d(h)(
      z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(f)(i)
    )(exports["asFin"](null)(g)(null))
  )(k => exports["explode"](b(g))(h)(j));
exports["asGuard"] = a => b => exports["First"]["all"](
    exports["First"]["arr"](
      exports["First"]["bounded"](
        z_jAgda_PW["Formula"]["lt"](z_jAgda_PW["Term"]["var"](0n))(
          exports["renameT"](
              c => (
              d => e => agdaRTS.uprimIntegerPlus(d,e)
            )(1n)(c)
          )(a)
    ) ) )(exports["First"]["bounded"](b))
  );
exports["guard-meaning"] = a => b => c => d => exports["both"](
      e => f => g => h => i => j => k => e(f)(g)(h)(i)(j)(k)
  )(
      e => f => g => h => i => j => k => e(f)(g)(h)(i)(j)(k)
  );
exports["guarded-binder"] = a => b => c => d => exports["both"](
      e => exports["guard-to-finite"](null)(null)(null)(
      exports["Both"]["forward"](
        exports["guard-meaning"](null)(null)(null)(null)
      )(e)
  ) )(
      e => exports["Both"]["backward"](
      exports["guard-meaning"](null)(null)(null)(null)
    )(
      exports["finite-to-guard"](z_jAgda_PW["evalT"](a)(c))(
          f => z_jAgda_Hilbert["embed"](b)(z_jAgda_PW["extend"](f)(c))
      )(null)(e)
  ) );
exports["successor"] = a => z_jAgda_PW["Term"]["add"](z_jAgda_PW["Term"]["lit"](1n))(a);
exports["advanceSub"] = a => (a == 0n) ? exports["successor"](z_jAgda_PW["Term"]["var"](0n))
  : z_jAgda_PW["Term"]["var"](a);
exports["inductionFormula"] = a => exports["First"]["arr"](
    exports["inst"](exports["First"]["bounded"](a))(z_jAgda_PW["Term"]["lit"](0n))
  )(
    exports["First"]["arr"](
      exports["First"]["all"](
        exports["First"]["arr"](exports["First"]["bounded"](a))(
          exports["First"]["bounded"](
            exports["subB"](exports["advanceSub"])(a)
    ) ) ) )(
      exports["First"]["all"](exports["First"]["bounded"](a))
  ) );
exports["induct-concrete"] = a => b => c => d => e => f => g => h => i => j => z_jAgda_Hilbert["induct"](g)(
    exports[
    "_NameId 1126 (ModuleNameHash 2101509548577083922)"
    ]["A"](a)(b)(null)(null)(null)(null)(null)(null)(null)(null)
  )(
    exports[
    "_NameId 1126 (ModuleNameHash 2101509548577083922)"
    ]["p"](a)(b)(null)(null)(null)(null)(null)(null)(null)(null)
  )(
    exports[
    "_NameId 1126 (ModuleNameHash 2101509548577083922)"
    ]["c"](a)(b)(null)(null)(null)(null)(null)(null)(null)(null)
  )(
    z_jAgda_Hilbert["future"](
      exports[
      "_NameId 1126 (ModuleNameHash 2101509548577083922)"
      ]["A"](a)(b)(null)(null)(null)(null)(null)(null)(null)(null)(0n)
    )(null)(null)(h)(
      exports["Both"]["forward"](
        exports["substitution"](exports["First"]["bounded"](a))(
          exports["plug"](z_jAgda_PW["Term"]["lit"](0n))
        )(b)(
          z_jAgda_PW["extend"](
            z_jAgda_PW["evalT"](z_jAgda_PW["Term"]["lit"](0n))(b)
          )(b)
        )(null)(d)
      )(f)
  ) )(
      k => l => m => n => o => p => exports["Both"]["forward"](
      exports["substitution"](exports["First"]["bounded"](a))(exports["advanceSub"])(z_jAgda_PW["extend"](m)(b))(
        z_jAgda_PW["extend"]( (
            q => r => agdaRTS.uprimIntegerPlus(q,r)
          )(1n)(m)
        )(b)
      )(null)(n)
    )(i(k)(l)(m)(n)(o)(p))
  )(j);
exports[
"_NameId 1126 (ModuleNameHash 2101509548577083922)"
] = {};
exports[
"_NameId 1126 (ModuleNameHash 2101509548577083922)"
]["A"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_Hilbert["embed"](a)(z_jAgda_PW["extend"](k)(b));
exports[
"_NameId 1126 (ModuleNameHash 2101509548577083922)"
]["p"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_PW["translate"](a)(z_jAgda_PW["extend"](k)(b));
exports[
"_NameId 1126 (ModuleNameHash 2101509548577083922)"
]["c"] = a => b => c => d => e => f => g => h => i => j => k => z_jAgda_Hilbert["bounded"](a)(z_jAgda_PW["extend"](k)(b));
exports["notF"] = a => exports["First"]["arr"](a)(
    exports["First"]["bounded"](z_jAgda_PW["Formula"]["bot"])
  );
exports["shiftSub"] = a => z_jAgda_PW["Term"]["var"]( (
      b => c => agdaRTS.uprimIntegerPlus(b,c)
    )(1n)(a)
  );
exports["Spelling"]["implies-form"] = a => b => ["implies-form",a,b];
exports["Spelling"]["not-form"] = a => ["not-form",a];
exports["Spelling"]["and-form"] = a => b => ["and-form",a,b];
exports["Spelling"]["or-form"] = a => b => ["or-form",a,b];
exports["Spelling"]["all-form"] = a => b => ["all-form",a,b];
exports["Spelling"]["ex-form"] = a => b => ["ex-form",a,b];
exports["spelling"] = a => b => c => d => e => (c[0] == "implies-form") ? (a[0] == "bounded") ? (f => g => agdaRTS.primSeq(f,g))(a[1])(
    (b[0] == "arr") ? (f => g => agdaRTS.primSeq(f,g))(b[1])(
      (f => g => agdaRTS.primSeq(f,g))(b[2])(exports["both"](f => f)(f => f))
    )
    : undefined
  )
  : undefined
  : (c[0] == "not-form") ? (a[0] == "bounded") ? (f => g => agdaRTS.primSeq(f,g))(a[1])(
    (b[0] == "arr") ? (f => g => agdaRTS.primSeq(f,g))(b[1])(exports["both"](f => f)(f => f))
    : undefined
  )
  : undefined
  : (c[0] == "and-form") ? (a[0] == "bounded") ? (f => g => agdaRTS.primSeq(f,g))(a[1])(
    (b[0] == "arr") ? (b[1][0] == "arr") ? (f => g => agdaRTS.primSeq(f,g))(b[1][1])(
      (b[1][2][0] == "arr") ? (f => g => agdaRTS.primSeq(f,g))(b[1][2][1])(exports["both"](f => f)(f => f))
      : undefined
    )
    : undefined
    : undefined
  )
  : undefined
  : (c[0] == "or-form") ? (a[0] == "bounded") ? (f => g => agdaRTS.primSeq(f,g))(a[1])(
    (b[0] == "arr") ? (b[1][0] == "arr") ? (f => g => agdaRTS.primSeq(f,g))(b[1][1])(
      (f => g => agdaRTS.primSeq(f,g))(b[2])(exports["both"](f => f)(f => f))
    )
    : undefined
    : undefined
  )
  : undefined
  : (c[0] == "all-form") ? (a[0] == "bounded") ? (a[1][0] == "allB") ? (b[0] == "all") ? (b[1][0] == "arr") ? (f => g => agdaRTS.primSeq(f,g))(b[1][2])(
    exports["both"](
      exports["Both"]["backward"](
        exports["guarded-binder"](a[1][1])(a[1][2])(d)(null)
    ) )(
      exports["Both"]["forward"](
        exports["guarded-binder"](a[1][1])(a[1][2])(d)(null)
  ) ) )
  : undefined
  : undefined
  : undefined
  : undefined
  : (c[0] == "ex-form") ? (a[0] == "bounded") ? (a[1][0] == "exB") ? (b[0] == "arr") ? (b[1][0] == "all") ? (b[1][1][0] == "arr") ? (b[1][1][2][0] == "bounded") ? (f => g => agdaRTS.primSeq(f,g))(b[1][1][2][1])(
    exports["both"](
        f => g => h => i => f(g)(h)(
        exports["Both"]["forward"](
          exports["guarded-binder"](a[1][1])(z_jAgda_PW["Formula"]["neg"](a[1][2]))(d)(null)
        )(i)
    ) )(
        f => g => h => i => f(g)(h)(
        exports["Both"]["backward"](
          exports["guarded-binder"](a[1][1])(z_jAgda_PW["Formula"]["neg"](a[1][2]))(d)(null)
        )(i)
  ) ) )
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined;
exports["Derivation"]["kS"] = a => b => ["kS",a,b];
exports["Derivation"]["sS"] = a => b => c => ["sS",a,b,c];
exports["Derivation"]["dneS"] = a => ["dneS",a];
exports["Derivation"]["instS"] = a => b => ["instS",a,b];
exports["Derivation"]["distS"] = a => b => ["distS",a,b];
exports["Derivation"]["mpS"] = a => b => c => d => ["mpS",a,b,c,d];
exports["Derivation"]["genS"] = a => b => ["genS",a,b];
exports["Derivation"]["indS"] = a => ["indS",a];
exports["Derivation"]["reflS"] = a => ["reflS",a];
exports["Derivation"]["numeralS"] = a => ["numeralS",a];
exports["Derivation"]["equalityS"] = a => b => c => ["equalityS",a,b,c];
exports["Derivation"]["numericalS"] = a => b => ["numericalS",a,b];
exports["Derivation"]["unfoldS"] = a => b => c => d => ["unfoldS",a,b,c,d];
exports["Derivation"]["foldS"] = a => b => c => d => ["foldS",a,b,c,d];
exports["interpret"] = a => b => c => d => e => f => (d[0] == "kS") ? (b[0] == "arr") ? (g => h => agdaRTS.primSeq(g,h))(b[2])(
      g => h => i => j => k => l => z_jAgda_Hilbert["future"](exports["meaning"](b[1])(e))(null)(null)(k)(i)
  )
  : undefined
  : (d[0] == "sS") ? (b[0] == "arr") ? (b[1][0] == "arr") ? (g => h => agdaRTS.primSeq(g,h))(b[1][2])(
      g => h => i => j => k => l => m => n => o => i(m)(
      z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(k)(n)
    )(o)(m)(p => q => q)(l(m)(n)(o))
  )
  : undefined
  : undefined
  : (d[0] == "dneS") ? (b[0] == "arr") ? (b[1][0] == "arr") ? (b[1][1][0] == "arr") ? (
    g => h => i => z_jAgda_Hilbert["stable"](exports["meaning"](b[1][1][1])(e))(g)(i)
  )
  : undefined
  : undefined
  : undefined
  : (d[0] == "instS") ? (b[0] == "arr") ? (b[1][0] == "all") ? (
    g => h => i => exports["Both"]["backward"](
    exports["substitution"](b[1][1])(exports["plug"](d[2]))(e)(
      z_jAgda_PW["extend"](z_jAgda_PW["evalT"](d[2])(e))(e)
    )(null)(g)
  )(
    i(g)(j => k => k)(z_jAgda_PW["evalT"](d[2])(e))
  )
  )
  : undefined
  : undefined
  : (d[0] == "distS") ? (b[0] == "arr") ? (b[1][0] == "all") ? (g => h => agdaRTS.primSeq(g,h))(b[1][1])(
    (b[2][0] == "arr") ? (
      g => h => i => j => k => l => m => n => o => i(m)(
      z_jAgda_Hilbert["_then_"](null)(null)(null)(null)(k)(n)
    )(o)(m)(p => q => q)(
      exports["Both"]["backward"](
        exports["substitution"](b[2][1])(exports["shiftSub"])(z_jAgda_PW["extend"](o)(e))(e)(null)(m)
      )(
        z_jAgda_Hilbert["future"](exports["meaning"](b[2][1])(e))(null)(null)(n)(l)
    ) )
    )
    : undefined
  )
  : undefined
  : undefined
  : (d[0] == "mpS") ? exports["interpret"](null)(exports["First"]["arr"](d[1])(b))(c)(d[3])(e)(f)(f)(g => h => h)(
    exports["interpret"](null)(d[1])(c)(d[4])(e)(f)
  )
  : (d[0] == "genS") ? (b[0] == "all") ? (
    g => h => i => exports["interpret"](null)(b[1])(c)(d[2])(z_jAgda_PW["extend"](i)(e))(g)
  )
  : undefined
  : (d[0] == "indS") ? (b[0] == "arr") ? (b[2][0] == "arr") ? (b[2][1][0] == "all") ? (b[2][1][1][0] == "arr") ? (b[2][1][1][1][0] == "bounded") ? (
    g => exports["induct-concrete"](b[2][1][1][1][1])(e)(null)(g)
  )
  : undefined
  : undefined
  : undefined
  : undefined
  : undefined
  : (d[0] == "reflS") ? (b[0] == "bounded") ? (g => h => agdaRTS.primSeq(g,h))(b[1])(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  )
  : undefined
  : (d[0] == "numeralS") ? (b[0] == "bounded") ? (b[1][0] == "eq") ? (g => h => agdaRTS.primSeq(g,h))(b[1][1])(
    z_jAgda_Hilbert["_⊢_"]["ax"](null)(z_jAgda_Hilbert["Ax"]["truth"])
  )
  : undefined
  : undefined
  : (d[0] == "equalityS") ? (b[0] == "arr") ? (b[1][0] == "bounded") ? (b[1][1][0] == "eq") ? (
    g => exports["substitutive"](d[1])(b[1][1][1])(b[1][1][2])(e)(null)(null)
  )
  : undefined
  : undefined
  : undefined
  : (d[0] == "numericalS") ? c(b)(d[2])(e)(f)
  : (d[0] == "unfoldS") ? exports["Both"]["forward"](
    exports["spelling"](d[1])(b)(d[3])(e)(null)
  )(
    exports["interpret"](null)(d[1])(c)(d[4])(e)(f)
  )
  : (d[0] == "foldS") ? exports["Both"]["backward"](
    exports["spelling"](b)(d[2])(d[3])(e)(null)
  )(
    exports["interpret"](null)(d[2])(c)(d[4])(e)(f)
  )
  : undefined;
exports["translate-derivation"] = a => b => c => d => e => z_jAgda_Hilbert["readback"](
    z_jAgda_Hilbert["embed"](c)(z_jAgda_PW["input"](e))
  )(z_jAgda_PW["run"](c)(e))(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(
    z_jAgda_Hilbert["bounded"](c)(z_jAgda_PW["input"](e))
  )(
    exports["interpret"](null)(
      exports["First"]["all"](exports["First"]["bounded"](c))
    )(b)(d)(f => 0n)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
    )(f => g => g)(e)
  );
exports["identity"] = a => b => exports["Derivation"]["mpS"](
    exports["First"]["arr"](b)(exports["First"]["arr"](b)(b))
  )(null)(
    exports["Derivation"]["mpS"](
      exports["First"]["arr"](b)(
        exports["First"]["arr"](exports["First"]["arr"](b)(b))(b)
    ) )(null)(
      exports["Derivation"]["sS"](null)(null)(null)
    )(
      exports["Derivation"]["kS"](null)(null)
  ) )(
    exports["Derivation"]["kS"](null)(null)
  );
exports["reflexive"] = a => z_jAgda_PW["Formula"]["imp"](z_jAgda_PW["Formula"]["rel"](a))(z_jAgda_PW["Formula"]["rel"](a));
exports["reflexivity"] = a => b => exports["Derivation"]["foldS"](null)(
    exports["First"]["arr"](
      exports["First"]["bounded"](z_jAgda_PW["Formula"]["rel"](b))
    )(
      exports["First"]["bounded"](z_jAgda_PW["Formula"]["rel"](b))
  ) )(
    exports["Spelling"]["implies-form"](null)(null)
  )(
    exports["identity"](null)(
      exports["First"]["bounded"](z_jAgda_PW["Formula"]["rel"](b))
  ) );
exports["induction-example"] = a => exports["Derivation"]["mpS"](
    exports["First"]["all"](
      exports["First"]["arr"](
        exports["First"]["bounded"](
          exports["reflexive"](z_jAgda_PW["Term"]["var"](0n))
      ) )(
        exports["First"]["bounded"](
          exports["subB"](exports["advanceSub"])(
            exports["reflexive"](z_jAgda_PW["Term"]["var"](0n))
  ) ) ) ) )(null)(
    exports["Derivation"]["mpS"](
      exports["inst"](
        exports["First"]["bounded"](
          exports["reflexive"](z_jAgda_PW["Term"]["var"](0n))
      ) )(z_jAgda_PW["Term"]["lit"](0n))
    )(null)(exports["Derivation"]["indS"](null))(
      exports["reflexivity"](null)(z_jAgda_PW["Term"]["lit"](0n))
  ) )(
    exports["Derivation"]["genS"](null)(
      exports["Derivation"]["mpS"](
        exports["First"]["bounded"](
          exports["reflexive"](
            exports["successor"](z_jAgda_PW["Term"]["var"](0n))
      ) ) )(null)(
        exports["Derivation"]["kS"](null)(null)
      )(
        exports["reflexivity"](null)(
          exports["successor"](z_jAgda_PW["Term"]["var"](0n))
) ) ) );
;export default exports;

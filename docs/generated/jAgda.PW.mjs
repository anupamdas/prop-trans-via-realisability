import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Term"] = {};
exports["Formula"] = {};
exports["Prop"] = {};
exports["Props"] = {};
exports["_≤_"] = {};
exports["Term"]["lit"] = a => ["lit",a];
exports["Term"]["var"] = a => ["var",a];
exports["Term"]["add"] = a => b => ["add",a,b];
exports["Term"]["mul"] = a => b => ["mul",a,b];
exports["Formula"]["eq"] = a => b => ["eq",a,b];
exports["Formula"]["lt"] = a => b => ["lt",a,b];
exports["Formula"]["rel"] = a => ["rel",a];
exports["Formula"]["neg"] = a => ["neg",a];
exports["Formula"]["conj"] = a => b => ["conj",a,b];
exports["Formula"]["disj"] = a => b => ["disj",a,b];
exports["Formula"]["imp"] = a => b => ["imp",a,b];
exports["Formula"]["allB"] = a => b => ["allB",a,b];
exports["Formula"]["exB"] = a => b => ["exB",a,b];
exports["extend"] = a => b => c => (c == 0n) ? a
  : (d => b(d))( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(c)(1n)
  );
exports["input"] = a => exports["extend"](a)(b => 0n);
exports["evalT"] = a => b => (a[0] == "lit") ? a[1]
  : (a[0] == "var") ? b(a[1])
  : (a[0] == "add") ? (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  : (a[0] == "mul") ? (
    c => d => agdaRTS.uprimIntegerMultiply(c,d)
  )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  : undefined;
exports["Prop"]["atomP"] = a => ["atomP",a];
exports["Prop"]["negP"] = a => ["negP",a];
exports["Prop"]["andP"] = a => b => ["andP",a,b];
exports["Prop"]["orP"] = a => b => ["orP",a,b];
exports["Prop"]["impP"] = a => b => ["impP",a,b];
exports["Prop"]["allP"] = a => ["allP",a];
exports["Prop"]["anyP"] = a => ["anyP",a];
exports["Props"]["consP"] = a => b => ["consP",a,b];
exports["build"] = a => b => c => (a == 0n) ? exports["Props"]["nilP"]
  : (
    d => exports["Props"]["consP"](c(b))(
    exports["build"](d)( (
        e => f => agdaRTS.uprimIntegerPlus(e,f)
      )(1n)(b)
    )(c)
  )
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(a)(1n)
  );
exports["constant"] = a => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => exports["Prop"]["noP"],
      "true": () => exports["Prop"]["yesP"]
  } );
exports["translate"] = a => b => (a[0] == "top") ? exports["Prop"]["yesP"]
  : (a[0] == "bot") ? exports["Prop"]["noP"]
  : (a[0] == "eq") ? exports["constant"]( (
      c => d => agdaRTS.uprimIntegerEqual(c,d)
    )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  )
  : (a[0] == "lt") ? exports["constant"]( (
      c => d => agdaRTS.uprimIntegerLessThan(c,d)
    )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  )
  : (a[0] == "rel") ? exports["Prop"]["atomP"](exports["evalT"](a[1])(b))
  : (a[0] == "neg") ? exports["Prop"]["negP"](exports["translate"](a[1])(b))
  : (a[0] == "conj") ? exports["Prop"]["andP"](exports["translate"](a[1])(b))(exports["translate"](a[2])(b))
  : (a[0] == "disj") ? exports["Prop"]["orP"](exports["translate"](a[1])(b))(exports["translate"](a[2])(b))
  : (a[0] == "imp") ? exports["Prop"]["impP"](exports["translate"](a[1])(b))(exports["translate"](a[2])(b))
  : (a[0] == "allB") ? exports["Prop"]["allP"](
    exports["build"](exports["evalT"](a[1])(b))(0n)(
        c => exports["translate"](a[2])(exports["extend"](c)(b))
  ) )
  : (a[0] == "exB") ? exports["Prop"]["anyP"](
    exports["build"](exports["evalT"](a[1])(b))(0n)(
        c => exports["translate"](a[2])(exports["extend"](c)(b))
  ) )
  : undefined;
exports["run"] = a => b => exports["translate"](a)(exports["input"](b));
exports["notᵇ"] = a => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => z_jAgda_Agda_Builtin_Bool["Bool"]["true"],
      "true": () => z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  } );
exports["andᵇ"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(a,{"false": () => a,"true": () => b});
exports["orᵇ"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(a,{"false": () => b,"true": () => a});
exports["impliesᵇ"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => z_jAgda_Agda_Builtin_Bool["Bool"]["true"],
      "true": () => b
  } );
exports["evalP"] = a => b => (a[0] == "yesP") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (a[0] == "noP") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (a[0] == "atomP") ? b(a[1])
  : (a[0] == "negP") ? exports["notᵇ"](exports["evalP"](a[1])(b))
  : (a[0] == "andP") ? exports["andᵇ"](exports["evalP"](a[1])(b))(exports["evalP"](a[2])(b))
  : (a[0] == "orP") ? exports["orᵇ"](exports["evalP"](a[1])(b))(exports["evalP"](a[2])(b))
  : (a[0] == "impP") ? exports["impliesᵇ"](exports["evalP"](a[1])(b))(exports["evalP"](a[2])(b))
  : (a[0] == "allP") ? exports["foldP"](exports["andᵇ"])(
    z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  )(a[1])(b)
  : (a[0] == "anyP") ? exports["foldP"](exports["orᵇ"])(
    z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  )(a[1])(b)
  : undefined;
exports["foldP"] = a => b => c => d => (c[0] == "nilP") ? b
  : (c[0] == "consP") ? a(exports["evalP"](c[1])(d))(exports["foldP"](a)(b)(c[2])(d))
  : undefined;
exports["range"] = a => b => c => d => e => (c == 0n) ? b
  : (
    f => a(e(d))(
    exports["range"](a)(b)(f)( (
        g => h => agdaRTS.uprimIntegerPlus(g,h)
      )(1n)(d)
    )(e)
  )
  )( (
      f => g => agdaRTS.uprimIntegerMinus(f,g)
    )(c)(1n)
  );
exports["satisfies"] = a => b => c => (a[0] == "top") ? z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  : (a[0] == "bot") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (a[0] == "eq") ? (
    d => e => agdaRTS.uprimIntegerEqual(d,e)
  )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  : (a[0] == "lt") ? (
    d => e => agdaRTS.uprimIntegerLessThan(d,e)
  )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  : (a[0] == "rel") ? c(exports["evalT"](a[1])(b))
  : (a[0] == "neg") ? exports["notᵇ"](exports["satisfies"](a[1])(b)(c))
  : (a[0] == "conj") ? exports["andᵇ"](exports["satisfies"](a[1])(b)(c))(exports["satisfies"](a[2])(b)(c))
  : (a[0] == "disj") ? exports["orᵇ"](exports["satisfies"](a[1])(b)(c))(exports["satisfies"](a[2])(b)(c))
  : (a[0] == "imp") ? exports["impliesᵇ"](exports["satisfies"](a[1])(b)(c))(exports["satisfies"](a[2])(b)(c))
  : (a[0] == "allB") ? exports["range"](exports["andᵇ"])(
    z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  )(exports["evalT"](a[1])(b))(0n)(
      d => exports["satisfies"](a[2])(exports["extend"](d)(b))(c)
  )
  : (a[0] == "exB") ? exports["range"](exports["orᵇ"])(
    z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  )(exports["evalT"](a[1])(b))(0n)(
      d => exports["satisfies"](a[2])(exports["extend"](d)(b))(c)
  )
  : undefined;
exports["max"] = a => b => (a == 0n) ? b
  : (
    c => (b == 0n) ? a
  : (
    d => (
    e => f => agdaRTS.uprimIntegerPlus(e,f)
  )(1n)(exports["max"](c)(d))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["rank"] = a => (a[0] == "top") ? 0n
  : (a[0] == "bot") ? 0n
  : (a[0] == "eq") ? 0n
  : (a[0] == "lt") ? 0n
  : (a[0] == "rel") ? 0n
  : (a[0] == "neg") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["rank"](a[1]))
  : (a[0] == "conj") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(
    exports["max"](exports["rank"](a[1]))(exports["rank"](a[2]))
  )
  : (a[0] == "disj") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(
    exports["max"](exports["rank"](a[1]))(exports["rank"](a[2]))
  )
  : (a[0] == "imp") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(
    exports["max"](exports["rank"](a[1]))(exports["rank"](a[2]))
  )
  : (a[0] == "allB") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["rank"](a[2]))
  : (a[0] == "exB") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["rank"](a[2]))
  : undefined;
exports["depth"] = a => (a[0] == "yesP") ? 0n
  : (a[0] == "noP") ? 0n
  : (a[0] == "atomP") ? 0n
  : (a[0] == "negP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["depth"](a[1]))
  : (a[0] == "andP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(
    exports["max"](exports["depth"](a[1]))(exports["depth"](a[2]))
  )
  : (a[0] == "orP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(
    exports["max"](exports["depth"](a[1]))(exports["depth"](a[2]))
  )
  : (a[0] == "impP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(
    exports["max"](exports["depth"](a[1]))(exports["depth"](a[2]))
  )
  : (a[0] == "allP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["depths"](a[1]))
  : (a[0] == "anyP") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(1n)(exports["depths"](a[1]))
  : undefined;
exports["depths"] = a => (a[0] == "nilP") ? 0n
  : (a[0] == "consP") ? exports["max"](exports["depth"](a[1]))(exports["depths"](a[2]))
  : undefined;
exports["_≤_"]["z≤"] = a => ["z≤",a];
exports["_≤_"]["s≤"] = a => b => c => ["s≤",a,b,c];
exports["≤refl"] = a => (a == 0n) ? exports["_≤_"]["z≤"](null)
  : (
    b => exports["_≤_"]["s≤"](null)(null)(exports["≤refl"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["≤step"] = a => b => c => c;
exports["≤trans"] = a => b => c => d => e => (d[0] == "z≤") ? exports["_≤_"]["z≤"](null)
  : (d[0] == "s≤") ? (e[0] == "s≤") ? exports["_≤_"]["s≤"](null)(null)(
    exports["≤trans"](null)(null)(null)(d[3])(e[3])
  )
  : undefined
  : undefined;
exports["max-left"] = a => b => (a == 0n) ? exports["_≤_"]["z≤"](null)
  : (
    c => (b == 0n) ? exports["≤refl"](a)
  : (
    d => exports["_≤_"]["s≤"](null)(null)(exports["max-left"](c)(d))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["max-right"] = a => b => (a == 0n) ? exports["≤refl"](b)
  : (
    c => (b == 0n) ? exports["_≤_"]["z≤"](null)
  : (
    d => exports["_≤_"]["s≤"](null)(null)(exports["max-right"](c)(d))
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["max-bound"] = a => b => c => d => e => (d[0] == "z≤") ? e
  : (d[0] == "s≤") ? (e[0] == "z≤") ? exports["_≤_"]["s≤"](null)(null)(d[3])
  : (e[0] == "s≤") ? exports["_≤_"]["s≤"](null)(null)(
    exports["max-bound"](null)(null)(null)(d[3])(e[3])
  )
  : undefined
  : undefined;
exports["max-mono"] = a => b => c => d => e => f => exports["max-bound"](null)(null)(null)(
    exports["≤trans"](null)(null)(null)(e)(exports["max-left"](c)(d))
  )(
    exports["≤trans"](null)(null)(null)(f)(exports["max-right"](c)(d))
  );
exports["constant-depth"] = a => (b => c => agdaRTS.primSeq(b,c))(a)(exports["_≤_"]["z≤"](null));
exports["depth-range"] = a => b => c => d => e => (a == 0n) ? exports["_≤_"]["z≤"](null)
  : (
    f => exports["max-bound"](null)(null)(null)(e(b))(
    exports["depth-range"](f)( (
        g => h => agdaRTS.uprimIntegerPlus(g,h)
      )(1n)(b)
    )(null)(null)(e)
  )
  )( (
      f => g => agdaRTS.uprimIntegerMinus(f,g)
    )(a)(1n)
  );
exports["depth-bound"] = a => b => (a[0] == "top") ? exports["_≤_"]["z≤"](null)
  : (a[0] == "bot") ? exports["_≤_"]["z≤"](null)
  : (a[0] == "eq") ? exports["constant-depth"]( (
      c => d => agdaRTS.uprimIntegerEqual(c,d)
    )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  )
  : (a[0] == "lt") ? exports["constant-depth"]( (
      c => d => agdaRTS.uprimIntegerLessThan(c,d)
    )(exports["evalT"](a[1])(b))(exports["evalT"](a[2])(b))
  )
  : (a[0] == "rel") ? exports["_≤_"]["z≤"](null)
  : (a[0] == "neg") ? exports["_≤_"]["s≤"](null)(null)(exports["depth-bound"](a[1])(b))
  : (a[0] == "conj") ? exports["_≤_"]["s≤"](null)(null)(
    exports["max-mono"](null)(null)(exports["rank"](a[1]))(exports["rank"](a[2]))(exports["depth-bound"](a[1])(b))(exports["depth-bound"](a[2])(b))
  )
  : (a[0] == "disj") ? exports["_≤_"]["s≤"](null)(null)(
    exports["max-mono"](null)(null)(exports["rank"](a[1]))(exports["rank"](a[2]))(exports["depth-bound"](a[1])(b))(exports["depth-bound"](a[2])(b))
  )
  : (a[0] == "imp") ? exports["_≤_"]["s≤"](null)(null)(
    exports["max-mono"](null)(null)(exports["rank"](a[1]))(exports["rank"](a[2]))(exports["depth-bound"](a[1])(b))(exports["depth-bound"](a[2])(b))
  )
  : (a[0] == "allB") ? exports["_≤_"]["s≤"](null)(null)(
    exports["depth-range"](exports["evalT"](a[1])(b))(0n)(null)(null)(
        c => exports["depth-bound"](a[2])(exports["extend"](c)(b))
  ) )
  : (a[0] == "exB") ? exports["_≤_"]["s≤"](null)(null)(
    exports["depth-range"](exports["evalT"](a[1])(b))(0n)(null)(null)(
        c => exports["depth-bound"](a[2])(exports["extend"](c)(b))
  ) )
  : undefined;
exports["render"] = a => (a[0] == "yesP") ? "⊤"
  : (a[0] == "noP") ? "⊥"
  : (a[0] == "atomP") ? exports["_++_"]("p_")(
    z_jAgda_Agda_Builtin_String["primShowNat"](a[1])
  )
  : (a[0] == "negP") ? exports["_++_"]("¬")(exports["render"](a[1]))
  : (a[0] == "andP") ? exports["_++_"]("(")(
    exports["_++_"](exports["render"](a[1]))(
      exports["_++_"](" ∧ ")(
        exports["_++_"](exports["render"](a[2]))(")")
  ) ) )
  : (a[0] == "orP") ? exports["_++_"]("(")(
    exports["_++_"](exports["render"](a[1]))(
      exports["_++_"](" ∨ ")(
        exports["_++_"](exports["render"](a[2]))(")")
  ) ) )
  : (a[0] == "impP") ? exports["_++_"]("(")(
    exports["_++_"](exports["render"](a[1]))(
      exports["_++_"](" → ")(
        exports["_++_"](exports["render"](a[2]))(")")
  ) ) )
  : (a[0] == "allP") ? exports["renderFlat"]("⊤")(" ∧ ")(a[1])
  : (a[0] == "anyP") ? exports["renderFlat"]("⊥")(" ∨ ")(a[1])
  : undefined;
exports["renderFlat"] = a => b => c => (c[0] == "nilP") ? a
  : (c[0] == "consP") ? exports["_++_"]("(")(
    exports["_++_"](exports["render"](c[1]))(
      exports["_++_"](exports["tail"](b)(c[2]))(")")
  ) )
  : undefined;
exports["tail"] = a => b => (b[0] == "nilP") ? ""
  : (b[0] == "consP") ? exports["_++_"](a)(
    exports["_++_"](exports["render"](b[1]))(exports["tail"](a)(b[2]))
  )
  : undefined;
exports["Formula"]["top"] = ["top"];
exports["Formula"]["bot"] = ["bot"];
exports["Prop"]["yesP"] = ["yesP"];
exports["Prop"]["noP"] = ["noP"];
exports["Props"]["nilP"] = ["nilP"];
exports["_++_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];

;export default exports;

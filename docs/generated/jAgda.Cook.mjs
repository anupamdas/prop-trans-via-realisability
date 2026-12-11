import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Builtin_String  from "./jAgda.Agda.Builtin.String.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["Term"] = {};
exports["Formula"] = {};
exports["Mode"] = {};
exports["Expr"] = {};
exports["View"] = {};
exports["Gate"] = {};
exports["Hit"] = {};
exports["map"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    d,
    {
      "[]": () => d,
      "_∷_": (e,f) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](c(e))(exports["map"](null)(null)(c)(f))
  } );
exports["revOn"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => c,
      "_∷_": (d,e) => exports["revOn"](null)(e)(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](d)(c)
  ) } );
exports["len"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => 0n,
      "_∷_": (c,d) => (
        e => f => agdaRTS.uprimIntegerPlus(e,f)
      )(1n)(exports["len"](null)(d))
  } );
exports["get"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => b,
      "_∷_": (e,f) => (d == 0n) ? e
      : (g => exports["get"](null)(b)(f)(g))( (
          g => h => agdaRTS.uprimIntegerMinus(g,h)
        )(d)(1n)
  ) } );
exports["notB"] = a => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => z_jAgda_Agda_Builtin_Bool["Bool"]["true"],
      "true": () => z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  } );
exports["andB"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(a,{"false": () => a,"true": () => b});
exports["orB"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(a,{"false": () => b,"true": () => a});
exports["xorB"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => b,
      "true": () => exports["notB"](b)
  } );
exports["BitOps"] = {};
exports["BitOps"]["z"] = a => (a[0] == "kit") ? a[1]
  : undefined;
exports["BitOps"]["o"] = a => (a[0] == "kit") ? a[2]
  : undefined;
exports["BitOps"]["invB"] = a => (a[0] == "kit") ? a[3]
  : undefined;
exports["BitOps"]["both"] = a => (a[0] == "kit") ? a[4]
  : undefined;
exports["BitOps"]["either"] = a => (a[0] == "kit") ? a[5]
  : undefined;
exports["BitOps"]["parity"] = a => (a[0] == "kit") ? a[6]
  : undefined;
exports["kit"] = a => b => c => d => e => f => ["kit",a,b,c,d,e,f];
exports["drop"] = a => b => c => (b == 0n) ? c
  : (
    d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => c,
      "_∷_": (e,f) => exports["drop"](null)(d)(f)
  } )
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  );
exports["Word"] = {};
exports["Word"]["addCarry"] = a => b => c => d => e => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    d,
    {
      "[]": () => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        e,
        {
          "[]": () => z_jAgda_Agda_Builtin_List["List"]["_∷_"](c)(e),
          "_∷_": (f,g) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](exports["BitOps"]["parity"](b)(c)(f))(
            exports["Word"]["addCarry"](null)(b)(exports["BitOps"]["both"](b)(c)(f))(d)(g)
      ) } ),
      "_∷_": (f,g) => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        e,
        {
          "[]": () => z_jAgda_Agda_Builtin_List["List"]["_∷_"](exports["BitOps"]["parity"](b)(f)(c))(
            exports["Word"]["addCarry"](null)(b)(exports["BitOps"]["both"](b)(f)(c))(g)(e)
          ),
          "_∷_": (h,i) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            exports["BitOps"]["parity"](b)(exports["BitOps"]["parity"](b)(f)(h))(c)
          )(
            exports["Word"]["addCarry"](null)(b)(
              exports["BitOps"]["either"](b)(exports["BitOps"]["both"](b)(f)(h))(
                exports["BitOps"]["both"](b)(exports["BitOps"]["parity"](b)(f)(h))(c)
            ) )(g)(i)
  ) } ) } );
exports["Word"]["plusW"] = a => b => exports["Word"]["addCarry"](null)(b)(exports["BitOps"]["z"](b));
exports["Word"]["mulW"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => c,
      "_∷_": (e,f) => exports["Word"]["plusW"](null)(b)(
        exports["map"](null)(null)(exports["BitOps"]["both"](b)(e))(d)
      )(
        z_jAgda_Agda_Builtin_List["List"]["_∷_"](exports["BitOps"]["z"](b))(
          exports["Word"]["mulW"](null)(b)(f)(d)
  ) ) } );
exports["Word"]["any"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => exports["BitOps"]["z"](b),
      "_∷_": (d,e) => exports["BitOps"]["either"](b)(d)(exports["Word"]["any"](null)(b)(e))
  } );
exports["Word"]["eqW"] = a => b => c => d => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => exports["BitOps"]["invB"](b)(exports["Word"]["any"](null)(b)(d)),
      "_∷_": (e,f) => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        d,
        {
          "[]": () => exports["BitOps"]["invB"](b)(exports["Word"]["any"](null)(b)(c)),
          "_∷_": (g,h) => exports["BitOps"]["both"](b)(
            exports["BitOps"]["invB"](b)(exports["BitOps"]["parity"](b)(e)(g))
          )(exports["Word"]["eqW"](null)(b)(f)(h))
  } ) } );
exports["Word"]["borrow"] = a => b => c => d => e => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    d,
    {
      "[]": () => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        e,
        {
          "[]": () => c,
          "_∷_": (f,g) => exports["Word"]["borrow"](null)(b)(exports["BitOps"]["either"](b)(f)(c))(d)(g)
      } ),
      "_∷_": (f,g) => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
        e,
        {
          "[]": () => exports["Word"]["borrow"](null)(b)(
            exports["BitOps"]["both"](b)(exports["BitOps"]["invB"](b)(f))(c)
          )(g)(e),
          "_∷_": (h,i) => exports["Word"]["borrow"](null)(b)(
            exports["BitOps"]["either"](b)(
              exports["BitOps"]["both"](b)(exports["BitOps"]["invB"](b)(f))(h)
            )(
              exports["BitOps"]["both"](b)(
                exports["BitOps"]["invB"](b)(exports["BitOps"]["parity"](b)(f)(h))
              )(c)
          ) )(g)(i)
  } ) } );
exports["Word"]["guard"] = a => b => c => d => (c == 0n) ? exports["BitOps"]["o"](b)
  : (
    e => exports["Word"]["any"](null)(b)(exports["drop"](null)(e)(d))
  )( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(c)(1n)
  );
exports["bump"] = a => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    a,
    {
      "[]": () => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
      )(a),
      "_∷_": (b,c) => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        b,
        {
          "false": () => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
          )(c),
          "true": () => z_jAgda_Agda_Builtin_List["List"]["_∷_"](
            z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
          )(exports["bump"](c))
  } ) } );
exports["bits"] = a => (a == 0n) ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (
    b => exports["bump"](exports["bits"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["tail"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(b,{"[]": () => b,"_∷_": (c,d) => d});
exports["Term"]["var"] = a => ["var",a];
exports["Term"]["lit"] = a => ["lit",a];
exports["Term"]["succ"] = a => ["succ",a];
exports["Term"]["half"] = a => ["half",a];
exports["Term"]["dbl"] = a => ["dbl",a];
exports["Term"]["plus"] = a => b => ["plus",a,b];
exports["Term"]["times"] = a => b => ["times",a,b];
exports["Formula"]["eq"] = a => b => ["eq",a,b];
exports["Formula"]["lt"] = a => b => ["lt",a,b];
exports["Formula"]["neg"] = a => ["neg",a];
exports["Formula"]["conj"] = a => b => ["conj",a,b];
exports["Formula"]["disj"] = a => b => ["disj",a,b];
exports["Formula"]["imp"] = a => b => ["imp",a,b];
exports["Formula"]["allLen"] = a => b => ["allLen",a,b];
exports["Formula"]["exLen"] = a => b => ["exLen",a,b];
exports["Interpret"] = {};
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
] = {};
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["addCarry"] = a => b => exports["Word"]["addCarry"](null)(b);
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["any"] = a => b => exports["Word"]["any"](null)(b);
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["borrow"] = a => b => exports["Word"]["borrow"](null)(b);
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["eqW"] = a => b => exports["Word"]["eqW"](null)(b);
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["guard"] = a => b => exports["Word"]["guard"](null)(b);
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["mulW"] = a => b => exports["Word"]["mulW"](null)(b);
exports["Interpret"][
"_NameId 326 (ModuleNameHash 17240514420240073165)"
]["plusW"] = a => b => exports["Word"]["plusW"](null)(b);
exports["Interpret"]["fromBit"] = a => b => c => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    c,
    {
      "false": () => exports["BitOps"]["z"](b),
      "true": () => exports["BitOps"]["o"](b)
  } );
exports["Interpret"]["number"] = a => b => c => exports["map"](null)(null)(
    exports["Interpret"]["fromBit"](null)(b)
  )(exports["bits"](c));
exports["Interpret"]["term"] = a => b => c => d => (c[0] == "var") ? exports["get"](null)(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )(d)(c[1])
  : (c[0] == "lit") ? exports["Interpret"]["number"](null)(b)(c[1])
  : (c[0] == "succ") ? exports["Word"]["plusW"](null)(b)(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](exports["BitOps"]["o"](b))(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )
  : (c[0] == "half") ? exports["tail"](null)(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )
  : (c[0] == "dbl") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](exports["BitOps"]["z"](b))(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )
  : (c[0] == "plus") ? exports["Word"]["plusW"](null)(b)(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
    exports["Interpret"]["term"](null)(b)(c[2])(d)
  )
  : (c[0] == "times") ? exports["Word"]["mulW"](null)(b)(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
    exports["Interpret"]["term"](null)(b)(c[2])(d)
  )
  : undefined;
exports["Interpret"]["join"] = a => b => c => (c[0] == "universal") ? exports["BitOps"]["both"](b)
  : (c[0] == "existential") ? exports["BitOps"]["either"](b)
  : undefined;
exports["Interpret"]["neutral"] = a => b => c => (c[0] == "universal") ? exports["BitOps"]["o"](b)
  : (c[0] == "existential") ? exports["BitOps"]["z"](b)
  : undefined;
exports["Interpret"]["guarded"] = a => b => c => d => e => (c[0] == "universal") ? exports["BitOps"]["either"](b)(exports["BitOps"]["invB"](b)(d))(e)
  : (c[0] == "existential") ? exports["BitOps"]["both"](b)(d)(e)
  : undefined;
exports["Interpret"]["fold"] = a => b => c => d => e => f => (d == 0n) ? exports["Interpret"]["guarded"](null)(b)(c)(
    exports["Word"]["guard"](null)(b)(0n)(e)
  )(f(0n))
  : (
    g => exports["Interpret"]["join"](null)(b)(c)(
    exports["Interpret"]["guarded"](null)(b)(c)(
      exports["Word"]["guard"](null)(b)(d)(e)
    )(f(d))
  )(
    exports["Interpret"]["fold"](null)(b)(c)(g)(e)(f)
  )
  )( (
      g => h => agdaRTS.uprimIntegerMinus(g,h)
    )(d)(1n)
  );
exports["Interpret"]["form"] = a => b => c => d => (c[0] == "bot") ? exports["BitOps"]["z"](b)
  : (c[0] == "top") ? exports["BitOps"]["o"](b)
  : (c[0] == "eq") ? exports["Word"]["eqW"](null)(b)(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
    exports["Interpret"]["term"](null)(b)(c[2])(d)
  )
  : (c[0] == "lt") ? exports["Word"]["borrow"](null)(b)(exports["BitOps"]["z"](b))(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
    exports["Interpret"]["term"](null)(b)(c[2])(d)
  )
  : (c[0] == "neg") ? exports["BitOps"]["invB"](b)(
    exports["Interpret"]["form"](null)(b)(c[1])(d)
  )
  : (c[0] == "conj") ? exports["BitOps"]["both"](b)(
    exports["Interpret"]["form"](null)(b)(c[1])(d)
  )(
    exports["Interpret"]["form"](null)(b)(c[2])(d)
  )
  : (c[0] == "disj") ? exports["BitOps"]["either"](b)(
    exports["Interpret"]["form"](null)(b)(c[1])(d)
  )(
    exports["Interpret"]["form"](null)(b)(c[2])(d)
  )
  : (c[0] == "imp") ? exports["BitOps"]["either"](b)(
    exports["BitOps"]["invB"](b)(
      exports["Interpret"]["form"](null)(b)(c[1])(d)
  ) )(
    exports["Interpret"]["form"](null)(b)(c[2])(d)
  )
  : (c[0] == "allLen") ? exports["Interpret"]["fold"](null)(b)(exports["Mode"]["universal"])(
    exports["len"](null)(
      exports["Interpret"]["term"](null)(b)(c[1])(d)
  ) )(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
      e => exports["Interpret"]["form"](null)(b)(c[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        exports["Interpret"]["number"](null)(b)(e)
      )(d)
  ) )
  : (c[0] == "exLen") ? exports["Interpret"]["fold"](null)(b)(exports["Mode"]["existential"])(
    exports["len"](null)(
      exports["Interpret"]["term"](null)(b)(c[1])(d)
  ) )(
    exports["Interpret"]["term"](null)(b)(c[1])(d)
  )(
      e => exports["Interpret"]["form"](null)(b)(c[2])(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](
        exports["Interpret"]["number"](null)(b)(e)
      )(d)
  ) )
  : undefined;
exports["Expr"]["bit"] = a => ["bit",a];
exports["Expr"]["inp"] = a => ["inp",a];
exports["Expr"]["nt"] = a => ["nt",a];
exports["Expr"]["an"] = a => b => ["an",a,b];
exports["Expr"]["orr"] = a => b => ["orr",a,b];
exports["Expr"]["xx"] = a => b => ["xx",a,b];
exports["View"]["fixed"] = a => ["fixed",a];
exports["View"]["other"] = a => ["other",a];
exports["view"] = a => (
    b => (a[0] == "bit") ? exports["View"]["fixed"](null)
  : b()
  )(() => exports["View"]["other"](null));
exports["eNot"] = a => (
    b => (b[0] == "fixed") ? (a[0] == "bit") ? exports["Expr"]["bit"](exports["notB"](a[1]))
  : undefined
  : (b[0] == "other") ? exports["Expr"]["nt"](a)
  : undefined
  )(exports["view"](a));
exports["eAnd"] = a => b => (
    c => (
    d => (c[0] == "fixed") ? (a[0] == "bit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {"false": () => a,"true": () => b}
  )
  : undefined
  : (c[0] == "other") ? (d[0] == "fixed") ? (b[0] == "bit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    b[1],
    {"false": () => b,"true": () => a}
  )
  : undefined
  : (d[0] == "other") ? exports["Expr"]["an"](a)(b)
  : undefined
  : undefined
  )(exports["view"](b))
  )(exports["view"](a));
exports["eOr"] = a => b => (
    c => (
    d => (c[0] == "fixed") ? (a[0] == "bit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {"false": () => b,"true": () => a}
  )
  : undefined
  : (c[0] == "other") ? (d[0] == "fixed") ? (b[0] == "bit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    b[1],
    {"false": () => a,"true": () => b}
  )
  : undefined
  : (d[0] == "other") ? exports["Expr"]["orr"](a)(b)
  : undefined
  : undefined
  )(exports["view"](b))
  )(exports["view"](a));
exports["eXor"] = a => b => (
    c => (
    d => (c[0] == "fixed") ? (a[0] == "bit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {
      "false": () => b,
      "true": () => exports["eNot"](b)
  } )
  : undefined
  : (c[0] == "other") ? (d[0] == "fixed") ? (b[0] == "bit") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    b[1],
    {
      "false": () => a,
      "true": () => exports["eNot"](a)
  } )
  : undefined
  : (d[0] == "other") ? exports["Expr"]["xx"](a)(b)
  : undefined
  : undefined
  )(exports["view"](b))
  )(exports["view"](a));
exports["indices"] = a => b => (b == 0n) ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (
    c => z_jAgda_Agda_Builtin_List["List"]["_∷_"](a)(
    exports["indices"]( (
        d => e => agdaRTS.uprimIntegerPlus(d,e)
      )(1n)(a)
    )(c)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(b)(1n)
  );
exports["expression"] = a => b => exports["Interpret"]["form"](null)(exports["symbolic"])(b)(
    z_jAgda_Agda_Builtin_List["List"]["_∷_"](
      exports["map"](null)(null)(exports["Expr"]["inp"])(exports["indices"](0n)(a))
    )(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) );
exports["truth"] = a => b => (b[0] == "bit") ? b[1]
  : (b[0] == "inp") ? a(b[1])
  : (b[0] == "nt") ? exports["notB"](exports["truth"](a)(b[1]))
  : (b[0] == "an") ? exports["andB"](exports["truth"](a)(b[1]))(exports["truth"](a)(b[2]))
  : (b[0] == "orr") ? exports["orB"](exports["truth"](a)(b[1]))(exports["truth"](a)(b[2]))
  : (b[0] == "xx") ? exports["xorB"](exports["truth"](a)(b[1]))(exports["truth"](a)(b[2]))
  : undefined;
exports["Gate"]["constant"] = a => ["constant",a];
exports["Gate"]["input"] = a => ["input",a];
exports["Gate"]["inv"] = a => ["inv",a];
exports["Gate"]["andG"] = a => b => ["andG",a,b];
exports["Gate"]["orG"] = a => b => ["orG",a,b];
exports["Gate"]["xorG"] = a => b => ["xorG",a,b];
exports["samePair"] = a => b => c => d => exports["andB"]( (
      e => f => agdaRTS.uprimIntegerEqual(e,f)
    )(a)(c)
  )( (
      e => f => agdaRTS.uprimIntegerEqual(e,f)
    )(b)(d)
  );
exports["same"] = a => b => (
    c => (a[0] == "constant") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {
      "false": () => (b[0] == "constant") ? (
        d => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        b[1],
        {
          "false": () => z_jAgda_Agda_Builtin_Bool["Bool"]["true"],
          "true": () => d()
      } )
      )(() => c())
      : c(),
      "true": () => (b[0] == "constant") ? (
        d => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        b[1],
        {"false": () => d(),"true": () => b[1]}
      )
      )(() => c())
      : c()
  } )
  : (a[0] == "input") ? (b[0] == "input") ? (
    d => e => agdaRTS.uprimIntegerEqual(d,e)
  )(a[1])(b[1])
  : c()
  : (a[0] == "inv") ? (b[0] == "inv") ? (
    d => e => agdaRTS.uprimIntegerEqual(d,e)
  )(a[1])(b[1])
  : c()
  : (a[0] == "andG") ? (b[0] == "andG") ? exports["samePair"](a[1])(a[2])(b[1])(b[2])
  : c()
  : (a[0] == "orG") ? (b[0] == "orG") ? exports["samePair"](a[1])(a[2])(b[1])(b[2])
  : c()
  : (a[0] == "xorG") ? (b[0] == "xorG") ? exports["samePair"](a[1])(a[2])(b[1])(b[2])
  : c()
  : undefined
  )(
    () => z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  );
exports["Store"] = {};
exports["Store"]["count"] = a => (a[0] == "store") ? a[1]
  : undefined;
exports["Store"]["newest"] = a => (a[0] == "store") ? a[2]
  : undefined;
exports["store"] = a => b => ["store",a,b];
exports["Result"] = {};
exports["Result"]["heap"] = a => (a[0] == "result") ? a[1]
  : undefined;
exports["Result"]["wire"] = a => (a[0] == "result") ? a[2]
  : undefined;
exports["result"] = a => b => ["result",a,b];
exports["Circuit"] = {};
exports["Circuit"]["gates"] = a => (a[0] == "circuit") ? a[1]
  : undefined;
exports["Circuit"]["output"] = a => (a[0] == "circuit") ? a[2]
  : undefined;
exports["circuit"] = a => b => ["circuit",a,b];
exports["Hit"]["found"] = a => ["found",a];
exports["search"] = a => b => c => (
    d => (
    e => f => agdaRTS.uprimIntegerGreaterOrEqualThan(e,f)
  )(b)(1n) ? (
    e => (
    f => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => f(),
      "_∷_": (g,h) => (
        i => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
        i,
        {
          "false": () => exports["search"](a)(e)(h),
          "true": () => exports["Hit"]["found"](e)
      } )
      )(exports["same"](a)(g))
  } )
  )(() => d())
  )( (
      e => f => agdaRTS.uprimIntegerMinus(e,f)
    )(b)(1n)
  )
  : d()
  )(() => exports["Hit"]["miss"]);
exports["intern"] = a => b => (
    c => (c[0] == "miss") ? exports["result"](
    exports["store"]( (
        d => e => agdaRTS.uprimIntegerPlus(d,e)
      )(1n)(exports["Store"]["count"](a))
    )(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](b)(exports["Store"]["newest"](a))
  ) )(exports["Store"]["count"](a))
  : (c[0] == "found") ? exports["result"](a)(c[1])
  : undefined
  )(
    exports["search"](b)(exports["Store"]["count"](a))(exports["Store"]["newest"](a))
  );
exports["build"] = a => b => (a[0] == "bit") ? exports["intern"](b)(exports["Gate"]["constant"](a[1]))
  : (a[0] == "inp") ? exports["intern"](b)(exports["Gate"]["input"](a[1]))
  : (a[0] == "nt") ? (
    c => (c[0] == "result") ? exports["intern"](c[1])(exports["Gate"]["inv"](c[2]))
  : undefined
  )(exports["build"](a[1])(b))
  : (a[0] == "an") ? (
    c => (c[0] == "result") ? (
    d => (d[0] == "result") ? exports["intern"](d[1])(exports["Gate"]["andG"](c[2])(d[2]))
  : undefined
  )(exports["build"](a[2])(c[1]))
  : undefined
  )(exports["build"](a[1])(b))
  : (a[0] == "orr") ? (
    c => (c[0] == "result") ? (
    d => (d[0] == "result") ? exports["intern"](d[1])(exports["Gate"]["orG"](c[2])(d[2]))
  : undefined
  )(exports["build"](a[2])(c[1]))
  : undefined
  )(exports["build"](a[1])(b))
  : (a[0] == "xx") ? (
    c => (c[0] == "result") ? (
    d => (d[0] == "result") ? exports["intern"](d[1])(exports["Gate"]["xorG"](c[2])(d[2]))
  : undefined
  )(exports["build"](a[2])(c[1]))
  : undefined
  )(exports["build"](a[1])(b))
  : undefined;
exports["freeze"] = a => (
    b => (b[0] == "result") ? exports["circuit"](
    exports["revOn"](null)(exports["Store"]["newest"](b[1]))(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(b[2])
  : undefined
  )(
    exports["build"](a)(
      exports["store"](0n)(
        z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) ) );
exports["compile"] = a => b => exports["freeze"](exports["expression"](a)(b));
exports["ref"] = a => exports["_++_"]("g")(
    z_jAgda_Agda_Builtin_String["primShowNat"](a)
  );
exports["renderGate"] = a => (a[0] == "constant") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {"false": () => "0","true": () => "1"}
  )
  : (a[0] == "input") ? exports["_++_"]("x[")(
    exports["_++_"](
      z_jAgda_Agda_Builtin_String["primShowNat"](a[1])
    )("]")
  )
  : (a[0] == "inv") ? exports["_++_"]("¬")(exports["ref"](a[1]))
  : (a[0] == "andG") ? exports["_++_"](exports["ref"](a[1]))(
    exports["_++_"](" ∧ ")(exports["ref"](a[2]))
  )
  : (a[0] == "orG") ? exports["_++_"](exports["ref"](a[1]))(
    exports["_++_"](" ∨ ")(exports["ref"](a[2]))
  )
  : (a[0] == "xorG") ? exports["_++_"](exports["ref"](a[1]))(
    exports["_++_"](" ⊕ ")(exports["ref"](a[2]))
  )
  : undefined;
exports["renderFrom"] = a => b => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => "",
      "_∷_": (c,d) => exports["_++_"](exports["ref"](a))(
        exports["_++_"](" = ")(
          exports["_++_"](exports["renderGate"](c))(
            exports["_++_"]("\n")(
              exports["renderFrom"]( (
                  e => f => agdaRTS.uprimIntegerPlus(e,f)
                )(1n)(a)
              )(d)
  ) ) ) ) } );
exports["render"] = a => exports["_++_"](
    exports["renderFrom"](0n)(exports["Circuit"]["gates"](a))
  )(
    exports["_++_"]("output = ")(
      exports["ref"](exports["Circuit"]["output"](a))
  ) );
exports["boolean"] = exports["kit"](
    z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  )(
    z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  )(exports["notB"])(exports["andB"])(exports["orB"])(exports["xorB"]);
exports["Formula"]["bot"] = ["bot"];
exports["Formula"]["top"] = ["top"];
exports["Mode"]["universal"] = ["universal"];
exports["Mode"]["existential"] = ["existential"];
exports["symbolic"] = exports["kit"](
    exports["Expr"]["bit"](
      z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  ) )(
    exports["Expr"]["bit"](
      z_jAgda_Agda_Builtin_Bool["Bool"]["true"]
  ) )(exports["eNot"])(exports["eAnd"])(exports["eOr"])(exports["eXor"]);
exports["Hit"]["miss"] = ["miss"];
exports["_++_"] = z_jAgda_Agda_Builtin_String["primStringAppend"];

;export default exports;

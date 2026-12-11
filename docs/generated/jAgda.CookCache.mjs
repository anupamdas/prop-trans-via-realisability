import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Unit  from "./jAgda.Agda.Builtin.Unit.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";
import z_jAgda_Cook  from "./jAgda.Cook.mjs";
import z_jAgda_CookDAG  from "./jAgda.CookDAG.mjs";

const exports = {};

exports["Path"] = {};
exports["Entry"] = {};
exports["Trie"] = {};
exports["Valid"] = {};
exports["Change"] = {};
exports["Table"] = {};
exports["Path"]["left"] = a => ["left",a];
exports["Path"]["right"] = a => ["right",a];
exports["path"] = a => b => (a == 0n) ? exports["Path"]["stop"]
  : (
    c => (b == 0n) ? exports["Path"]["stop"]
  : (
    d => (
    e => (e == 0n) ? exports["Path"]["left"](
    exports["path"](c)( (
        f => g => agdaRTS.uprimIntegerQuot(f,g)
      )(d)(2n)
  ) )
  : exports["Path"]["right"](
    exports["path"](c)( (
        f => g => agdaRTS.uprimIntegerQuot(f,g)
      )(d)(2n)
  ) )
  )( (
      e => f => agdaRTS.uprimIntegerRem(e,f)
    )(d)(2n)
  )
  )( (
      d => e => agdaRTS.uprimIntegerMinus(d,e)
    )(b)(1n)
  )
  )( (
      c => d => agdaRTS.uprimIntegerMinus(c,d)
    )(a)(1n)
  );
exports["pairKey"] = a => b => (
    c => d => agdaRTS.uprimIntegerPlus(c,d)
  )( (
      c => d => agdaRTS.uprimIntegerMultiply(c,d)
    )( (
        c => d => agdaRTS.uprimIntegerPlus(c,d)
      )(a)(b)
    )( (
        c => d => agdaRTS.uprimIntegerPlus(c,d)
      )(a)(b)
  ) )(a);
exports["code"] = a => (a[0] == "constant") ? function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a[1],
    {"false": () => 0n,"true": () => 1n}
  )
  : (a[0] == "input") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(2n)( (
      b => c => agdaRTS.uprimIntegerMultiply(b,c)
    )(8n)(a[1])
  )
  : (a[0] == "inv") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(3n)( (
      b => c => agdaRTS.uprimIntegerMultiply(b,c)
    )(8n)(a[1])
  )
  : (a[0] == "andG") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(4n)( (
      b => c => agdaRTS.uprimIntegerMultiply(b,c)
    )(8n)(exports["pairKey"](a[1])(a[2]))
  )
  : (a[0] == "orG") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(5n)( (
      b => c => agdaRTS.uprimIntegerMultiply(b,c)
    )(8n)(exports["pairKey"](a[1])(a[2]))
  )
  : (a[0] == "xorG") ? (
    b => c => agdaRTS.uprimIntegerPlus(b,c)
  )(6n)( (
      b => c => agdaRTS.uprimIntegerMultiply(b,c)
    )(8n)(exports["pairKey"](a[1])(a[2]))
  )
  : undefined;
exports["key"] = a => exports["path"](exports["code"](a))(exports["code"](a));
exports["Entry"]["present"] = a => b => ["present",a,b];
exports["Trie"]["branch"] = a => b => c => ["branch",a,b,c];
exports["put"] = a => b => c => (a[0] == "stop") ? (c[0] == "blank") ? exports["Trie"]["branch"](b)(c)(c)
  : (c[0] == "branch") ? exports["Trie"]["branch"](b)(c[2])(c[3])
  : undefined
  : (a[0] == "left") ? (c[0] == "blank") ? exports["Trie"]["branch"](exports["Entry"]["absent"])(exports["put"](a[1])(b)(c))(c)
  : (c[0] == "branch") ? exports["Trie"]["branch"](c[1])(exports["put"](a[1])(b)(c[2]))(c[3])
  : undefined
  : (a[0] == "right") ? (c[0] == "blank") ? exports["Trie"]["branch"](exports["Entry"]["absent"])(c)(exports["put"](a[1])(b)(c))
  : (c[0] == "branch") ? exports["Trie"]["branch"](c[1])(c[2])(exports["put"](a[1])(b)(c[3]))
  : undefined
  : undefined;
exports["look"] = a => b => (b[0] == "blank") ? exports["Entry"]["absent"]
  : (b[0] == "branch") ? (a[0] == "stop") ? b[1]
  : (a[0] == "left") ? exports["look"](a[1])(b[2])
  : (a[0] == "right") ? exports["look"](a[1])(b[3])
  : undefined
  : undefined;
exports["Valid"]["fork"] = a => b => c => d => e => f => ["fork",a,b,c,d,e,f];
exports["look-valid"] = a => b => c => d => (c[0] == "blank") ? null
  : (c[0] == "branch") ? (b[0] == "stop") ? (d[0] == "fork") ? d[4]
  : undefined
  : (b[0] == "left") ? (d[0] == "fork") ? exports["look-valid"](null)(b[1])(c[2])(d[5])
  : undefined
  : (b[0] == "right") ? (d[0] == "fork") ? exports["look-valid"](null)(b[1])(c[3])(d[6])
  : undefined
  : undefined
  : undefined;
exports["put-valid"] = a => b => c => d => e => f => (b[0] == "stop") ? (d[0] == "blank") ? exports["Valid"]["fork"](c)(d)(d)(e)(exports["Valid"]["triv"])(exports["Valid"]["triv"])
  : (d[0] == "branch") ? (f[0] == "fork") ? exports["Valid"]["fork"](c)(d[2])(d[3])(e)(f[5])(f[6])
  : undefined
  : undefined
  : (b[0] == "left") ? (d[0] == "blank") ? exports["Valid"]["fork"](exports["Entry"]["absent"])(exports["put"](b[1])(c)(d))(d)(null)(
    exports["put-valid"](null)(b[1])(c)(d)(e)(exports["Valid"]["triv"])
  )(exports["Valid"]["triv"])
  : (d[0] == "branch") ? (f[0] == "fork") ? exports["Valid"]["fork"](d[1])(exports["put"](b[1])(c)(d[2]))(d[3])(f[4])(
    exports["put-valid"](null)(b[1])(c)(d[2])(e)(f[5])
  )(f[6])
  : undefined
  : undefined
  : (b[0] == "right") ? (d[0] == "blank") ? exports["Valid"]["fork"](exports["Entry"]["absent"])(d)(exports["put"](b[1])(c)(d))(null)(exports["Valid"]["triv"])(
    exports["put-valid"](null)(b[1])(c)(d)(e)(exports["Valid"]["triv"])
  )
  : (d[0] == "branch") ? (f[0] == "fork") ? exports["Valid"]["fork"](d[1])(d[2])(exports["put"](b[1])(c)(d[3]))(f[4])(f[5])(
    exports["put-valid"](null)(b[1])(c)(d[3])(e)(f[6])
  )
  : undefined
  : undefined
  : undefined;
exports["lift-located"] = a => b => c => d => (c[0] == "absent") ? null
  : (c[0] == "present") ? z_jAgda_CookDAG["At"]["beyond"](null)(null)(null)(d)
  : undefined;
exports["lift-valid"] = a => b => c => d => (d[0] == "triv") ? d
  : (d[0] == "fork") ? exports["Valid"]["fork"](d[1])(d[2])(d[3])(
    exports["lift-located"](null)(null)(d[1])(d[4])
  )(
    exports["lift-valid"](null)(null)(null)(d[5])
  )(
    exports["lift-valid"](null)(null)(null)(d[6])
  )
  : undefined;
exports["Indexed"] = {};
exports["Indexed"]["raw"] = a => (a[0] == "indexed") ? a[1]
  : undefined;
exports["Indexed"]["tree"] = a => (a[0] == "indexed") ? a[2]
  : undefined;
exports["indexed"] = a => b => c => d => ["indexed",a,b,c,d];
exports["add"] = a => b => (a[0] == "indexed") ? (a[1][0] == "store") ? exports["indexed"](
    z_jAgda_Cook["store"]( (
        c => d => agdaRTS.uprimIntegerPlus(c,d)
      )(1n)(a[1][1])
    )(
      z_jAgda_Agda_Builtin_List["List"]["_∷_"](b)(a[1][2])
  ) )(
    exports["put"](exports["key"](b))(
      exports["Entry"]["present"](b)(a[1][1])
    )(a[2])
  )(null)(null)
  : undefined
  : undefined;
exports[
"_NameId 316 (ModuleNameHash 3313430615075220832)"
] = {};
exports[
"_NameId 316 (ModuleNameHash 3313430615075220832)"
]["at"] = a => b => c => d => e => f => g => z_jAgda_CookDAG["At"]["atHead"](null);
exports["Change"]["reused"] = a => b => ["reused",a,b];
exports["Cached"] = {};
exports["Cached"]["index"] = a => (a[0] == "cached") ? a[1]
  : undefined;
exports["Cached"]["keyId"] = a => (a[0] == "cached") ? a[2]
  : undefined;
exports["cached"] = a => b => c => ["cached",a,b,c];
exports["insert"] = a => b => (
    c => (c[0] == "absent") ? exports["cached"](exports["add"](a)(b))(
    z_jAgda_Cook["Store"]["count"](exports["Indexed"]["raw"](a))
  )(null)
  : (c[0] == "present") ? (
    d => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    d,
    {
      "false": () => exports["cached"](exports["add"](a)(b))(
        z_jAgda_Cook["Store"]["count"](exports["Indexed"]["raw"](a))
      )(null),
      "true": () => exports["cached"](a)(c[2])(null)
  } )
  )(z_jAgda_Cook["same"](b)(c[1]))
  : undefined
  )(
    exports["look"](exports["key"](b))(exports["Indexed"]["tree"](a))
  );
exports["Table"]["node"] = a => b => c => ["node",a,b,c];
exports["zeroFn"] = a => 0n;
exports["bucket"] = a => b => (b[0] == "noEntries") ? exports["zeroFn"]
  : (b[0] == "node") ? (a[0] == "stop") ? b[1]
  : (a[0] == "left") ? exports["bucket"](a[1])(b[2])
  : (a[0] == "right") ? exports["bucket"](a[1])(b[3])
  : undefined
  : undefined;
exports["writeAt"] = a => b => c => d => (
    e => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    e,
    {"false": () => a(d),"true": () => c}
  )
  )( (
      e => f => agdaRTS.uprimIntegerEqual(e,f)
    )(d)(b)
  );
exports["alter"] = a => b => c => d => (a[0] == "stop") ? (d[0] == "noEntries") ? exports["Table"]["node"](
    exports["writeAt"](exports["zeroFn"])(b)(c)
  )(d)(d)
  : (d[0] == "node") ? exports["Table"]["node"](exports["writeAt"](d[1])(b)(c))(d[2])(d[3])
  : undefined
  : (a[0] == "left") ? (d[0] == "noEntries") ? exports["Table"]["node"](exports["zeroFn"])(exports["alter"](a[1])(b)(c)(d))(d)
  : (d[0] == "node") ? exports["Table"]["node"](d[1])(exports["alter"](a[1])(b)(c)(d[2]))(d[3])
  : undefined
  : (a[0] == "right") ? (d[0] == "noEntries") ? exports["Table"]["node"](exports["zeroFn"])(d)(exports["alter"](a[1])(b)(c)(d))
  : (d[0] == "node") ? exports["Table"]["node"](d[1])(d[2])(exports["alter"](a[1])(b)(c)(d[3]))
  : undefined
  : undefined;
exports["getWire"] = a => b => exports["bucket"](exports["path"](b)(b))(a)(b);
exports["putWire"] = a => b => c => exports["alter"](exports["path"](b)(b))(b)(c)(a);
exports["Path"]["stop"] = ["stop"];
exports["Entry"]["absent"] = ["absent"];
exports["Trie"]["blank"] = ["blank"];
exports["Valid"]["triv"] = ["triv"];
exports["emptyIndex"] = exports["indexed"](
    z_jAgda_Cook["store"](0n)(
      z_jAgda_Agda_Builtin_List["List"]["[]"]
  ) )(exports["Trie"]["blank"])(null)(null);
exports["Change"]["allocated"] = ["allocated"];
exports["Table"]["noEntries"] = ["noEntries"];

;export default exports;

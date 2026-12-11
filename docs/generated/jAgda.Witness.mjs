import agdaRTS from "./agda-rts.mjs";

import z_jAgda_Agda_Builtin_Bool  from "./jAgda.Agda.Builtin.Bool.mjs";
import z_jAgda_Agda_Builtin_Equality  from "./jAgda.Agda.Builtin.Equality.mjs";
import z_jAgda_Agda_Builtin_List  from "./jAgda.Agda.Builtin.List.mjs";
import z_jAgda_Agda_Builtin_Nat  from "./jAgda.Agda.Builtin.Nat.mjs";
import z_jAgda_Agda_Builtin_Sigma  from "./jAgda.Agda.Builtin.Sigma.mjs";
import z_jAgda_Agda_Primitive  from "./jAgda.Agda.Primitive.mjs";

const exports = {};

exports["F"] = {};
exports["Fin"] = {};
exports["Word"] = {};
exports["Matrix"] = {};
exports["Axiom"] = {};
exports["Extend"] = {};
exports["Der"] = {};
exports["_∈_"] = {};
exports["Tagged"] = {};
exports["Holds"] = {};
exports["Empty"] = {};
exports["F"]["letter"] = a => ["letter",a];
exports["F"]["_⇒_"] = a => b => ["_⇒_",a,b];
exports["F"]["mux"] = a => b => c => ["mux",a,b,c];
exports["neg"] = a => exports["F"]["_⇒_"](a)(exports["F"]["bot"]);
exports["Fin"]["first"] = a => ["first",a];
exports["Fin"]["next"] = a => b => ["next",a,b];
exports["Word"]["_▸_"] = a => b => c => ["_▸_",a,b,c];
exports["bit"] = a => b => c => (b[0] == "_▸_") ? (c[0] == "first") ? b[2]
  : (c[0] == "next") ? exports["bit"](null)(b[3])(c[2])
  : undefined
  : undefined;
exports["zeros"] = a => (a == 0n) ? exports["Word"]["ε"]
  : (
    b => exports["Word"]["_▸_"](null)(exports["F"]["bot"])(exports["zeros"](b))
  )( (
      b => c => agdaRTS.uprimIntegerMinus(b,c)
    )(a)(1n)
  );
exports["choose"] = a => b => c => d => (c[0] == "ε") ? (e => f => agdaRTS.primSeq(e,f))(d)(c)
  : (c[0] == "_▸_") ? (d[0] == "_▸_") ? exports["Word"]["_▸_"](null)(exports["F"]["mux"](b)(c[2])(d[2]))(
    exports["choose"](null)(b)(c[3])(d[3])
  )
  : undefined
  : undefined;
exports["Matrix"]["fixed"] = a => ["fixed",a];
exports["Matrix"]["arg"] = a => ["arg",a];
exports["Matrix"]["_⇛_"] = a => b => ["_⇛_",a,b];
exports["at"] = a => b => c => (b[0] == "fixed") ? b[1]
  : (b[0] == "arg") ? exports["bit"](null)(c)(b[1])
  : (b[0] == "_⇛_") ? exports["F"]["_⇒_"](exports["at"](null)(b[1])(c))(exports["at"](null)(b[2])(c))
  : undefined;
exports["Axiom"]["K"] = a => b => ["K",a,b];
exports["Axiom"]["S"] = a => b => c => ["S",a,b,c];
exports["Axiom"]["DN"] = a => ["DN",a];
exports["Axiom"]["cases"] = a => b => ["cases",a,b];
exports["Axiom"]["zipImp"] = a => b => c => d => ["zipImp",a,b,c,d];
exports["Axiom"]["yes₁"] = a => b => c => ["yes₁",a,b,c];
exports["Axiom"]["yes₂"] = a => b => c => ["yes₂",a,b,c];
exports["Axiom"]["no₁"] = a => b => c => ["no₁",a,b,c];
exports["Axiom"]["no₂"] = a => b => c => ["no₂",a,b,c];
exports["Extend"]["old"] = a => b => ["old",a,b];
exports["Der"]["hyp"] = a => b => ["hyp",a,b];
exports["Der"]["ax"] = a => b => ["ax",a,b];
exports["Der"]["_·_"] = a => b => c => d => ["_·_",a,b,c,d];
exports["Der"]["name"] = a => b => c => d => ["name",a,b,c,d];
exports["lift"] = a => b => c => d => e => f => (f[0] == "here") ? f
  : (f[0] == "old") ? exports["Extend"]["old"](null)(d(e)(f[2]))
  : undefined;
exports["rename"] = a => b => c => d => e => (e[0] == "hyp") ? exports["Der"]["hyp"](null)(d(c)(e[2]))
  : (e[0] == "ax") ? exports["Der"]["ax"](null)(e[2])
  : (e[0] == "_·_") ? exports["Der"]["_·_"](e[1])(null)(
    exports["rename"](null)(null)(exports["F"]["_⇒_"](e[1])(c))(d)(e[3])
  )(
    exports["rename"](null)(null)(e[1])(d)(e[4])
  )
  : (e[0] == "name") ? exports["Der"]["name"](e[1])(null)(
    exports["rename"](null)(null)(e[1])(d)(e[3])
  )(
    exports["rename"](null)(null)(c)(exports["lift"](null)(null)(null)(d))(e[4])
  )
  : undefined;
exports["wk"] = a => b => c => exports["rename"](null)(null)(b)(exports["Extend"]["old"]);
exports["ident"] = a => b => exports["Der"]["_·_"](
    exports["F"]["_⇒_"](b)(exports["F"]["_⇒_"](b)(b))
  )(null)(
    exports["Der"]["_·_"](
      exports["F"]["_⇒_"](b)(
        exports["F"]["_⇒_"](exports["F"]["_⇒_"](b)(b))(b)
    ) )(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["S"](null)(null)(null)
    ) )(
      exports["Der"]["ax"](null)(exports["Axiom"]["K"](null)(null))
  ) )(
    exports["Der"]["ax"](null)(exports["Axiom"]["K"](null)(null))
  );
exports["under"] = a => b => c => d => exports["Der"]["_·_"](b)(null)(
    exports["Der"]["ax"](null)(exports["Axiom"]["K"](null)(null))
  )(d);
exports["extendDed"] = a => b => c => d => e => f => g => (g[0] == "here") ? exports["Der"]["hyp"](null)(g)
  : (g[0] == "old") ? exports["wk"](null)(exports["F"]["_⇒_"](c)(f))(null)(e(f)(g[2]))
  : undefined;
exports["dedMap"] = a => b => c => d => e => f => (f[0] == "hyp") ? e(d)(f[2])
  : (f[0] == "ax") ? exports["under"](null)(d)(null)(exports["Der"]["ax"](null)(f[2]))
  : (f[0] == "_·_") ? exports["Der"]["_·_"](exports["F"]["_⇒_"](c)(f[1]))(null)(
    exports["Der"]["_·_"](
      exports["F"]["_⇒_"](c)(exports["F"]["_⇒_"](f[1])(d))
    )(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["S"](null)(null)(null)
    ) )(
      exports["dedMap"](null)(null)(c)(exports["F"]["_⇒_"](f[1])(d))(e)(f[3])
  ) )(
    exports["dedMap"](null)(null)(c)(f[1])(e)(f[4])
  )
  : (f[0] == "name") ? exports["Der"]["name"](exports["F"]["_⇒_"](c)(f[1]))(null)(
    exports["dedMap"](null)(null)(c)(f[1])(e)(f[3])
  )(
    exports["dedMap"](null)(null)(c)(d)(
      exports["extendDed"](null)(null)(c)(null)(e)
    )(f[4])
  )
  : undefined;
exports["dischargeVar"] = a => b => c => d => (d[0] == "here") ? exports["ident"](null)(b)
  : (d[0] == "old") ? exports["under"](null)(c)(null)(exports["Der"]["hyp"](null)(d[2]))
  : undefined;
exports["ded"] = a => b => c => exports["dedMap"](null)(null)(b)(c)(exports["dischargeVar"](null)(b));
exports["compose"] = a => b => c => d => e => f => exports["Der"]["_·_"](exports["F"]["_⇒_"](b)(c))(null)(
    exports["Der"]["_·_"](
      exports["F"]["_⇒_"](b)(exports["F"]["_⇒_"](c)(d))
    )(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["S"](null)(null)(null)
    ) )(
      exports["under"](null)(exports["F"]["_⇒_"](c)(d))(null)(f)
  ) )(e);
exports["Equiv"] = {};
exports["Equiv"]["forth"] = a => (a[0] == "iff") ? a[1]
  : undefined;
exports["Equiv"]["back"] = a => (a[0] == "iff") ? a[2]
  : undefined;
exports["iff"] = a => b => ["iff",a,b];
exports["through"] = a => b => c => d => e => f => (e[0] == "fixed") ? exports["iff"](
    exports["ident"](null)(exports["at"](null)(e)(c))
  )(
    exports["ident"](null)(exports["at"](null)(e)(d))
  )
  : (e[0] == "arg") ? f(e[1])
  : (e[0] == "_⇛_") ? (
    g => (
    h => (g[0] == "iff") ? (h[0] == "iff") ? exports["iff"](
    exports["Der"]["_·_"](
      exports["F"]["_⇒_"](exports["at"](null)(e[2])(c))(exports["at"](null)(e[2])(d))
    )(null)(
      exports["Der"]["_·_"](
        exports["F"]["_⇒_"](exports["at"](null)(e[1])(d))(exports["at"](null)(e[1])(c))
      )(null)(
        exports["Der"]["ax"](null)(
          exports["Axiom"]["zipImp"](null)(null)(null)(null)
      ) )(g[2])
    )(h[1])
  )(
    exports["Der"]["_·_"](
      exports["F"]["_⇒_"](exports["at"](null)(e[2])(d))(exports["at"](null)(e[2])(c))
    )(null)(
      exports["Der"]["_·_"](
        exports["F"]["_⇒_"](exports["at"](null)(e[1])(c))(exports["at"](null)(e[1])(d))
      )(null)(
        exports["Der"]["ax"](null)(
          exports["Axiom"]["zipImp"](null)(null)(null)(null)
      ) )(g[1])
    )(h[2])
  )
  : undefined
  : undefined
  )(
    exports["through"](null)(null)(c)(d)(e[2])(f)
  )
  )(
    exports["through"](null)(null)(c)(d)(e[1])(f)
  )
  : undefined;
exports["yesBits"] = a => b => c => d => e => f => g => (d[0] == "_▸_") ? (e[0] == "_▸_") ? (f[0] == "first") ? exports["iff"](
    exports["Der"]["_·_"](c)(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["yes₂"](null)(null)(null)
    ) )(g)
  )(
    exports["Der"]["_·_"](c)(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["yes₁"](null)(null)(null)
    ) )(g)
  )
  : (f[0] == "next") ? exports["yesBits"](null)(null)(c)(d[3])(e[3])(f[2])(g)
  : undefined
  : undefined
  : undefined;
exports["noBits"] = a => b => c => d => e => f => g => (d[0] == "_▸_") ? (e[0] == "_▸_") ? (f[0] == "first") ? exports["iff"](
    exports["Der"]["_·_"](exports["neg"](c))(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["no₂"](null)(null)(null)
    ) )(g)
  )(
    exports["Der"]["_·_"](exports["neg"](c))(null)(
      exports["Der"]["ax"](null)(
        exports["Axiom"]["no₁"](null)(null)(null)
    ) )(g)
  )
  : (f[0] == "next") ? exports["noBits"](null)(null)(c)(d[3])(e[3])(f[2])(g)
  : undefined
  : undefined
  : undefined;
exports["leftOK"] = a => b => c => d => e => exports["ded"](null)(exports["at"](null)(c)(d))(
    exports["at"](null)(c)(
      exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
  ) )(
    exports["Der"]["_·_"](exports["at"](null)(c)(d))(null)(
      exports["Equiv"]["forth"](
        exports["through"](null)(null)(d)(
          exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
        )(c)(
            f => exports["yesBits"](null)(null)(exports["at"](null)(c)(d))(d)(e)(f)(
            exports["Der"]["hyp"](null)(exports["Extend"]["here"])
    ) ) ) )(
      exports["Der"]["hyp"](null)(exports["Extend"]["here"])
  ) );
exports["tailOK"] = a => b => c => d => e => exports["ded"](null)(exports["at"](null)(c)(e))(
    exports["at"](null)(c)(
      exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
  ) )(
    exports["Der"]["_·_"](
      exports["F"]["_⇒_"](
        exports["neg"](exports["at"](null)(c)(d))
      )(
        exports["at"](null)(c)(
          exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
    ) ) )(null)(
      exports["Der"]["_·_"](
        exports["F"]["_⇒_"](exports["at"](null)(c)(d))(
          exports["at"](null)(c)(
            exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
      ) ) )(null)(
        exports["Der"]["ax"](null)(exports["Axiom"]["cases"](null)(null))
      )(
        exports["leftOK"](null)(null)(c)(d)(e)
    ) )(
      exports["ded"](null)(
        exports["neg"](exports["at"](null)(c)(d))
      )(
        exports["at"](null)(c)(
          exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
      ) )(
        exports["Der"]["_·_"](exports["at"](null)(c)(e))(null)(
          exports["Equiv"]["forth"](
            exports["through"](null)(null)(e)(
              exports["choose"](null)(exports["at"](null)(c)(d))(d)(e)
            )(c)(
                f => exports["noBits"](null)(null)(exports["at"](null)(c)(d))(d)(e)(f)(
                exports["Der"]["hyp"](null)(exports["Extend"]["here"])
        ) ) ) )(
          exports["Der"]["hyp"](null)(
            exports["Extend"]["old"](null)(exports["Extend"]["here"])
  ) ) ) ) );
exports["select"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => exports["zeros"](a),
      "_∷_": (d,e) => exports["choose"](null)(exports["at"](null)(b)(d))(d)(exports["select"](a)(b)(e))
  } );
exports["_∈_"]["head"] = a => ["head",a];
exports["_∈_"]["later"] = a => b => c => ["later",a,b,c];
exports["cover"] = a => b => c => d => e => f => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    e,
    {
      "_∷_": (g,h) => (f[0] == "head") ? exports["leftOK"](null)(null)(d)(g)(exports["select"](b)(d)(h))
      : (f[0] == "later") ? exports["compose"](null)(exports["at"](null)(d)(c))(
        exports["at"](null)(d)(exports["select"](b)(d)(h))
      )(
        exports["at"](null)(d)(exports["select"](b)(d)(e))
      )(
        exports["cover"](null)(b)(c)(d)(h)(f[3])
      )(
        exports["tailOK"](null)(null)(d)(g)(exports["select"](b)(d)(h))
      )
      : undefined
  } );
exports["Tagged"]["ordinary"] = a => b => ["ordinary",a,b];
exports["Tagged"]["schema"] = a => b => ["schema",a,b];
exports["Tagged"]["apply"] = a => b => c => d => ["apply",a,b,c,d];
exports["Tagged"]["letLine"] = a => b => c => d => ["letLine",a,b,c,d];
exports["Tagged"]["tag"] = a => ["tag",a];
exports["_++_"] = a => b => c => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    b,
    {
      "[]": () => c,
      "_∷_": (d,e) => z_jAgda_Agda_Builtin_List["List"]["_∷_"](d)(exports["_++_"](null)(e)(c))
  } );
exports["inL"] = a => b => c => d => e => (e[0] == "head") ? (f => g => agdaRTS.primSeq(f,g))(c)(exports["_∈_"]["head"](null))
  : (e[0] == "later") ? function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "_∷_": (f,g) => exports["_∈_"]["later"](null)(null)(
        exports["inL"](null)(null)(g)(null)(e[3])
  ) } )
  : undefined;
exports["inR"] = a => b => c => d => e => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    c,
    {
      "[]": () => e,
      "_∷_": (f,g) => exports["_∈_"]["later"](null)(null)(
        exports["inR"](null)(null)(g)(null)(e)
  ) } );
exports["uses"] = a => b => c => d => e => (e[0] == "ordinary") ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (e[0] == "schema") ? z_jAgda_Agda_Builtin_List["List"]["[]"]
  : (e[0] == "apply") ? exports["_++_"](null)(
    exports["uses"](null)(null)(null)(null)(e[3])
  )(
    exports["uses"](null)(null)(null)(null)(e[4])
  )
  : (e[0] == "letLine") ? exports["_++_"](null)(
    exports["uses"](null)(null)(null)(null)(e[3])
  )(
    exports["uses"](null)(null)(null)(null)(e[4])
  )
  : (e[0] == "tag") ? z_jAgda_Agda_Builtin_List["List"]["_∷_"](e[1])(
    z_jAgda_Agda_Builtin_List["List"]["[]"]
  )
  : undefined;
exports["replay"] = a => b => c => d => e => f => g => h => (f[0] == "ordinary") ? exports["Der"]["hyp"](null)(g(e)(f[2]))
  : (f[0] == "schema") ? exports["Der"]["ax"](null)(f[2])
  : (f[0] == "apply") ? exports["Der"]["_·_"](f[1])(null)(
    exports["replay"](null)(null)(null)(d)(exports["F"]["_⇒_"](f[1])(e))(f[3])(g)(
        i => j => h(i)(
        exports["inL"](null)(null)(
          exports["uses"](null)(null)(null)(null)(f[3])
        )(null)(j)
  ) ) )(
    exports["replay"](null)(null)(null)(d)(f[1])(f[4])(g)(
        i => j => h(i)(
        exports["inR"](null)(null)(
          exports["uses"](null)(null)(null)(null)(f[3])
        )(null)(j)
  ) ) )
  : (f[0] == "letLine") ? exports["Der"]["name"](f[1])(null)(
    exports["replay"](null)(null)(null)(d)(f[1])(f[3])(g)(
        i => j => h(i)(
        exports["inL"](null)(null)(
          exports["uses"](null)(null)(null)(null)(f[3])
        )(null)(j)
  ) ) )(
    exports["replay"](null)(null)(null)(d)(e)(f[4])(exports["lift"](null)(null)(null)(g))(
        i => j => exports["wk"](null)(
        exports["neg"](exports["at"](null)(d)(i))
      )(null)(
        h(i)(
          exports["inR"](null)(null)(
            exports["uses"](null)(null)(null)(null)(f[3])
          )(null)(j)
  ) ) ) )
  : (f[0] == "tag") ? h(f[1])(exports["_∈_"]["head"](null))
  : undefined;
exports["refuteCandidate"] = a => b => c => d => e => f => exports["compose"](null)(exports["at"](null)(c)(e))(
    exports["at"](null)(c)(exports["select"](a)(c)(d))
  )(exports["F"]["bot"])(exports["cover"](null)(a)(e)(c)(d)(f))(
    exports["Der"]["hyp"](null)(exports["Extend"]["here"])
  );
exports["extract"] = a => b => c => d => z_jAgda_Agda_Builtin_Sigma["_,_"](
    exports["select"](a)(c)(
      exports["uses"](null)(null)(null)(null)(d)
  ) )(
    exports["Der"]["_·_"](
      exports["neg"](
        exports["neg"](
          exports["at"](null)(c)(
            exports["select"](a)(c)(
              exports["uses"](null)(null)(null)(null)(d)
    ) ) ) ) )(null)(
      exports["Der"]["ax"](null)(exports["Axiom"]["DN"](null))
    )(
      exports["ded"](null)(
        exports["neg"](
          exports["at"](null)(c)(
            exports["select"](a)(c)(
              exports["uses"](null)(null)(null)(null)(d)
      ) ) ) )(exports["F"]["bot"])(
        exports["replay"](null)(null)(null)(c)(exports["F"]["bot"])(d)(exports["Extend"]["old"])(
          exports["refuteCandidate"](a)(null)(c)(
            exports["uses"](null)(null)(null)(null)(d)
  ) ) ) ) );
exports["runRegister"] = a => b => c => d => e => f => function(x,v) { if (x.length < 1) { return v["[]"](); } else { return v["_∷_"](x[0], x.slice(1)); } }(
    f,
    {
      "[]": () => exports["extract"](a)(null)(c(f))(d),
      "_∷_": (g,h) => (
        i => (i[0] == "_,_") ? (
        j => (
        k => z_jAgda_Agda_Builtin_Sigma["_,_"](j)(
        exports["Der"]["name"](exports["at"](null)(c(h))(i[1]))(null)(i[2])(k)
      )
      )(
        exports["Der"]["_·_"](
          exports["neg"](
            exports["neg"](
              exports["at"](null)(c(f))(
                exports["select"](a)(c(f))(
                  exports["uses"](null)(null)(null)(null)(e(g)(h)(i[1]))
        ) ) ) ) )(null)(
          exports["Der"]["ax"](null)(exports["Axiom"]["DN"](null))
        )(
          exports["ded"](null)(
            exports["neg"](
              exports["at"](null)(c(f))(
                exports["select"](a)(c(f))(
                  exports["uses"](null)(null)(null)(null)(e(g)(h)(i[1]))
          ) ) ) )(exports["F"]["bot"])(
            exports["replay"](null)(null)(null)(c(f))(exports["F"]["bot"])(e(g)(h)(i[1]))(exports["Extend"]["old"])(
              exports["refuteCandidate"](a)(null)(c(f))(
                exports["uses"](null)(null)(null)(null)(e(g)(h)(i[1]))
      ) ) ) ) )
      )(
        exports["select"](a)(c(f))(
          exports["uses"](null)(null)(null)(null)(e(g)(h)(i[1]))
      ) )
      : undefined
      )(
        exports["runRegister"](a)(null)(c)(d)(e)(h)
  ) } );
exports["_→ᵇ_"] = a => b => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(
    a,
    {
      "false": () => z_jAgda_Agda_Builtin_Bool["Bool"]["true"],
      "true": () => b
  } );
exports["ifᵇ"] = a => b => c => function (x,v) { return ((x)? v["true"]() : v["false"]()); }(a,{"false": () => c,"true": () => b});
exports["eval"] = a => b => (b[0] == "bot") ? z_jAgda_Agda_Builtin_Bool["Bool"]["false"]
  : (b[0] == "letter") ? a(b[1])
  : (b[0] == "_⇒_") ? exports["_→ᵇ_"](exports["eval"](a)(b[1]))(exports["eval"](a)(b[2]))
  : (b[0] == "mux") ? exports["ifᵇ"](exports["eval"](a)(b[1]))(exports["eval"](a)(b[2]))(exports["eval"](a)(b[3]))
  : undefined;
exports["absurd"] = a => b => undefined;
exports["complements"] = a => exports["Tagged"]["apply"](
    exports["at"](null)(exports["oneBit"])(
      exports["Word"]["_▸_"](null)(
        exports["neg"](exports["F"]["letter"](a))
      )(exports["Word"]["ε"])
  ) )(null)(
    exports["Tagged"]["tag"](
      exports["Word"]["_▸_"](null)(
        exports["neg"](exports["F"]["letter"](a))
      )(exports["Word"]["ε"])
  ) )(
    exports["Tagged"]["tag"](
      exports["Word"]["_▸_"](null)(exports["F"]["letter"](a))(exports["Word"]["ε"])
  ) );
exports["exampleWord"] = a => z_jAgda_Agda_Builtin_Sigma["Σ"]["fst"](
    exports["extract"](exports["one"])(null)(exports["oneBit"])(exports["complements"](a))
  );
exports["exampleProof"] = a => z_jAgda_Agda_Builtin_Sigma["Σ"]["snd"](
    exports["extract"](exports["one"])(null)(exports["oneBit"])(exports["complements"](a))
  );
exports["unusedTag"] = a => b => z_jAgda_Agda_Builtin_Sigma["Σ"]["snd"](
    exports["extract"](a)(null)(b)(
      exports["Tagged"]["ordinary"](null)(exports["Extend"]["here"])
  ) );
exports["F"]["bot"] = ["bot"];
exports["Word"]["ε"] = ["ε"];
exports["Extend"]["here"] = ["here"];
exports["Holds"]["tt"] = ["tt"];
exports["one"] = 1n;
exports["oneBit"] = exports["Matrix"]["arg"](exports["Fin"]["first"](null));

;export default exports;

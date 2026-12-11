# Entering formulas and proofs

Open the [translator](https://prop-trans-via-realisability.plushechidna8.chatgpt.site). Each example is editable. The input and the generated proof stay in the visitor’s browser.

## Formulas

In Paris–Wilkie mode the parameter is the value of the free variable `x`. Predicate letters survive translation. For example, enter `exists i < x. R(2*i+1)` and set `x` to 3 to obtain `(p_1 ∨ p_3 ∨ p_5)`. The endpoints of a strict range are 0 and the bound minus one. The empty conjunction is true and the empty disjunction is false.

In Cook mode the parameter is the width of `x`. At width 3 the input wires represent 0 through 7, with `x[0]` the least significant bit. For example, `exists i <= len(x). i = 3` holds precisely on the four inputs 4 through 7. The circuit computes the guard against the actual binary length of the input, including when it has leading zeroes. The length of zero is zero. Arithmetic is unsigned and intermediate results can grow beyond the input width.

| Expression | Syntax |
| --- | --- |
| Terms | Numerals, bound variables, `x`, `+`, `*`, `succ(t)`, `dbl(t)`, and in Cook mode `half(t)` |
| Atoms | `s = t`, `s < t`, `true`, `false`, and in Paris–Wilkie mode `R(t)` |
| Propositional connectives | `!`, `&`, `\|`, `->` in decreasing precedence. Implication associates to the right. |
| Paris–Wilkie quantifiers | `forall i < t. A`, `exists i < t. A` |
| Cook sharp quantifiers | `forall i <= len(t). A`, `exists i <= len(t). A` |

Parentheses group either terms or formulas. A quantifier binds as far right as its enclosing parentheses permit. Bound variables may shadow each other. The parser also accepts ∀, ∃, ≤, ¬, ∧, ∨, →, ×, ⊤ and ⊥.

## Short Hilbert proofs

Switch to **Proof**. Each line introduces an axiom or cites earlier lines. The following proof uses an arithmetic reflexivity instance as the premise of modus ponens.

```text
K (x = x) ; (x = 0)
REFL x
MP 1 2
```

Both modes accept `K A ; B`, `S A ; B ; C`, `ID A`, `DNE A`, `REFL t` and `MP i j`. For MP, line *i* must be an implication and line *j* must prove its antecedent. The checker compares source syntax before specialising to the chosen parameter. Paris–Wilkie outputs numbered Frege lines. Cook outputs a single table of gate definitions and circuit-Frege lines referencing that table. The last line identifies the conclusion.

## First-order Paris–Wilkie proofs

In the Paris–Wilkie proof field, enter a JSON list for the first-order arithmetic calculus. For example, `[["pred"], ["gen", 1]]` proves the universal closure of the bounded predecessor axiom. The output at 2 proves that 2 is zero or has a predecessor below 2.

The following proof uses bounded induction for `R(x) -> R(x)`. Its step is generalised on line 7. Modus ponens on line 10 applies a proof whose intermediate formula carries an unbounded universal quantifier. Change the value of `x` to specialise this same proof at a different number.

```json
[
  ["id", "R(0)"],
  ["foldImp", 1],
  ["id", "R(1+x)"],
  ["foldImp", 3],
  ["k", "R(1+x) -> R(1+x)", "R(x) -> R(x)"],
  ["mp", 5, 4],
  ["gen", 6],
  ["ind", "R(x) -> R(x)"],
  ["mp", 8, 2],
  ["mp", 9, 7]
]
```

A bounded formula is a string in the formula language above. An unrestricted formula can also be `["arr", A, B]` or `["all", "i", A]`. The latter binds the name `i` while parsing its body. The deep calculus distinguishes a bounded implication from an outer logical implication, so these are distinct proof representations. The fold and unfold commands implement the corresponding conversions. Numbered instructions refer to earlier instructions starting at 1. Generalisation closes the innermost free variable. The last line must be a bounded formula or its universal closure.

| First-order instruction | Operation |
| --- | --- |
| `["id", A]`, `["k", A, B]`, `["s", A, B, C]`, `["dne", A]` | Hilbert logical axioms and derived identity |
| `["mp", i, j]`, `["gen", i]`, `["spec", i, t]` | Modus ponens, number generalisation and term instantiation |
| `["instAx", A, t]`, `["dist", A, B]` | Universal instantiation and distribution axioms |
| `["ind", B]` | Introduce the induction axiom for bounded formula B. Successor in its step is written `1+x`. |
| `["refl", t]`, `["eqSub", A, s, t]` | Equality reflexivity and formula substitution |
| `["foldImp", i]`, `["unfoldImp", i]`, `["fold", B, i]`, `["unfold", i]` | Convert the outer connective or bounded quantifier between its two presentations |
| `["pred"]`, `["numeral", n]` | Bounded predecessor and a numeral schema |
| `["plusZero", t]`, `["timesZero", t]`, `["plusSucc", s, t]`, `["timesSucc", s, t]` | Defining equations for addition and multiplication |
| `["succNonzero", t]`, `["succInjective", s, t]`, `["belowZero", t]`, `["zeroBelowSucc", t]`, `["ltSuccIntro", s, t]`, `["ltSuccElim", s, t]` | Successor and strict-order axioms |

The example `INDUCTION-DEMO` prints a second proof of the oracle identity, built directly with the typed Agda constructors.

## Witness extraction

Run `COPY-WITNESS` at width 0, 1, 2 or 3 to extract the witness circuit from a typed arithmetic proof of $\forall x\,\exists y\le x\,(y=x)$. The output identifies the proof steps and witness wires and previews the actual gates. The witness is computed symbolically for every input of the selected width.

In Cook proof mode, `WITNESS-DEMO` runs the one-bit witness example on the highest input bit of a positive-width word. It displays the tagged hypotheses, candidate words, extracted selector and the end of the certified derivation. The Agda function returns the full proof.

An editable witness problem is a JSON object. In this one-bit example the tags record the candidate words `[x0]` and `[!x0]`. Their refutation has three lines. Agda extracts the selector and prints the corresponding circuit-Frege derivation.

```json
{"witnessBits":1, "matrix":"y0", "proof":[["tag",["x0"]],["tag",["!x0"]],["mp",2,1]]}
```

For an arithmetic matrix, replace `matrix` with `arithmetic`, using free variables `y` (the witness) and `x` (the input). For example:

```json
{"witnessBits":1, "arithmetic":"y = 0", "proof":[["tag",["false"]],["certify",["false"]],["mp",1,2]]}
```

`witnessBits` sets a width bound on the witness. Include a tighter numerical bound in the matrix if required. Words list bits least significant first. The checker accepts bit formulas over inputs `x0`, `x1`, … and, in the matrix, placeholders `y0`, `y1`, …. The Boolean grammar includes `!`, `&`, `|`, `->`, `true` and `false`. Each `tag` supplies the negated matrix at one candidate. The Hilbert commands `id`, `k`, `s`, `dne`, `cases` and `mp` are available. The `certify` command attempts to construct a Hilbert proof of the candidate's matrix by constant propagation. The last line must derive falsum before extraction can run.

## Interactive limits

The browser accepts Paris–Wilkie values through 256, Cook widths through 32 and numerals through 4096. It also bounds the text size, expanded ranges, proof traces and running time. First-order proof traces accept values through 16. Stop cancels the worker. The Agda theorems quantify over arbitrary natural numbers.

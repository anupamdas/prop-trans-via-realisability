{-# OPTIONS --safe --without-K #-}
module ProofModel where

import Cook as C
import CookCorrect as CC
import Adapter as A
import ProofInput as P
import Input as I

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- All uses of classical tautologies below are finite case analyses on two
-- explicit truth values. No classical axiom is needed in the metatheory.
infixr 4 _⇒_
_⇒_ : Bool → Bool → Bool
a ⇒ b = C.orB (C.notB a) b

k-valid : ∀ a b → (a ⇒ b ⇒ a) ≡ true
k-valid false b = refl
k-valid true false = refl
k-valid true true = refl

s-valid : ∀ a b c → ((a ⇒ b ⇒ c) ⇒ (a ⇒ b) ⇒ a ⇒ c) ≡ true
s-valid false b c = refl
s-valid true false c = refl
s-valid true true false = refl
s-valid true true true = refl

id-valid : ∀ a → (a ⇒ a) ≡ true
id-valid false = refl
id-valid true = refl

dne-valid : ∀ a → ((C.notB (C.notB a)) ⇒ a) ≡ true
dne-valid false = refl
dne-valid true = refl

mp-valid : ∀ {a b} → (a ⇒ b) ≡ true → a ≡ true → b ≡ true
mp-valid h refl = h

-- Equality in the arithmetic compiler compares arbitrary little-endian bit
-- lists with zero padding. This elementary special case justifies REFL.
word-reflexive : ∀ (w : List Bool) → C.Word.eqW C.boolean w w ≡ true
word-reflexive [] = refl
word-reflexive (false ∷ w) = word-reflexive w
word-reflexive (true ∷ w) = word-reflexive w

Env = List (List Bool)

value : Env → I.Form → Bool
value e a = C.Interpret.form C.boolean (A.cookFormula a) e

-- The induction hypothesis covers every earlier line, as required when an
-- input proof refers to a shared line many times by its number.
Valid : Env → List I.Form → Set
Valid e Γ = ∀ {a} → P.At a Γ → value e a ≡ true

rule-valid : ∀ {e Γ a} → Valid e Γ → P.Rule Γ a → value e a ≡ true
rule-valid {e} h (P.axK a b) = k-valid (value e a) (value e b)
rule-valid {e} h (P.axS a b c) = s-valid (value e a) (value e b) (value e c)
rule-valid {e} h (P.identity a) = id-valid (value e a)
rule-valid {e} h (P.doubleNegation a) = dne-valid (value e a)
rule-valid {e} h (P.reflexivity t) = word-reflexive (C.Interpret.term C.boolean (A.cookTerm t) e)
rule-valid {e} h (P.apply {a} {b} f x) = mp-valid {value e a} {value e b} (h f) (h x)

proof-valid : ∀ {e Γ} → P.Derivation Γ → Valid e Γ
proof-valid P.empty ()
proof-valid (P.extend d r) P.here = rule-valid (proof-valid d) r
proof-valid (P.extend d r) (P.there i) = proof-valid d i

-- Under every assignment of the n input wires, the Cook Boolean expression
-- of every accepted proof line is true, including intermediate cut formulas.
checked-expression : ∀ (p : P.Checked) {a} → P.At a (P.Checked.conclusions p)
                    → (σ : Nat → Bool) (n : Nat)
                    → C.truth σ (C.expression n (A.cookFormula a)) ≡ true
checked-expression p {a} i σ n rewrite CC.expression-correct σ n (A.cookFormula a) =
  proof-valid (P.Checked.derivation p) i

-- The same result for the numbered, shared DAG printed by the browser.
import CookDAG as DAG

checked-circuit : ∀ (p : P.Checked) {a} → P.At a (P.Checked.conclusions p)
                  → (σ : Nat → Bool) (n : Nat)
                  → DAG.evaluate σ (C.compile n (A.cookFormula a)) ≡ true
checked-circuit p {a} i σ n rewrite DAG.compile-correct σ n (A.cookFormula a) =
  proof-valid (P.Checked.derivation p) i

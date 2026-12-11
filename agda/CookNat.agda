{-# OPTIONS --safe --without-K #-}
module CookNat where

import Cook as C
import CookArithmetic as N
import CookSharp as S
import CookDAG as D
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open N using (_∙_; sym; cong)
module Bits = C.Interpret C.boolean

-- Source semantics on unbounded natural numbers, with inclusive quantifiers
-- over the actual length of the value of their bound.
formNat : C.Formula → List Nat → Bool
formNat C.bot e = false
formNat C.top e = true
formNat (C.eq t u) e = N.termNat t e == N.termNat u e
formNat (C.lt t u) e = N.termNat t e < N.termNat u e
formNat (C.neg f) e = C.notB (formNat f e)
formNat (C.conj f g) e = C.andB (formNat f e) (formNat g e)
formNat (C.disj f g) e = C.orB (formNat f e) (formNat g e)
formNat (C.imp f g) e = C.orB (C.notB (formNat f e)) (formNat g e)
formNat (C.allLen t f) e = S.upto C.universal (S.bitLength (N.termNat t e)) (λ j → formNat f (j ∷ e))
formNat (C.exLen t f) e = S.upto C.existential (S.bitLength (N.termNat t e)) (λ j → formNat f (j ∷ e))

upto-cong : ∀ m n f g → (∀ i → f i ≡ g i) → S.upto m n f ≡ S.upto m n g
upto-cong m zero f g h = h 0
upto-cong m (suc n) f g h rewrite h (suc n) | upto-cong m n f g h = refl

sharp-correct : ∀ m t f e →
  (∀ e' → Bits.form f e' ≡ formNat f (C.map N.value e')) →
  Bits.fold m (C.len (Bits.term t e)) (Bits.term t e) (λ i → Bits.form f (Bits.number i ∷ e))
  ≡ S.upto m (S.bitLength (N.termNat t (C.map N.value e))) (λ i → formNat f (i ∷ C.map N.value e))
sharp-correct m t f e ih = (S.fold-exact m w F ∙ upto-cong m (S.actual w) F G point)
                         ∙ cong (λ n → S.upto m n G) width-eq
  where
  w = Bits.term t e
  F = λ i → Bits.form f (Bits.number i ∷ e)
  G = λ i → formNat f (i ∷ C.map N.value e)
  point : ∀ i → F i ≡ G i
  point i = ih (Bits.number i ∷ e) ∙ cong (λ n → formNat f (n ∷ C.map N.value e)) (N.number-value i)
  width-eq = S.actual-value w ∙ cong S.bitLength (N.term-value t e)

form-correct : ∀ f e → Bits.form f e ≡ formNat f (C.map N.value e)
form-correct C.bot e = refl
form-correct C.top e = refl
form-correct (C.eq t u) e rewrite N.eq-value (Bits.term t e) (Bits.term u e) | N.term-value t e | N.term-value u e = refl
form-correct (C.lt t u) e rewrite N.lt-value (Bits.term t e) (Bits.term u e) | N.term-value t e | N.term-value u e = refl
form-correct (C.neg f) e = cong C.notB (form-correct f e)
form-correct (C.conj f g) e rewrite form-correct f e | form-correct g e = refl
form-correct (C.disj f g) e rewrite form-correct f e | form-correct g e = refl
form-correct (C.imp f g) e rewrite form-correct f e | form-correct g e = refl
form-correct (C.allLen t f) e = sharp-correct C.universal t f e (form-correct f)
form-correct (C.exLen t f) e = sharp-correct C.existential t f e (form-correct f)

-- End-to-end statement for the numbered gate list produced by extraction.
compile-correct : ∀ σ n f → D.evaluate σ (C.compile n f)
  ≡ formNat f (N.value (C.map (C.truth σ) (C.map C.inp (C.indices 0 n))) ∷ [])
compile-correct σ n f = D.compile-correct σ n f ∙ form-correct f _

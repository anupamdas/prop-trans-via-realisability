{-# OPTIONS --safe --erasure --without-K #-}
module CookNativeShared where

import CookShared as S
import CookDAG as D
import Cook as C
import CookNat as N
import CookArithmetic as B
import ProofInput as P
import ProofModel as M
import Adapter as A
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- The browser's direct DAG compiler, including the compiler for sharp bounds,
-- computes the truth value of the natural-number source formula on every
-- assignment. The statement is erased by extraction; the compiler is executable.
@0 compile-correct : ∀ σ n f → D.evaluate σ (S.compileShared n f)
  ≡ N.formNat f (B.value (C.map σ (C.indices 0 n)) ∷ [])
compile-correct σ n f = S.Sound.compile-correct σ n f B.∙ N.form-correct f _

@0 checked-circuit : ∀ (p : P.Checked) {a} → P.At a (P.Checked.conclusions p)
                  → (σ : Nat → Bool) (n : Nat)
                  → D.evaluate σ (S.compileShared n (A.cookFormula a)) ≡ true
checked-circuit p {a} i σ n = S.Sound.compile-correct σ n (A.cookFormula a) B.∙ M.proof-valid (P.Checked.derivation p) i

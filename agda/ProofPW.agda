{-# OPTIONS --safe --without-K #-}
module ProofPW where

import PW as P
import Hilbert as H
open import Adapter using (pwFormula; pwTerm)
open import Input
open import ProofInput
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.List using ([]; _∷_; List)
open import Agda.Builtin.Equality using (_≡_; refl)

self-eq : ∀ n → (n == n) ≡ true
self-eq zero = refl
self-eq (suc n) = self-eq n

module AtNumber (n : Nat) where
  target = λ a → P.run (pwFormula a) n
  Valid = λ a → [] H.⊢ target a

  rule : ∀ {Γ a} → Rule Γ a → (∀ {b} → At b Γ → Valid b) → Valid a
  rule (axK a b) prev = H.ax H.K
  rule (axS a b c) prev = H.ax H.S
  rule (identity a) prev = H.identity
  rule (doubleNegation a) prev = H.deduct (H.mp (H.ax H.DNE)
    (H.deduct (H.mp (H.mp (H.ax H.ne) (H.hyp (H.there H.here)))
                    (H.mp (H.ax H.ni) (H.hyp H.here)))))
  rule (reflexivity t) prev rewrite self-eq (P.evalT (pwTerm t) (P.input n)) = H.ax H.truth
  rule (apply f x) prev = H.mp (prev f) (prev x)

  line : ∀ {Γ a} → Derivation Γ → At a Γ → Valid a
  line (extend d p) here = rule p (line d)
  line (extend d p) (there i) = line d i

-- Instantiating a checked source proof at n constructs a closed target proof.
compile : ∀ n {a Γ} → Derivation (a ∷ Γ) → [] H.⊢ P.run (pwFormula a) n
compile n d = AtNumber.line n d here

{-# OPTIONS --safe --without-K #-}
module PWWidthBoundedOps where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
import PW as P
import Hilbert as H
import PWEncoding as E

-- A narrow conjunction already certifies every conjunct that can be projected.
-- In particular we do not need a cap on out-of-range indices of the matrix.
nth : ∀ {b} n j p → E.Narrows b (P.build n j p) →
      (i : H.Fin n) → E.Narrow b (p (H.index j i))
nth (suc n) j p (E.cons x xs) H.fz = x
nth (suc n) j p (E.cons x xs) (H.fs i) = nth n (suc j) p xs i

inherited : ∀ {b Γ} n j p (i : H.Fin n) {d : Γ H.⊢ P.allP (P.build n j p)} →
  E.Labels b d → E.Labels b (H.project n j p i d)
inherited n j p i d with E.last-label d
... | E.All ar xs = E.project-labels n j p i (room ar) (nth n j p xs) d
  where
  room : ∀ {b} → E.arity (P.build n j p) P.≤ b → n P.≤ b
  room le rewrite E.arity-range n j p = le

truth : ∀ {b p} → p ≡ P.yesP → E.Narrow b p
truth refl = E.T

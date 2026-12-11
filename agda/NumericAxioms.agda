{-# OPTIONS --safe --without-K #-}
module NumericAxioms where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
import PW as P
import Hilbert as H
import HilbertSource as S

private
  Z = P.lit 0
  succT : P.Term → P.Term
  succT t = P.add (P.lit 1) t
  x = P.var 0
  y = P.var 1

-- Free variables are universally generalisable. The predecessor axiom is
-- x = 0 ∨ ∃ i < x. Si = x; under the binder x has de Bruijn index 1.
predecessor = P.disj (P.eq x Z) (P.exB x (P.eq (succT x) y))

-- Robinson's seven arithmetic axioms, together with recursive defining
-- clauses for strict comparison. The two directions of the last clause
-- are separate Hilbert axioms.
data Numeric : S.Judgement → Set where
  nonzero : ∀ t → Numeric (S.embedJ (P.neg (P.eq (succT t) Z)))
  injective : ∀ s t → Numeric (S.embedJ (P.imp (P.eq (succT s) (succT t)) (P.eq s t)))
  pred : Numeric (S.embedJ predecessor)
  add-zero : ∀ t → Numeric (S.embedJ (P.eq (P.add t Z) t))
  add-succ : ∀ s t → Numeric (S.embedJ (P.eq (P.add s (succT t)) (succT (P.add s t))))
  mul-zero : ∀ t → Numeric (S.embedJ (P.eq (P.mul t Z) Z))
  mul-succ : ∀ s t → Numeric (S.embedJ (P.eq (P.mul s (succT t)) (P.add (P.mul s t) s)))
  below-zero : ∀ t → Numeric (S.embedJ (P.neg (P.lt t Z)))
  zero-below-succ : ∀ t → Numeric (S.embedJ (P.lt Z (succT t)))
  lt-succ-elim : ∀ s t → Numeric (S.embedJ (P.imp (P.lt (succT s) (succT t)) (P.lt s t)))
  lt-succ-intro : ∀ s t → Numeric (S.embedJ (P.imp (P.lt s t) (P.lt (succT s) (succT t))))

private
  cong : {A B : Set} {a b : A} → (f : A → B) → a ≡ b → f a ≡ f b
  cong f refl = refl
  sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
  sym refl = refl
  +-zero : ∀ n → n + 0 ≡ n
  +-zero zero = refl
  +-zero (suc n) = cong suc (+-zero n)
  +-suc : ∀ n m → n + suc m ≡ suc (n + m)
  +-suc zero m = refl
  +-suc (suc n) m = cong suc (+-suc n m)
  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)
  *-zero : ∀ a → a * 0 ≡ 0
  *-zero zero = refl
  *-zero (suc a) = *-zero a
  *-suc : ∀ a b → a * suc b ≡ (a * b) + a
  *-suc zero b = refl
  *-suc (suc a) b rewrite *-suc a b | +-suc (b + a * b) a | +-assoc b (a * b) a = refl
  eq-self : ∀ n → (n == n) ≡ true
  eq-self zero = refl
  eq-self (suc n) = eq-self n
  eq-proof : ∀ a b {Γ} → a ≡ b → Γ H.⊢ P.constant (a == b)
  eq-proof a .a refl rewrite eq-self a = H.ax H.truth

  last : ∀ n → H.Fin (suc n)
  last zero = H.fz
  last (suc n) = H.fs (last n)
  last-index : ∀ j n → H.index j (last n) ≡ j + n
  last-index j zero = sym (+-zero j)
  last-index j (suc n) rewrite last-index (suc j) n = sym (+-suc j n)

  -- Supply the concrete predecessor to a future-world refuter. At zero,
  -- the other disjunct already contradicts its supplied refuter.
  pred-at : ∀ n {Γ} → H.Real (H.embed predecessor (P.input n)) Γ
  pred-at zero i reject-zero j refuter = H.weaken j (reject-zero H.same (H.ax H.truth))
  pred-at (suc n) i reject-zero j refuter =
    refuter H.same (last n) H.same (eq-proof (suc (H.index 0 (last n))) (suc n) (cong suc (last-index 0 n)))

numeric-sound : S.AxiomInterpretation Numeric
numeric-sound (nonzero t) ρ i d = d
numeric-sound (injective s t) ρ i d = d
numeric-sound pred ρ = pred-at (ρ zero)
numeric-sound (add-zero t) ρ = eq-proof _ _ (+-zero (P.evalT t ρ))
numeric-sound (add-succ s t) ρ = eq-proof _ _ (+-suc (P.evalT s ρ) (P.evalT t ρ))
numeric-sound (mul-zero t) ρ = eq-proof _ _ (*-zero (P.evalT t ρ))
numeric-sound (mul-succ s t) ρ = eq-proof _ _ (*-suc (P.evalT s ρ) (P.evalT t ρ))
numeric-sound (below-zero t) ρ i d = d
numeric-sound (zero-below-succ t) ρ = H.ax H.truth
numeric-sound (lt-succ-elim s t) ρ i d = d
numeric-sound (lt-succ-intro s t) ρ i d = d

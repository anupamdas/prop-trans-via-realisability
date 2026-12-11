{-# OPTIONS --safe --without-K #-}
module HilbertSound where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; [])
open import PW using (Prop; Oracle; evalP; allP; anyP; build; notᵇ; andᵇ; orᵇ; impliesᵇ)
open import Hilbert using (Ax; K; S; DNE; truth; nil-and; cons-and; head-and; tail-and;
                           ni; ne; ci; ce; oi; oe; ei; ee; notP; _⊢_; _∈_; hyp; ax; mp)

private
  infixr 5 _⇒_
  _⇒_ = impliesᵇ

  -- Finite case analysis on Booleans, carried out in the metatheory.
  table₁ : (f : Bool → Bool) → f true ≡ true → f false ≡ true → ∀ x → f x ≡ true
  table₁ f t f₀ true = t
  table₁ f t f₀ false = f₀

  table₂ : (f : Bool → Bool → Bool) → f true true ≡ true → f true false ≡ true →
    f false true ≡ true → f false false ≡ true → ∀ x y → f x y ≡ true
  table₂ f a b c d true = table₁ (f true) a b
  table₂ f a b c d false = table₁ (f false) c d

  table₃ : (f : Bool → Bool → Bool → Bool) →
    f true true true ≡ true → f true true false ≡ true →
    f true false true ≡ true → f true false false ≡ true →
    f false true true ≡ true → f false true false ≡ true →
    f false false true ≡ true → f false false false ≡ true → ∀ x y z → f x y z ≡ true
  table₃ f a b c d e g h j true = table₂ (f true) a b c d
  table₃ f a b c d e g h j false = table₂ (f false) e g h j

-- The flat conjunction of the negated instances complements the flat
-- disjunction, including when the range is empty.
de-morgan : ∀ n j p r → evalP (allP (build n j (λ i → notP (p i)))) r
                        ≡ notᵇ (evalP (anyP (build n j p)) r)
de-morgan zero j p r = refl
de-morgan (suc n) j p r with evalP (p j) r
... | true = refl
... | false = de-morgan n (suc j) p r

axiom-valid : ∀ {a} → Ax a → ∀ r → evalP a r ≡ true
axiom-valid (K {p} {q}) r = table₂ (λ x y → x ⇒ y ⇒ x) refl refl refl refl (evalP p r) (evalP q r)
axiom-valid (S {p} {q} {s}) r = table₃ (λ x y z → (x ⇒ y ⇒ z) ⇒ (x ⇒ y) ⇒ x ⇒ z)
  refl refl refl refl refl refl refl refl (evalP p r) (evalP q r) (evalP s r)
axiom-valid (DNE {p}) r = table₁ (λ x → ((x ⇒ false) ⇒ false) ⇒ x) refl refl (evalP p r)
axiom-valid truth r = refl
axiom-valid nil-and r = refl
axiom-valid (cons-and {p} {ps}) r = table₂ (λ x y → x ⇒ y ⇒ andᵇ x y)
  refl refl refl refl (evalP p r) (evalP (allP ps) r)
axiom-valid (head-and {p} {ps}) r = table₂ (λ x y → andᵇ x y ⇒ x)
  refl refl refl refl (evalP p r) (evalP (allP ps) r)
axiom-valid (tail-and {p} {ps}) r = table₂ (λ x y → andᵇ x y ⇒ y)
  refl refl refl refl (evalP p r) (evalP (allP ps) r)
axiom-valid (ni {p}) r = table₁ (λ x → (x ⇒ false) ⇒ notᵇ x) refl refl (evalP p r)
axiom-valid (ne {p}) r = table₁ (λ x → notᵇ x ⇒ x ⇒ false) refl refl (evalP p r)
axiom-valid (ci {p} {q}) r = table₂ (λ x y → ((x ⇒ y ⇒ false) ⇒ false) ⇒ andᵇ x y)
  refl refl refl refl (evalP p r) (evalP q r)
axiom-valid (ce {p} {q}) r = table₂ (λ x y → andᵇ x y ⇒ (x ⇒ y ⇒ false) ⇒ false)
  refl refl refl refl (evalP p r) (evalP q r)
axiom-valid (oi {p} {q}) r = table₂ (λ x y → ((x ⇒ false) ⇒ y) ⇒ orᵇ x y)
  refl refl refl refl (evalP p r) (evalP q r)
axiom-valid (oe {p} {q}) r = table₂ (λ x y → orᵇ x y ⇒ (x ⇒ false) ⇒ y)
  refl refl refl refl (evalP p r) (evalP q r)
axiom-valid (ei n j p) r rewrite de-morgan n j p r =
  table₁ (λ x → (notᵇ x ⇒ false) ⇒ x) refl refl (evalP (anyP (build n j p)) r)
axiom-valid (ee n j p) r rewrite de-morgan n j p r =
  table₁ (λ x → x ⇒ notᵇ x ⇒ false) refl refl (evalP (anyP (build n j p)) r)

private
  apply-true : ∀ {x y} → (x ⇒ y) ≡ true → x ≡ true → y ≡ true
  apply-true d refl = d

sound : ∀ {Γ a} → Γ ⊢ a → (r : Oracle) → (∀ {p} → p ∈ Γ → evalP p r ≡ true) → evalP a r ≡ true
sound (hyp h) r assumptions = assumptions h
sound (ax a) r assumptions = axiom-valid a r
sound (mp f a) r assumptions = apply-true (sound f r assumptions) (sound a r assumptions)

tautology : ∀ {a} → [] ⊢ a → (r : Oracle) → evalP a r ≡ true
tautology d r = sound d r (λ ())

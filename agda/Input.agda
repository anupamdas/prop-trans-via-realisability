{-# OPTIONS --safe --without-K #-}
module Input where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

data Term : Set where
  lit var : Nat → Term
  succT half dbl : Term → Term
  add mul : Term → Term → Term

data Form : Set where
  top bot : Form
  rel : Term → Form
  eq lt : Term → Term → Form
  neg : Form → Form
  conj disj imp : Form → Form → Form
  allB exB allLen exLen : Term → Form → Form

one : ∀ {A B : Set} (f : A → B) {x y} → Maybe (x ≡ y) → Maybe (f x ≡ f y)
one f nothing = nothing
one f (just refl) = just refl

two : ∀ {A B C : Set} (f : A → B → C) {x y u v} → Maybe (x ≡ y) → Maybe (u ≡ v) → Maybe (f x u ≡ f y v)
two f (just refl) (just refl) = just refl
two f _ _ = nothing

sameNat : (x y : Nat) → Maybe (x ≡ y)
sameNat zero zero = just refl
sameNat (suc x) (suc y) = one suc (sameNat x y)
sameNat _ _ = nothing

sameT : (x y : Term) → Maybe (x ≡ y)
sameT (lit x) (lit y) = one lit (sameNat x y)
sameT (var x) (var y) = one var (sameNat x y)
sameT (succT x) (succT y) = one succT (sameT x y)
sameT (half x) (half y) = one half (sameT x y)
sameT (dbl x) (dbl y) = one dbl (sameT x y)
sameT (add a b) (add c d) = two add (sameT a c) (sameT b d)
sameT (mul a b) (mul c d) = two mul (sameT a c) (sameT b d)
sameT _ _ = nothing

same : (x y : Form) → Maybe (x ≡ y)
same top top = just refl
same bot bot = just refl
same (rel x) (rel y) = one rel (sameT x y)
same (eq a b) (eq c d) = two eq (sameT a c) (sameT b d)
same (lt a b) (lt c d) = two lt (sameT a c) (sameT b d)
same (neg a) (neg b) = one neg (same a b)
same (conj a b) (conj c d) = two conj (same a c) (same b d)
same (disj a b) (disj c d) = two disj (same a c) (same b d)
same (imp a b) (imp c d) = two imp (same a c) (same b d)
same (allB t a) (allB u b) = two allB (sameT t u) (same a b)
same (exB t a) (exB u b) = two exB (sameT t u) (same a b)
same (allLen t a) (allLen u b) = two allLen (sameT t u) (same a b)
same (exLen t a) (exLen u b) = two exLen (sameT t u) (same a b)
same _ _ = nothing

{-# OPTIONS --safe --without-K #-}
module PVLibrary where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
import Cook as C
import PW as P
import PWSize as Q

-- A code of arity k can only project the k supplied arguments.
data Ix : Nat → Set where
  vz : ∀ {n} → Ix (suc n)
  vs : ∀ {n} → Ix n → Ix (suc n)

infixr 5 _∷ᵥ_
data Vec (A : Set) : Nat → Set where
  nil : Vec A 0
  _∷ᵥ_ : ∀ {n} → A → Vec A n → Vec A (suc n)

at : ∀ {A k} → Ix k → Vec A k → A
at vz (x ∷ᵥ xs) = x
at (vs i) (x ∷ᵥ xs) = at i xs

mapV : ∀ {A B k} → (A → B) → Vec A k → Vec B k
mapV f nil = nil
mapV f (x ∷ᵥ xs) = f x ∷ᵥ mapV f xs

width : ∀ {A k} → Vec (List A) k → Nat
width nil = 0
width (u ∷ᵥ us) = P.max (C.len u) (width us)

-- Limited recursion takes a base of arity k and two steps on
-- (parent, previous register, k parameters). The clock describes a
-- polynomial number of bits available for all values of this register.
mutual
  data Code : Nat → Set where
    zeroF : ∀ {k} → Code k
    proj : ∀ {k} → Ix k → Code k
    bit0 bit1 : Code 1
    comp : ∀ {k m} → Code m → Codes k m → Code k
    recN : ∀ {k} → Q.Poly → Code k → Code (suc (suc k)) → Code (suc (suc k)) → Code (suc k)
  data Codes (k : Nat) : Nat → Set where
    end : Codes k 0
    arg : ∀ {m} → Code k → Codes k m → Codes k (suc m)

head : ∀ {A : Set} → A → List A → A
head d [] = d
head d (a ∷ as) = a

module Build {A : Set} (op : C.BitOps A) where
  open C.BitOps op
  Word = List A

  fit : Nat → Word → Word
  fit zero w = []
  fit (suc n) w = head z w ∷ fit n (C.tail w)

  mux : A → A → A → A
  mux c t e = either (both c t) (both (invB c) e)

  select : Nat → A → Word → Word → Word
  select zero c u v = []
  select (suc n) c u v = mux c (head z u) (head z v) ∷ select n c (C.tail u) (C.tail v)

  Step = Word → Word → Word

  -- The previous register is passed once to advance; its wires can be
  -- fanned out in both step circuits. The active bit inhibits padded
  -- zero prefixes, so 0 always retains the base value.
  advance : Nat → Step → Step → A → Word → Word → Word
  advance n e o₁ x xs reg = select n (C.Word.any op (x ∷ xs))
                            (select n x (o₁ xs reg) (e xs reg)) reg

  loop : Nat → Step → Step → Word → Word → Word
  loop n e o₁ base [] = fit n base
  loop n e o₁ base (x ∷ xs) = advance n e o₁ x xs (loop n e o₁ base xs)

  mutual
    compile : ∀ {k} → Code k → Vec Word k → Word
    compile zeroF xs = []
    compile (proj j) xs = at j xs
    compile bit0 (x ∷ᵥ nil) = z ∷ x
    compile bit1 (x ∷ᵥ nil) = o ∷ x
    compile (comp f gs) xs = compile f (arguments gs xs)
    compile (recN clock g e odd) (x ∷ᵥ xs) = loop (Q.value clock (width (x ∷ᵥ xs)))
      (λ u reg → compile e (u ∷ᵥ reg ∷ᵥ xs)) (λ u reg → compile odd (u ∷ᵥ reg ∷ᵥ xs))
      (compile g xs) x
    arguments : ∀ {k m} → Codes k m → Vec Word k → Vec Word m
    arguments end xs = nil
    arguments (arg t ts) xs = compile t xs ∷ᵥ arguments ts xs

-- Two limited recursions define the usual smash generator. shiftByLength
-- computes 2^|x| · y and smash computes 2^(|x|·|y|). Each recursive step
-- receives the previous register as its second argument.
doubleRegister : ∀ {k} → Code (suc (suc k))
doubleRegister = comp bit0 (arg (proj (vs vz)) end)

shiftByLength : Code 2
shiftByLength = recN (Q.plus (Q.K 1) (Q.plus Q.X Q.X)) (proj vz) doubleRegister doubleRegister

oneF : ∀ {k} → Code k
oneF = comp bit1 (arg zeroF end)

smashStep : Code 3
smashStep = comp shiftByLength (arg (proj (vs (vs vz))) (arg (proj (vs vz)) end))

smash : Code 2
smash = recN (Q.plus (Q.K 1) (Q.times Q.X Q.X)) oneF smashStep smashStep

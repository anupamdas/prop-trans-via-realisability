{-# OPTIONS --safe --erasure --without-K #-}
module PVLibraryCorrect where

open import PVLibrary
import Cook as C
import CookCorrect as CC
import CookShared as Sh
import CookDAG as D
import PWSize as Q
import CookArithmetic as A
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open C.BitOps

module Lift {A B : Set} (a : C.BitOps A) (b : C.BitOps B) (h : A → B) (H : CC.Hom a b h) where
  module S = Build a
  module T = Build b
  module L = CC.Lift a b h H
  open CC.Hom H
  M = C.map h
  E : ∀ {k} → Vec (List A) k → Vec (List B) k
  E = mapV M

  hd : ∀ xs → h (head (z a) xs) ≡ head (z b) (M xs)
  hd [] = zz
  hd (x ∷ xs) = refl
  width-law : ∀ {k} (xs : Vec _ k) → width (E xs) ≡ width xs
  width-law nil = refl
  width-law (x ∷ᵥ xs) rewrite C.len-map h x | width-law xs = refl
  lookup-law : ∀ {k} (j : Ix k) xs → M (at j xs) ≡ at j (E xs)
  lookup-law vz (x ∷ᵥ xs) = refl
  lookup-law (vs j) (x ∷ᵥ xs) = lookup-law j xs

  fit-law : ∀ n u → M (S.fit n u) ≡ T.fit n (M u)
  fit-law zero u = refl
  fit-law (suc n) u rewrite hd u | fit-law n (C.tail u) | L.tail' u = refl
  mux-law : ∀ c t e → h (S.mux c t e) ≡ T.mux (h c) (h t) (h e)
  mux-law c t e rewrite vv (both a c t) (both a (invB a c) e) | aa c t | aa (invB a c) e | ii c = refl
  select-law : ∀ n c u v → M (S.select n c u v) ≡ T.select n (h c) (M u) (M v)
  select-law zero c u v = refl
  select-law (suc n) c u v rewrite mux-law c (head (z a) u) (head (z a) v) | select-law n c (C.tail u) (C.tail v)
                                | hd u | hd v | L.tail' u | L.tail' v = refl

  Lifts : S.Step → T.Step → Set
  Lifts f g = ∀ u r → M (f u r) ≡ g (M u) (M r)

  advance-law : ∀ n e o₁ e' o' → Lifts e e' → Lifts o₁ o' → ∀ x xs r →
    M (S.advance n e o₁ x xs r) ≡ T.advance n e' o' (h x) (M xs) (M r)
  advance-law n e o₁ e' o' le lo x xs r
    rewrite select-law n (C.Word.any a (x ∷ xs)) (S.select n x (o₁ xs r) (e xs r)) r
          | select-law n x (o₁ xs r) (e xs r) | L.any' (x ∷ xs) | le xs r | lo xs r = refl

  loop-law : ∀ n e o₁ e' o' → Lifts e e' → Lifts o₁ o' → ∀ base xs →
    M (S.loop n e o₁ base xs) ≡ T.loop n e' o' (M base) (M xs)
  loop-law n e o₁ e' o' le lo base [] = fit-law n base
  loop-law n e o₁ e' o' le lo base (x ∷ xs)
    rewrite advance-law n e o₁ e' o' le lo x xs (S.loop n e o₁ base xs)
          | loop-law n e o₁ e' o' le lo base xs = refl

  mutual
    code-law : ∀ {k} (f : Code k) xs → M (S.compile f xs) ≡ T.compile f (E xs)
    code-law zeroF xs = refl
    code-law (proj j) xs = lookup-law j xs
    code-law bit0 (x ∷ᵥ nil) rewrite zz = refl
    code-law bit1 (x ∷ᵥ nil) rewrite oo = refl
    code-law (comp f gs) xs rewrite code-law f (S.arguments gs xs) | args-law gs xs = refl
    code-law (recN clock g e odd) (x ∷ᵥ xs)
      rewrite width-law (x ∷ᵥ xs)
            | loop-law (Q.value clock (width (x ∷ᵥ xs)))
              (λ u r → S.compile e (u ∷ᵥ r ∷ᵥ xs)) (λ u r → S.compile odd (u ∷ᵥ r ∷ᵥ xs))
              (λ u r → T.compile e (u ∷ᵥ r ∷ᵥ E xs)) (λ u r → T.compile odd (u ∷ᵥ r ∷ᵥ E xs))
              (λ u r → code-law e (u ∷ᵥ r ∷ᵥ xs)) (λ u r → code-law odd (u ∷ᵥ r ∷ᵥ xs)) (S.compile g xs) x
            | code-law g xs = refl
    args-law : ∀ {k m} (gs : Codes k m) xs → E (S.arguments gs xs) ≡ T.arguments gs (E xs)
    args-law end xs = refl
    args-law (arg t ts) xs rewrite code-law t xs | args-law ts xs = refl

-- A concrete family of numbered fan-in-two Boolean circuits, one per
-- output bit. Its correctness theorem quantifies over every finite code
-- and every valuation of the circuits provided as arguments.
net : Sh.Bit → C.Circuit
net b = Sh.discharge (Sh.unwrap b)

circuits : ∀ {k} → Code k → Vec (List Sh.Bit) k → List C.Circuit
circuits f xs = C.map net (Build.compile Sh.operations f xs)

@0 circuit-correct : ∀ {k} σ (f : Code k) xs →
  C.map (D.evaluate σ) (circuits f xs) ≡ Build.compile C.boolean f (mapV (C.map (Sh.read σ)) xs)
circuit-correct σ f xs = bits-ok (Build.compile Sh.operations f xs) A.∙ Lift.code-law Sh.operations C.boolean (Sh.read σ) (Sh.Sound.sound σ) f xs
  where
  bits-ok : ∀ bs → C.map (D.evaluate σ) (C.map net bs) ≡ C.map (Sh.read σ) bs
  bits-ok [] = refl
  bits-ok (b ∷ bs) rewrite Sh.discharge-correct σ (Sh.unwrap b) | Sh.Sound.unwrap-ok σ b | bits-ok bs = refl

import PVLibraryNat as PN

-- End-to-end numerical semantics of the emitted gate lists. The premise is
-- the Cobham derivation of the meaning of the finite function symbol, with
-- its numerical equations and length-bound proof at each recursion.
@0 number-correct : ∀ {k c F} → PN.Defines {k} c F → ∀ σ xs →
  A.value (C.map (D.evaluate σ) (circuits c xs)) ≡ F (mapV A.value (mapV (C.map (Sh.read σ)) xs))
number-correct {c = c} d σ xs = C.cong A.value (circuit-correct σ c xs) A.∙ PN.represents d _

-- Closed extraction regressions for leading zeroes and nested recursion.
smash-two-three : A.value (Build.compile C.boolean smash (C.bits 2 ∷ᵥ C.bits 3 ∷ᵥ nil)) ≡ 16
smash-two-three = refl

padded-zero : A.value (Build.compile C.boolean smash ((Agda.Builtin.Bool.false ∷ Agda.Builtin.Bool.false ∷ []) ∷ᵥ C.bits 3 ∷ᵥ nil)) ≡ 1
padded-zero = refl

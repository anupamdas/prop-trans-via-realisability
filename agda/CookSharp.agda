{-# OPTIONS --safe --without-K #-}
module CookSharp where

import Cook as C
import CookArithmetic as A
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import PW using (_≤_; z≤; s≤; ≤refl; ≤step; ≤trans)
open A using (_∙_; sym; cong; value)
open C.Word C.boolean
open C.Interpret C.boolean using (join; guarded; fold)

private
  next : Bool → Nat → Nat
  next true n = suc n
  next false zero = zero
  next false (suc n) = suc (suc n)

-- Count bits through the highest set bit. All zero paddings have length 0.
actual : List Bool → Nat
actual [] = 0
actual (x ∷ xs) = next x (actual xs)

bitLength : Nat → Nat
bitLength n = actual (C.bits n)

private
  any-next : ∀ b n → C.orB b (A.nonzero n) ≡ A.nonzero (next b n)
  any-next true n = refl
  any-next false zero = refl
  any-next false (suc n) = refl

  any-length : ∀ w → any w ≡ A.nonzero (actual w)
  any-length [] = refl
  any-length (b ∷ w) rewrite any-length w = any-next b (actual w)

  zero-length : ∀ w → C.notB (any w) ≡ true → zero ≡ actual w
  zero-length w rewrite any-length w with actual w
  ... | zero = λ h → refl
  ... | suc n = λ ()

  same-length : ∀ v w → eqW v w ≡ true → actual v ≡ actual w
  same-length [] w e = zero-length w e
  same-length (b ∷ v) [] e = sym (zero-length (b ∷ v) e)
  same-length (false ∷ v) (false ∷ w) e = cong (next false) (same-length v w e)
  same-length (true ∷ v) (true ∷ w) e = cong suc (same-length v w e)
  same-length (false ∷ v) (true ∷ w) ()
  same-length (true ∷ v) (false ∷ w) ()

  eq-self : ∀ n → (n == n) ≡ true
  eq-self zero = refl
  eq-self (suc n) = eq-self n

  canonical : ∀ w → eqW w (C.bits (value w)) ≡ true
  canonical w rewrite A.eq-value w (C.bits (value w)) | A.bits-value (value w) = eq-self (value w)

actual-value : ∀ w → actual w ≡ bitLength (value w)
actual-value w = same-length w (C.bits (value w)) (canonical w)

private
  fits : Nat → Nat → Bool
  fits zero n = true
  fits (suc n) zero = false
  fits (suc n) (suc m) = fits n m

  first-bit : ∀ n → A.nonzero n ≡ fits 1 n
  first-bit zero = refl
  first-bit (suc _) = refl

  later-bit : ∀ b n i → fits (suc i) n ≡ fits (suc (suc i)) (next b n)
  later-bit true n i = refl
  later-bit false zero i = refl
  later-bit false (suc n) i = refl

  suffix-active : ∀ i w → any (C.drop i w) ≡ fits (suc i) (actual w)
  suffix-active zero w = any-length w ∙ first-bit (actual w)
  suffix-active (suc i) [] = refl
  suffix-active (suc i) (b ∷ w) = suffix-active i w ∙ later-bit b (actual w) i

guard-exact : ∀ i w → guard i w ≡ fits i (actual w)
guard-exact zero w = refl
guard-exact (suc i) w = suffix-active i w

-- The unguarded arithmetic quantifier includes zero and its bound.
upto : C.Mode → Nat → (Nat → Bool) → Bool
upto m zero f = f zero
upto m (suc n) f = join m (f (suc n)) (upto m n f)

private
  short : ∀ b n → next b n ≤ suc n
  short true n = ≤refl
  short false zero = z≤
  short false (suc n) = ≤refl

  width : ∀ w → actual w ≤ C.len w
  width [] = z≤
  width (b ∷ w) = ≤trans (short b (actual w)) (s≤ (width w))

  data Cut (i k : Nat) : Set where
    inside : i ≤ k → Cut i k
    outside : suc k ≤ i → Cut i k

  cut : ∀ i k → Cut i k
  cut zero k = inside z≤
  cut (suc i) zero = outside (s≤ z≤)
  cut (suc i) (suc k) with cut i k
  ... | inside h = inside (s≤ h)
  ... | outside h = outside (s≤ h)

  min : Nat → Nat → Nat
  min zero k = zero
  min (suc i) zero = zero
  min (suc i) (suc k) = suc (min i k)

  min-l : ∀ {i k} → i ≤ k → min i k ≡ i
  min-l z≤ = refl
  min-l (s≤ h) = cong suc (min-l h)

  min-r : ∀ {i k} → k ≤ i → min i k ≡ k
  min-r {zero} z≤ = refl
  min-r {suc i} z≤ = refl
  min-r (s≤ h) = cong suc (min-r h)

  fits-yes : ∀ {i k} → i ≤ k → fits i k ≡ true
  fits-yes z≤ = refl
  fits-yes (s≤ h) = fits-yes h

  fits-no : ∀ {i k} → suc k ≤ i → fits i k ≡ false
  fits-no {suc i} {zero} h = refl
  fits-no {suc i} {suc k} (s≤ h) = fits-no h

  pred≤ : ∀ {i k} → suc i ≤ suc k → i ≤ k
  pred≤ (s≤ h) = h

  take : ∀ m a → guarded m true a ≡ a
  take C.universal a = refl
  take C.existential a = refl
  skip : ∀ m a b → join m (guarded m false a) b ≡ b
  skip C.universal a b = refl
  skip C.existential a b = refl

  fold-cut : ∀ m n w f → fold m n w f ≡ upto m (min n (actual w)) f
  fold-cut m zero w f = take m (f zero)
  fold-cut m (suc n) w f rewrite guard-exact (suc n) w | fold-cut m n w f with cut (suc n) (actual w)
  ... | inside h rewrite fits-yes h | take m (f (suc n)) | min-l h | min-l (≤trans (≤step ≤refl) h) = refl
  ... | outside h rewrite fits-no h | min-r (≤step (pred≤ h)) | min-r (pred≤ h) =
    skip m (f (suc n)) (upto m (actual w) f)

fold-exact : ∀ m w f → fold m (C.len w) w f ≡ upto m (actual w) f
fold-exact m w f rewrite fold-cut m (C.len w) w f | min-r (width w) = refl

storage-bound : ∀ w → actual w ≤ C.len w
storage-bound = width

-- Bridge the Boolean guard to the inclusive order on natural numbers.
guard-active : ∀ i w → i ≤ actual w → guard i w ≡ true
guard-active i w le = guard-exact i w ∙ fits-yes le

guard-only : ∀ i w → guard i w ≡ true → i ≤ actual w
guard-only i w h with cut i (actual w)
... | inside le = le
... | outside gt with sym h ∙ (guard-exact i w ∙ fits-no gt)
...   | ()

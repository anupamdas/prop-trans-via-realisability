{-# OPTIONS --safe --without-K #-}
module CookCorrect where

open import Cook
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open BitOps

-- A homomorphism of Boolean gate interpretations lifts through word arithmetic,
-- binders, and formulas. Instantiate with the evaluation of a symbolic gate.
record Hom {A B : Set} (a : BitOps A) (b : BitOps B) (h : A → B) : Set where
  field zz : h (z a) ≡ z b
        oo : h (o a) ≡ o b
        ii : ∀ x → h (invB a x) ≡ invB b (h x)
        aa : ∀ x y → h (both a x y) ≡ both b (h x) (h y)
        vv : ∀ x y → h (either a x y) ≡ either b (h x) (h y)
        xx' : ∀ x y → h (parity a x y) ≡ parity b (h x) (h y)

and-right₀ : ∀ x → false ≡ andB x false
and-right₀ false = refl
and-right₀ true = refl
and-right₁ : ∀ x → x ≡ andB x true
and-right₁ false = refl
and-right₁ true = refl
or-right₀ : ∀ x → x ≡ orB x false
or-right₀ false = refl
or-right₀ true = refl
or-right₁ : ∀ x → true ≡ orB x true
or-right₁ false = refl
or-right₁ true = refl
xor-right₀ : ∀ x → x ≡ xorB x false
xor-right₀ false = refl
xor-right₀ true = refl
xor-right₁ : ∀ x → notB x ≡ xorB x true
xor-right₁ false = refl
xor-right₁ true = refl

module Gates (σ : Nat → Bool) where
  h = truth σ

  not-sound : ∀ a → h (eNot a) ≡ notB (h a)
  not-sound a with view a
  ... | fixed b = refl
  ... | other = refl

  and-sound : ∀ a b → h (eAnd a b) ≡ andB (h a) (h b)
  and-sound a b with view a | view b
  ... | fixed false | _ = refl
  ... | fixed true | _ = refl
  ... | other | fixed false = and-right₀ (h a)
  ... | other | fixed true = and-right₁ (h a)
  ... | other | other = refl

  or-sound : ∀ a b → h (eOr a b) ≡ orB (h a) (h b)
  or-sound a b with view a | view b
  ... | fixed false | _ = refl
  ... | fixed true | _ = refl
  ... | other | fixed false = or-right₀ (h a)
  ... | other | fixed true = or-right₁ (h a)
  ... | other | other = refl

  xor-sound : ∀ a b → h (eXor a b) ≡ xorB (h a) (h b)
  xor-sound a b with view a | view b
  ... | fixed false | _ = refl
  ... | fixed true | _ = not-sound b
  ... | other | fixed false = xor-right₀ (h a)
  ... | other | fixed true rewrite not-sound a = xor-right₁ (h a)
  ... | other | other = refl

  sound : Hom symbolic boolean h
  sound = record { zz = refl; oo = refl; ii = not-sound; aa = and-sound; vv = or-sound; xx' = xor-sound }

module Lift {A B : Set} (a : BitOps A) (b : BitOps B) (h : A → B) (H : Hom a b h) where
  open Hom H
  module X = Word a
  module Y = Word b
  module S = Interpret a
  module T = Interpret b
  hm = map h

  mc : ∀ c xs ys → hm (X.addCarry c xs ys) ≡ Y.addCarry (h c) (hm xs) (hm ys)
  mc c [] [] = refl
  mc c [] (y ∷ ys) rewrite xx' c y | mc (both a c y) [] ys | aa c y = refl
  mc c (x ∷ xs) [] rewrite xx' x c | mc (both a x c) xs [] | aa x c = refl
  mc c (x ∷ xs) (y ∷ ys)
    rewrite xx' (parity a x y) c
          | mc (either a (both a x y) (both a (parity a x y) c)) xs ys
          | vv (both a x y) (both a (parity a x y) c)
          | aa x y | aa (parity a x y) c | xx' x y = refl

  add : ∀ xs ys → hm (X.plusW xs ys) ≡ Y.plusW (hm xs) (hm ys)
  add xs ys rewrite mc (z a) xs ys | zz = refl

  mask : ∀ v ys → hm (map (both a v) ys) ≡ map (both b (h v)) (hm ys)
  mask v [] = refl
  mask v (y ∷ ys) rewrite aa v y | mask v ys = refl

  mul : ∀ xs ys → hm (X.mulW xs ys) ≡ Y.mulW (hm xs) (hm ys)
  mul [] ys = refl
  mul (x ∷ xs) ys rewrite add (map (both a x) ys) (z a ∷ X.mulW xs ys)
                         | mask x ys | zz | mul xs ys = refl

  any' : ∀ xs → h (X.any xs) ≡ Y.any (hm xs)
  any' [] = zz
  any' (x ∷ xs) rewrite vv x (X.any xs) | any' xs = refl

  equal : ∀ xs ys → h (X.eqW xs ys) ≡ Y.eqW (hm xs) (hm ys)
  equal [] ys rewrite ii (X.any ys) | any' ys = refl
  equal (x ∷ xs) [] rewrite ii (X.any (x ∷ xs)) | any' (x ∷ xs) = refl
  equal (x ∷ xs) (y ∷ ys)
    rewrite aa (invB a (parity a x y)) (X.eqW xs ys)
          | ii (parity a x y) | xx' x y | equal xs ys = refl

  less : ∀ c xs ys → h (X.borrow c xs ys) ≡ Y.borrow (h c) (hm xs) (hm ys)
  less c [] [] = refl
  less c [] (y ∷ ys) rewrite less (either a y c) [] ys | vv y c = refl
  less c (x ∷ xs) [] rewrite less (both a (invB a x) c) xs [] | aa (invB a x) c | ii x = refl
  less c (x ∷ xs) (y ∷ ys)
    rewrite less (either a (both a (invB a x) y) (both a (invB a (parity a x y)) c)) xs ys
          | vv (both a (invB a x) y) (both a (invB a (parity a x y)) c)
          | aa (invB a x) y | aa (invB a (parity a x y)) c
          | ii x | ii (parity a x y) | xx' x y = refl

  dropping : ∀ n xs → hm (drop n xs) ≡ drop n (hm xs)
  dropping zero xs = refl
  dropping (suc n) [] = refl
  dropping (suc n) (x ∷ xs) = dropping n xs

  guard' : ∀ i w → h (X.guard i w) ≡ Y.guard i (hm w)
  guard' zero w = oo
  guard' (suc i) w rewrite any' (drop i w) | dropping i w = refl

  literal : ∀ xs → hm (map S.fromBit xs) ≡ map T.fromBit xs
  literal [] = refl
  literal (false ∷ xs) rewrite zz | literal xs = refl
  literal (true ∷ xs) rewrite oo | literal xs = refl

  lookup : ∀ env i → hm (get [] env i) ≡ get [] (map hm env) i
  lookup [] i = refl
  lookup (x ∷ xs) zero = refl
  lookup (x ∷ xs) (suc i) = lookup xs i

  tail' : ∀ xs → hm (tail xs) ≡ tail (hm xs)
  tail' [] = refl
  tail' (x ∷ xs) = refl

  terms : ∀ t e → hm (S.term t e) ≡ T.term t (map hm e)
  terms (var i) e = lookup e i
  terms (lit n) e = literal (bits n)
  terms (succ t) e rewrite add (S.term t e) (o a ∷ []) | terms t e | oo = refl
  terms (half t) e rewrite tail' (S.term t e) | terms t e = refl
  terms (dbl t) e rewrite zz | terms t e = refl
  terms (plus t u) e rewrite add (S.term t e) (S.term u e) | terms t e | terms u e = refl
  terms (times t u) e rewrite mul (S.term t e) (S.term u e) | terms t e | terms u e = refl

  join' : ∀ m x y → h (S.join m x y) ≡ T.join m (h x) (h y)
  join' universal = aa
  join' existential = vv

  guarded' : ∀ m g v → h (S.guarded m g v) ≡ T.guarded m (h g) (h v)
  guarded' universal g v rewrite vv (invB a g) v | ii g = refl
  guarded' existential = aa

  fold' : ∀ m n w f g → (∀ i → h (f i) ≡ g i) →
    h (S.fold m n w f) ≡ T.fold m n (hm w) g
  fold' m zero w f g p rewrite guarded' m (X.guard 0 w) (f 0) | guard' 0 w | p 0 = refl
  fold' m (suc n) w f g p
    rewrite join' m (S.guarded m (X.guard (suc n) w) (f (suc n))) (S.fold m n w f)
          | guarded' m (X.guard (suc n) w) (f (suc n))
          | guard' (suc n) w | p (suc n) | fold' m n w f g p = refl

  trans : ∀ {K : Set} {p q r : K} → p ≡ q → q ≡ r → p ≡ r
  trans refl refl = refl

  quantified : ∀ m t f e → (∀ env → h (S.form f env) ≡ T.form f (map hm env)) →
    let w = S.term t e; w' = T.term t (map hm e)
    in h (S.fold m (len w) w (λ i → S.form f (S.number i ∷ e)))
       ≡ T.fold m (len w') w' (λ i → T.form f (T.number i ∷ map hm e))
  quantified m t f e ih =
    trans (fold' m (len w) w (λ i → S.form f (S.number i ∷ e)) f' inst)
          (finish w (T.term t (map hm e)) (terms t e))
    where
    w = S.term t e
    f' = λ i → T.form f (T.number i ∷ map hm e)
    inst : ∀ i → h (S.form f (S.number i ∷ e)) ≡ f' i
    inst i rewrite ih (S.number i ∷ e) | literal (bits i) = refl
    finish : ∀ w w' → hm w ≡ w' → T.fold m (len w) (hm w) f' ≡ T.fold m (len w') w' f'
    finish w .(hm w) refl rewrite len-map h w = refl

  forms : ∀ f e → h (S.form f e) ≡ T.form f (map hm e)
  forms bot e = zz
  forms top e = oo
  forms (eq t u) e rewrite equal (S.term t e) (S.term u e) | terms t e | terms u e = refl
  forms (lt t u) e rewrite less (z a) (S.term t e) (S.term u e) | zz | terms t e | terms u e = refl
  forms (neg f) e rewrite ii (S.form f e) | forms f e = refl
  forms (conj f g) e rewrite aa (S.form f e) (S.form g e) | forms f e | forms g e = refl
  forms (disj f g) e rewrite vv (S.form f e) (S.form g e) | forms f e | forms g e = refl
  forms (imp f g) e rewrite vv (invB a (S.form f e)) (S.form g e)
                          | ii (S.form f e) | forms f e | forms g e = refl
  forms (allLen t f) e = quantified universal t f e (forms f)
  forms (exLen t f) e = quantified existential t f e (forms f)

expression-correct : ∀ σ n f → truth σ (expression n f) ≡
  Interpret.form boolean f (map (truth σ) (map inp (indices 0 n)) ∷ [])
expression-correct σ n f = Lift.forms symbolic boolean (truth σ) (Gates.sound σ) f _

{-# OPTIONS --safe --without-K #-}
module WitnessCook where

import Cook as C
import CookNat as N
import CookArithmetic as A
import CookCorrect as CC
import Witness as W
import WitnessSource as H
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open W using (F; Word; Matrix; at; _⇛_; fixed; arg; Fin; first; next; _▸_; ε; Holds; bit; eval; Empty; Der; _⇒_; bot)
open A using (_∙_; cong)

-- Witness placeholders are specialised to fixed-width words. Other
-- arithmetic variables may be arbitrary symbolic parameter words.
z o : ∀ {b} → Matrix b
z = fixed bot
o = z ⇛ z
inv : ∀ {b} → Matrix b → Matrix b
inv x = x ⇛ z
both either parity : ∀ {b} → Matrix b → Matrix b → Matrix b
both x y = inv (x ⇛ inv y)
either x y = inv x ⇛ y
parity x y = both (either x y) (inv (both x y))

ops : ∀ {b} → C.BitOps (Matrix b)
ops = C.kit z o inv both either parity

kit-correct : ∀ {b} (σ : Nat → Bool) (w : Word b) →
  CC.Hom ops C.boolean (λ m → eval σ (at m w))
kit-correct σ w = record
  { zz = refl; oo = refl; ii = n; aa = a; vv = v; xx' = x }
  where
  value = λ m → eval σ (at m w)
  n : ∀ m → value (inv m) ≡ C.notB (value m)
  n m with value m
  ... | false = refl
  ... | true = refl
  a : ∀ m k → value (both m k) ≡ C.andB (value m) (value k)
  a m k with value m | value k
  ... | false | false = refl
  ... | false | true = refl
  ... | true | false = refl
  ... | true | true = refl
  v : ∀ m k → value (either m k) ≡ C.orB (value m) (value k)
  v m k with value m | value k
  ... | false | false = refl
  ... | false | true = refl
  ... | true | false = refl
  ... | true | true = refl
  x : ∀ m k → value (parity m k) ≡ C.xorB (value m) (value k)
  x m k with value m | value k
  ... | false | false = refl
  ... | false | true = refl
  ... | true | false = refl
  ... | true | true = refl

tab : ∀ {T : Set} b → (Fin b → T) → List T
tab zero f = []
tab (suc n) f = f first ∷ tab n (λ i → f (next i))

compileMatrix : (b : Nat) → C.Formula → List (List F) → Matrix b
compileMatrix b c env =
  C.Interpret.form ops c (tab b arg ∷ C.map (C.map fixed) env)

map-tab : ∀ {P Q : Set} (f : P → Q) b (g : Fin b → P) →
          C.map f (tab b g) ≡ tab b (λ i → f (g i))
map-tab f zero g = refl
map-tab f (suc n) g = cong (λ xs → f (g first) ∷ xs) (map-tab f n (λ i → g (next i)))

map-fixed : ∀ {b} σ (w : Word b) xs →
  C.map (λ m → eval σ (at m w)) (C.map fixed xs) ≡ C.map (eval σ) xs
map-fixed σ w [] = refl
map-fixed σ w (x ∷ xs) = cong (λ ys → eval σ x ∷ ys) (map-fixed σ w xs)

map-env : ∀ {b} σ (w : Word b) xs →
  C.map (C.map (λ m → eval σ (at m w))) (C.map (C.map fixed) xs) ≡ C.map (C.map (eval σ)) xs
map-env σ w [] = refl
map-env σ w (x ∷ xs) rewrite map-fixed σ w x | map-env σ w xs = refl

wordValue : ∀ {b} → (Nat → Bool) → Word b → Nat
wordValue {b} σ w = A.value (tab b (λ i → eval σ (bit w i)))

paramValues : (Nat → Bool) → List (List F) → List Nat
paramValues σ env = C.map A.value (C.map (C.map (eval σ)) env)

matrix-correct : ∀ b c env σ w →
  eval σ (at (compileMatrix b c env) w) ≡
  N.formNat c (wordValue σ w ∷ paramValues σ env)
matrix-correct b c env σ w =
  (CC.Lift.forms ops C.boolean f (kit-correct σ w) c e ∙
  cong (C.Interpret.form C.boolean c) vars) ∙ N.form-correct c e'
  where
  f = λ m → eval σ (at m w)
  e = tab b arg ∷ C.map (C.map fixed) env
  e' = tab b (λ i → eval σ (bit w i)) ∷ C.map (C.map (eval σ)) env
  vars : C.map (C.map f) e ≡ e'
  vars rewrite map-tab f b arg | map-env σ w env = refl

-- The bound t lives in the parameter context, while body is in y :: params.
liftTerm : C.Term → C.Term
liftTerm (C.lit i) = C.lit i
liftTerm (C.var i) = C.var (suc i)
liftTerm (C.succ t) = C.succ (liftTerm t)
liftTerm (C.half t) = C.half (liftTerm t)
liftTerm (C.dbl t) = C.dbl (liftTerm t)
liftTerm (C.plus t u) = C.plus (liftTerm t) (liftTerm u)
liftTerm (C.times t u) = C.times (liftTerm t) (liftTerm u)

boundedBody : C.Term → C.Formula → C.Formula
boundedBody t body = C.conj (C.neg (C.lt (liftTerm t) (C.var 0))) body

-- Uniform in any family of symbolic input assignments, of arbitrary widths.
-- Each point produces a word and an ordinary proof of its arithmetic matrix.
arithmeticWitness : ∀ {D : Set} b (t : C.Term) (body : C.Formula)
  (params : D → List (List F)) →
  let r = λ x → compileMatrix b (boundedBody t body) (params x)
  in H.Proof (H.every D (λ x → H.NP (r x))) →
     (x : D) → Σ (Word b) (λ w → Der Empty (at (r x) w))
arithmeticWitness b t body params = H.witnessTheorem (λ x → compileMatrix b (boundedBody t body) (params x))

transport : ∀ {a b} → a ≡ b → Holds a → Holds b
transport refl h = h

witness-correct : ∀ b t body env σ (w : Word b) →
  Der Empty (at (compileMatrix b (boundedBody t body) env) w) →
  Holds (N.formNat (boundedBody t body) (wordValue σ w ∷ paramValues σ env))
witness-correct b t body env σ w d =
  transport (matrix-correct b (boundedBody t body) env σ w) (W.sound d σ (λ ()))

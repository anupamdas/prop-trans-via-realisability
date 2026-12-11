{-# OPTIONS --safe --without-K #-}
module PWSize where

open import PW
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true; false)

-- Certificates of polynomial bounds are first-class syntax. There is one
-- variable, the common unary bound on the values of all free variables.
data Poly : Set where
  K : Nat → Poly
  X : Poly
  plus times : Poly → Poly → Poly

value : Poly → Nat → Nat
value (K c) n = c
value X n = n
value (plus p q) n = value p n + value q n
value (times p q) n = value p n * value q n

compose : Poly → Poly → Poly
compose (K c) q = K c
compose X q = q
compose (plus u v) q = plus (compose u q) (compose v q)
compose (times u v) q = times (compose u q) (compose v q)

compose-correct : ∀ p q n → value (compose p q) n ≡ value p (value q n)
compose-correct (K c) q n = refl
compose-correct X q n = refl
compose-correct (plus u v) q n rewrite compose-correct u q n | compose-correct v q n = refl
compose-correct (times u v) q n rewrite compose-correct u q n | compose-correct v q n = refl

≤sum-right : ∀ n m → m ≤ n + m
≤sum-right zero m = ≤refl
≤sum-right (suc n) m = ≤step (≤sum-right n m)

≤sum-left : ∀ n m → n ≤ n + m
≤sum-left zero m = z≤
≤sum-left (suc n) m = s≤ (≤sum-left n m)

sum-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
sum-mono {b = b} {d = d} z≤ q = ≤trans q (≤sum-right b d)
sum-mono (s≤ p) q = s≤ (sum-mono p q)

prod-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
prod-mono z≤ q = z≤
prod-mono (s≤ p) q = sum-mono q (prod-mono p q)

plus-suc : ∀ a b → a + suc b ≡ suc (a + b)
plus-suc zero b = refl
plus-suc (suc a) b rewrite plus-suc a b = refl

term-majorant : Term → Poly
term-majorant (lit k) = K k
term-majorant (var i) = X
term-majorant (add s t) = plus (term-majorant s) (term-majorant t)
term-majorant (mul s t) = times (term-majorant s) (term-majorant t)

EnvBound : Env → Nat → Set
EnvBound ρ n = ∀ i → ρ i ≤ n

bound-term : ∀ t ρ n → EnvBound ρ n → evalT t ρ ≤ value (term-majorant t) n
bound-term (lit k) ρ n h = ≤refl
bound-term (var i) ρ n h = h i
bound-term (add s t) ρ n h = sum-mono (bound-term s ρ n h) (bound-term t ρ n h)
bound-term (mul s t) ρ n h = prod-mono (bound-term s ρ n h) (bound-term t ρ n h)

-- Count tree nodes, charging 1+i for p_i (even a unary encoding of its
-- subscript is paid for). Each connective costs one, also at empty arity.
mutual
  mass : Prop → Nat
  mass yesP = 1
  mass noP = 1
  mass (atomP i) = suc i
  mass (negP p) = suc (mass p)
  mass (andP p q) = suc (mass p + mass q)
  mass (orP p q) = suc (mass p + mass q)
  mass (impP p q) = suc (mass p + mass q)
  mass (allP ps) = suc (masses ps)
  mass (anyP ps) = suc (masses ps)

  masses : Props → Nat
  masses nilP = zero
  masses (consP p ps) = mass p + masses ps

quantifier-majorant : Poly → Poly → Poly
quantifier-majorant t a = plus (K 1) (times t (compose a (plus X t)))

majorant : Formula → Poly
majorant top = K 1
majorant bot = K 1
majorant (eq s t) = K 1
majorant (lt s t) = K 1
majorant (rel t) = plus (K 1) (term-majorant t)
majorant (neg a) = plus (K 1) (majorant a)
majorant (conj a b) = plus (K 1) (plus (majorant a) (majorant b))
majorant (disj a b) = plus (K 1) (plus (majorant a) (majorant b))
majorant (imp a b) = plus (K 1) (plus (majorant a) (majorant b))
majorant (allB t a) = quantifier-majorant (term-majorant t) (majorant a)
majorant (exB t a) = quantifier-majorant (term-majorant t) (majorant a)

bound-extended : ∀ {ρ i n t} → i ≤ t → EnvBound ρ n → EnvBound (extend i ρ) (n + t)
bound-extended {n = n} {t = t} hi h zero = ≤trans hi (≤sum-right n t)
bound-extended {n = n} {t = t} hi h (suc j) = ≤trans (h j) (≤sum-left n t)

advance : ∀ {j k m} → j + suc k ≤ m → suc j + k ≤ m
advance {j} {k} h rewrite plus-suc j k = h

bound-range : ∀ k j t f b → j + k ≤ t →
              (∀ i → i ≤ t → mass (f i) ≤ b) →
              masses (build k j f) ≤ k * b
bound-range zero j t f b room h = z≤
bound-range (suc k) j t f b room h =
  sum-mono (h j (≤trans (≤sum-left j (suc k)) room))
           (bound-range k (suc j) t f b (advance {j} {k} room) h)

mass-constant : ∀ b → mass (constant b) ≤ 1
mass-constant true = ≤refl
mass-constant false = ≤refl

quantifier-bound : ∀ t a ρ n → EnvBound ρ n →
  (∀ i → EnvBound (extend i ρ) (n + value (term-majorant t) n) →
         mass (translate a (extend i ρ)) ≤ value (majorant a) (n + value (term-majorant t) n)) →
  suc (masses (build (evalT t ρ) 0 (λ i → translate a (extend i ρ))))
    ≤ value (quantifier-majorant (term-majorant t) (majorant a)) n
quantifier-bound t a ρ n h ih
  rewrite compose-correct (majorant a) (plus X (term-majorant t)) n =
  s≤ (≤trans (bound-range m 0 cap f cost m≤cap (λ i hi → ih i (bound-extended hi h)))
             (prod-mono m≤cap (≤refl {cost})))
  where
  m = evalT t ρ
  cap = value (term-majorant t) n
  cost = value (majorant a) (n + cap)
  f = λ i → translate a (extend i ρ)
  m≤cap = bound-term t ρ n h

size-bound : ∀ a ρ n → EnvBound ρ n → mass (translate a ρ) ≤ value (majorant a) n
size-bound top ρ n h = ≤refl
size-bound bot ρ n h = ≤refl
size-bound (eq s t) ρ n h = mass-constant _
size-bound (lt s t) ρ n h = mass-constant _
size-bound (rel t) ρ n h = s≤ (bound-term t ρ n h)
size-bound (neg a) ρ n h = s≤ (size-bound a ρ n h)
size-bound (conj a b) ρ n h = s≤ (sum-mono (size-bound a ρ n h) (size-bound b ρ n h))
size-bound (disj a b) ρ n h = s≤ (sum-mono (size-bound a ρ n h) (size-bound b ρ n h))
size-bound (imp a b) ρ n h = s≤ (sum-mono (size-bound a ρ n h) (size-bound b ρ n h))
size-bound (allB t a) ρ n h = quantifier-bound t a ρ n h (λ i → size-bound a (extend i ρ) _)
size-bound (exB t a) ρ n h = quantifier-bound t a ρ n h (λ i → size-bound a (extend i ρ) _)

input-bound : ∀ n → EnvBound (input n) n
input-bound n zero = ≤refl
input-bound n (suc i) = z≤

run-size : ∀ a n → mass (run a n) ≤ value (majorant a) n
run-size a n = size-bound a (input n) n (input-bound n)

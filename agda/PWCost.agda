{-# OPTIONS --safe --without-K #-}
module PWCost where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_; _==_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import HilbertBounds using (assoc)
import PW as P
import PWSize as Z
import PWBridge as B
open P using (_≤_; ≤step; ≤refl; ≤trans; s≤; z≤)
open Z using (Poly; K; X; plus; times; value; sum-mono; prod-mono)

-- Unit charges: allocate/visit one syntax or list node, or inspect/copy one
-- unary digit. An environment is a de Bruijn stack, with a constant-time
-- free-input lookup at its foot. A gate can point at already built children.
-- The counter upper-bounds elementary operations under these conventions.
-- Reading/writing decimal text and the host's JS VM are outside this model.
record Timed (A : Set) : Set where
  constructor observed
  field output : A
        ticks : Nat
open Timed public

-- Builtin unary addition recurses on its left operand. Unary multiplication
-- recurses on the left operand and adds one copy of the right operand per
-- recursive call. The budget below charges the call and that whole addition.
applyTerm : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Timed Nat → Timed Nat → Timed Nat
applyTerm op cost a b = observed (op (output a) (output b))
  (suc (ticks a + (ticks b + cost (output a) (output b))))

term : P.Term → P.Env → Timed Nat
term (P.var i) ρ = observed (ρ i) (suc i)
term (P.lit n) ρ = observed n (suc n)
term (P.add s t) ρ = applyTerm _+_ (λ a _ → suc a) (term s ρ) (term t ρ)
term (P.mul s t) ρ = applyTerm _*_ (λ a b → suc a * suc (suc b)) (term s ρ) (term t ρ)

term-output : ∀ t ρ → output (term t ρ) ≡ P.evalT t ρ
term-output (P.var i) ρ = refl
term-output (P.lit n) ρ = refl
term-output (P.add s t) ρ rewrite term-output s ρ | term-output t ρ = refl
term-output (P.mul s t) ρ rewrite term-output s ρ | term-output t ρ = refl

one : Poly → Poly
one = plus (K 1)

termBudget : P.Term → Poly
termBudget (P.var i) = K (suc i)
termBudget (P.lit n) = K (suc n)
termBudget (P.add s t) = one (plus (termBudget s) (plus (termBudget t) (one (Z.term-majorant s))))
termBudget (P.mul s t) = one (plus (termBudget s) (plus (termBudget t)
  (times (one (Z.term-majorant s)) (one (one (Z.term-majorant t))))))

term-time : ∀ t ρ n → Z.EnvBound ρ n → ticks (term t ρ) ≤ value (termBudget t) n
term-time (P.var i) ρ n h = ≤refl
term-time (P.lit k) ρ n h = ≤refl
term-time (P.add s t) ρ n h rewrite term-output s ρ =
  s≤ (sum-mono (term-time s ρ n h) (sum-mono (term-time t ρ n h) (s≤ (Z.bound-term s ρ n h))))
term-time (P.mul s t) ρ n h rewrite term-output s ρ | term-output t ρ =
  s≤ (sum-mono (term-time s ρ n h) (sum-mono (term-time t ρ n h)
                    (prod-mono (s≤ (Z.bound-term s ρ n h)) (s≤ (s≤ (Z.bound-term t ρ n h))))))

-- Each comparison inspects at most one plus the number of digits in its
-- left operand: the paired unary recursion stops when either side is zero.
compareCost : (Nat → Nat → P.Prop) → Timed Nat → Timed Nat → Timed P.Prop
compareCost f a b = observed (f (output a) (output b)) (suc (ticks a + (ticks b + suc (output a))))

binary : (P.Prop → P.Prop → P.Prop) → Timed P.Prop → Timed P.Prop → Timed P.Prop
binary c a b = observed (c (output a) (output b)) (suc (ticks a + ticks b))

-- j and the predecessor of k can be passed on by pointer; incrementing a
-- unary de Bruijn assignment takes a successor cell. Three units per step
-- pay for the enumeration, the new environment cell, and the output spine.
prepend : Timed P.Prop → Timed P.Props → Timed P.Props
prepend first rest = observed (P.consP (output first) (output rest)) (3 + (ticks first + ticks rest))

enumerate : Nat → Nat → (Nat → Timed P.Prop) → Timed P.Props
enumerate zero j f = observed P.nilP 1
enumerate (suc k) j f = prepend (f j) (enumerate k (suc j) f)

gateResult : (P.Props → P.Prop) → Nat → Timed P.Props → Timed P.Prop
gateResult gate term-cost parts = observed (gate (output parts)) (suc (term-cost + ticks parts))

quantify : (P.Props → P.Prop) → Timed Nat → (Nat → Timed P.Prop) → Timed P.Prop
quantify gate t f = gateResult gate (ticks t) (enumerate (output t) zero f)

oracleAtom : Timed Nat → Timed P.Prop
oracleAtom i = observed (P.atomP (output i)) (suc (ticks i + output i))

negate : Timed P.Prop → Timed P.Prop
negate p = observed (P.negP (output p)) (suc (ticks p))

compile : P.Formula → P.Env → Timed P.Prop
compile P.top ρ = observed P.yesP 1
compile P.bot ρ = observed P.noP 1
compile (P.rel t) ρ = oracleAtom (term t ρ)
compile (P.eq t u) ρ = compareCost (λ i j → P.constant (i == j)) (term t ρ) (term u ρ)
compile (P.lt t u) ρ = compareCost (λ i j → P.constant (i < j)) (term t ρ) (term u ρ)
compile (P.neg a) ρ = negate (compile a ρ)
compile (P.conj a b) ρ = binary P.andP (compile a ρ) (compile b ρ)
compile (P.disj a b) ρ = binary P.orP (compile a ρ) (compile b ρ)
compile (P.imp a b) ρ = binary P.impP (compile a ρ) (compile b ρ)
compile (P.allB t a) ρ = quantify P.allP (term t ρ) (λ j → compile a (P.extend j ρ))
compile (P.exB t a) ρ = quantify P.anyP (term t ρ) (λ j → compile a (P.extend j ρ))

enum-output : ∀ k j f g → (∀ i → output (f i) ≡ g i) → output (enumerate k j f) ≡ P.build k j g
enum-output zero j f g h = refl
enum-output (suc k) j f g h rewrite h j | enum-output k (suc j) f g h = refl

projection : ∀ a ρ → output (compile a ρ) ≡ P.translate a ρ
projection P.top ρ = refl
projection P.bot ρ = refl
projection (P.rel t) ρ rewrite term-output t ρ = refl
projection (P.eq s t) ρ rewrite term-output s ρ | term-output t ρ = refl
projection (P.lt s t) ρ rewrite term-output s ρ | term-output t ρ = refl
projection (P.neg a) ρ rewrite projection a ρ = refl
projection (P.imp a b) ρ rewrite projection a ρ | projection b ρ = refl
projection (P.conj a b) ρ rewrite projection a ρ | projection b ρ = refl
projection (P.disj a b) ρ rewrite projection a ρ | projection b ρ = refl
projection (P.allB t a) ρ rewrite term-output t ρ = B.cong P.allP
  (enum-output (P.evalT t ρ) 0 (λ i → compile a (P.extend i ρ)) _ (λ i → projection a (P.extend i ρ)))
projection (P.exB t a) ρ rewrite term-output t ρ = B.cong P.anyP
  (enum-output (P.evalT t ρ) 0 (λ i → compile a (P.extend i ρ)) _ (λ i → projection a (P.extend i ρ)))

comparisons : P.Term → P.Term → Poly
comparisons s t = one (plus (termBudget s) (plus (termBudget t) (one (Z.term-majorant s))))

quantBudget : P.Term → Poly → Poly
quantBudget t p =
  let range = Z.term-majorant t
      local = Z.compose p (plus X range)
  in one (plus (termBudget t) (plus (times range (plus (K 3) local)) (K 1)))

budget : P.Formula → Poly
budget P.top = K 1
budget P.bot = K 1
budget (P.rel t) = one (plus (termBudget t) (Z.term-majorant t))
budget (P.eq s t) = comparisons s t
budget (P.lt s t) = comparisons s t
budget (P.neg a) = one (budget a)
budget (P.conj a b) = one (plus (budget a) (budget b))
budget (P.disj a b) = one (plus (budget a) (budget b))
budget (P.imp a b) = one (plus (budget a) (budget b))
budget (P.allB t a) = quantBudget t (budget a)
budget (P.exB t a) = quantBudget t (budget a)

-- A single uniform budget for all children pays for the entire flat gate.
enum-time : ∀ k j cap f cost → j + k ≤ cap → (∀ i → i ≤ cap → ticks (f i) ≤ cost) →
  ticks (enumerate k j f) ≤ k * (3 + cost) + 1
enum-time zero j cap f d room h = ≤refl
enum-time (suc k) j cap f d room h rewrite assoc d (k * (3 + d)) 1 =
  s≤ (s≤ (s≤ (sum-mono (h j (≤trans (Z.≤sum-left j (suc k)) room))
              (enum-time k (suc j) cap f d (Z.advance {j} {k} room) h))))

quant-time : ∀ gate t a ρ n → Z.EnvBound ρ n →
  (∀ i → Z.EnvBound (P.extend i ρ) (n + value (Z.term-majorant t) n) →
    ticks (compile a (P.extend i ρ)) ≤ value (budget a) (n + value (Z.term-majorant t) n)) →
  ticks (quantify gate (term t ρ) (λ i → compile a (P.extend i ρ))) ≤ value (quantBudget t (budget a)) n
quant-time gate t a ρ n h ih rewrite term-output t ρ | Z.compose-correct (budget a) (plus X (Z.term-majorant t)) n =
  s≤ (sum-mono (term-time t ρ n h)
      (≤trans (enum-time (P.evalT t ρ) 0 cap (λ i → compile a (P.extend i ρ)) d upper
                 (λ i fi → ih i (Z.bound-extended fi h)))
              (sum-mono (prod-mono upper (≤refl {3 + d})) (≤refl {1}))))
  where
  cap = value (Z.term-majorant t) n
  d = value (budget a) (n + cap)
  upper = Z.bound-term t ρ n h

time-bound : ∀ a ρ n → Z.EnvBound ρ n → ticks (compile a ρ) ≤ value (budget a) n
time-bound P.top ρ n h = ≤refl
time-bound P.bot ρ n h = ≤refl
time-bound (P.rel t) ρ n h rewrite term-output t ρ =
  s≤ (sum-mono (term-time t ρ n h) (Z.bound-term t ρ n h))
time-bound (P.eq s t) ρ n h rewrite term-output s ρ =
  s≤ (sum-mono (term-time s ρ n h) (sum-mono (term-time t ρ n h) (s≤ (Z.bound-term s ρ n h))))
time-bound (P.lt s t) ρ n h rewrite term-output s ρ =
  s≤ (sum-mono (term-time s ρ n h) (sum-mono (term-time t ρ n h) (s≤ (Z.bound-term s ρ n h))))
time-bound (P.neg a) ρ n h = s≤ (time-bound a ρ n h)
time-bound (P.conj a b) ρ n h = s≤ (sum-mono (time-bound a ρ n h) (time-bound b ρ n h))
time-bound (P.disj a b) ρ n h = s≤ (sum-mono (time-bound a ρ n h) (time-bound b ρ n h))
time-bound (P.imp a b) ρ n h = s≤ (sum-mono (time-bound a ρ n h) (time-bound b ρ n h))
time-bound (P.allB t a) ρ n h = quant-time P.allP t a ρ n h (λ i → time-bound a (P.extend i ρ) _)
time-bound (P.exB t a) ρ n h = quant-time P.anyP t a ρ n h (λ i → time-bound a (P.extend i ρ) _)

run-output : ∀ a n → output (compile a (P.input n)) ≡ P.run a n
run-output a n = projection a (P.input n)

run-time : ∀ a n → ticks (compile a (P.input n)) ≤ value (budget a) n
run-time a n = time-bound a (P.input n) n (Z.input-bound n)

{-# OPTIONS --safe --without-K #-}
module PWUniformNumeric where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_; _==_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
import NumericSyntax as N
import Hilbert as H
import HilbertBounds as D
import HilbertSound as HS
import PW as P
import PWBridge as B
import PWSize as Z
import PWUniform as U
import PWUniformBounded as Q
import PWEncoding as E
open U using (U; Family; NumericEnv; Envs; World; Index)
open U.Family
open U.Polynomial
open P using (_≤_; ≤refl; ≤step; ≤trans; z≤; s≤)

-- Reusing one fixed closed proof at every index has constant cost.
height : ∀ {Γ p} → Γ H.⊢ p → Nat
height {p = p} (H.hyp _) = P.depth p
height {p = p} (H.ax _) = P.depth p
height (H.mp f a) = P.max (height f) (height a)

fit : ∀ {Γ p} (d : Γ H.⊢ p) → D.Fits (height d) d
fit (H.hyp _) = D.H ≤refl
fit (H.ax _) = D.A ≤refl
fit (H.mp f a) = D.M (D.fit-mono (P.max-left (height f) (height a)) (fit f))
                      (D.fit-mono (P.max-right (height f) (height a)) (fit a))

largest : ∀ {Γ p} → Γ H.⊢ p → Nat
largest {p = p} (H.hyp _) = Z.mass p
largest {p = p} (H.ax _) = Z.mass p
largest (H.mp f a) = P.max (largest f) (largest a)

all-labels : ∀ {Γ p} (d : Γ H.⊢ p) → E.Labels (largest d) d
all-labels (H.hyp {p = p} _) = E.hypL (E.narrow-from-mass p ≤refl)
all-labels (H.ax {p = p} _) = E.ax (E.narrow-from-mass p ≤refl)
all-labels (H.mp f a) = E.mp (E.labels-mono (P.max-left _ _) (all-labels f))
                              (E.labels-mono (P.max-right _ _) (all-labels a))

emptyTo : ∀ {Γ : List P.Prop} → [] H.⊆ Γ
emptyTo ()

fixed : ∀ {p} Γ → [] H.⊢ p → Family Γ (λ _ → p)
fixed Γ d = U.family out (U.by (Z.K (D.lines d)) cost)
  (height d) (λ _ → D.weaken-depth emptyTo (fit d))
  (Z.K (largest d)) (λ _ → E.weaken-labels emptyTo (all-labels d))
  where
  -- Weaken the closed proof directly. There is no hypothesis index to
  -- transport; this formulation also avoids evaluating an absurd function
  -- at a family index in a strict extracted runtime.
  out = λ s → H.weaken {Δ = Γ s} emptyTo d
  cost : ∀ s → D.lines (out s) ≤ D.lines d
  cost s rewrite D.weaken-lines {Δ = Γ s} emptyTo d = ≤refl

truthF : ∀ {p : U.Proposition} Γ → (∀ s → p s ≡ P.yesP) → Family Γ p
truthF Γ eq = U.retag (λ s → B.sym (eq s)) (fixed Γ (H.ax H.truth))

valid : ∀ a → N.Numeric (B.bounded a) → ∀ ρ → P.evalP (P.translate a ρ) (λ _ → false) ≡ true
valid a rule e = HS.tautology (H.readback (H.bounded a e) (N.numeric-sound rule e)) (λ _ → false)

from-true : ∀ b → P.evalP (P.constant b) (λ _ → false) ≡ true → P.constant b ≡ P.yesP
from-true true p = refl

constant-rule : (a : P.Formula) → N.Numeric (B.bounded a) → (f : P.Env → Bool) →
  (∀ ρ → P.translate a ρ ≡ P.constant (f ρ)) → ∀ e Γ → U (B.bounded a) e Γ
constant-rule a rule f law e Γ = truthF Γ (λ s →
  Q.concatEq (law (e s)) (from-true (f (e s)) (Q.concatEq
    (B.cong (λ v → P.evalP v (λ _ → false)) (B.sym (law (e s)))) (valid a rule (e s)))))

reflexive : (f : Index → Bool) (Γ : World) → Family Γ (λ s → H._⇒_ (P.constant (f s)) (P.constant (f s)))
reflexive f Γ = U.family (λ s → H.identity) (U.by (Z.K 5) (λ _ → ≤refl))
  4 (λ s → D.identity-depth (P.constant-depth (f s))) (Z.K 0) (λ s → E.id-labels (atomic (f s)))
  where
  atomic : ∀ b → E.Narrow 0 (P.constant b)
  atomic true = E.T
  atomic false = E.F

x = P.var 0
y = P.var 1
left = P.eq x (P.lit 0)
body = P.eq (B.successor x) y
right = P.exB x body

previous : Nat → Nat
previous zero = 0
previous (suc n) = n

previous≤ : ∀ n → previous n ≤ n
previous≤ zero = ≤refl
previous≤ (suc n) = ≤step ≤refl

nextIndex : ∀ n → (n < suc n) ≡ true
nextIndex zero = refl
nextIndex (suc n) = nextIndex n

module Positive (v : Index → Nat) (pv : U.Polynomial v) (Γ : World) where
  e = λ s → P.input (suc (v s))
  eb : NumericEnv e
  eb = U.bounded-by (Z.plus (Z.K 1) (expression pv)) (λ s i →
    ≤trans (Z.input-bound (suc (v s)) i) (s≤ (bounds pv s)))
  witness : U (B.notF (B.asGuard x (P.neg body))) e Γ
  witness r {Δ} h allNot = negateIt U.id (λ _ → H.same) positive
    where
    u = λ s → v (U.Map.act r s)
    es = U.atIndex e r
    ed = U.bind u es
    gate = λ s → P.translate body (ed s)
    guardTrue : ∀ s → P.translate (Q.guard x) (ed s) ≡ P.yesP
    guardTrue s rewrite nextIndex (u s) = refl
    testTrue : ∀ s → gate s ≡ P.yesP
    testTrue s rewrite B.reflexive-eq (u s) = refl
    positive = truthF Δ testTrue
    negative = allNot U.id (λ _ → H.same) u (U.pull pv r) U.id (λ _ → H.same) (truthF Δ guardTrue)
    env′ = U.env-bind (U.pull pv r) (U.env-pull eb r)
    negateIt = B.Both.forward (Q.spellingU (B.not-form body) ed Δ env′) negative
  rightProof : U (B.bounded right) e Γ
  rightProof = B.Both.backward (Q.spellingU (B.ex-form x body) e Γ eb) witness

  result : U (B.bounded N.predecessor) e Γ
  result = B.Both.backward (Q.spellingU (B.or-form left right) e Γ eb)
           (λ r {Δ} h _ → U.weakenFamily r h rightProof)

select : ∀ {Γ} (n : Nat) → [] H.⊢ P.translate N.predecessor (P.input 0) →
  Γ H.⊢ P.translate N.predecessor (P.input (suc (previous n))) →
  Γ H.⊢ P.translate N.predecessor (P.input n)
select zero p q = H.weaken (λ ()) p
select (suc n) p q = q

predecessorU : ∀ e Γ → NumericEnv e → U (B.bounded N.predecessor) e Γ
predecessorU e Γ env = U.family output (U.by budget size) ceiling′ covered width′ cap
  where
  n = λ s → e s 0
  v = λ s → previous (n s)
  pv = U.by (U.NumericEnv.poly env) (λ s → ≤trans (previous≤ (n s)) (U.NumericEnv.bounded env s 0))
  above = Positive.result v pv Γ
  base = H.readback (H.bounded N.predecessor (P.input 0)) (N.numeric-sound N.pred (P.input 0) {[]})
  ceiling′ = P.max (height base) (ceiling above)
  budget = Z.plus (Z.K (D.lines base)) (expression (lines above))
  output = λ s → select (n s) base (proof above s)
  shape : ∀ {Γ k} (i : Nat) (q : Γ H.⊢ P.translate N.predecessor (P.input (suc (previous i)))) →
    D.Fits k q → D.Fits (P.max (height base) k) (select i base q)
  shape {k = k} zero q h = D.fit-mono (P.max-left (height base) k) (D.weaken-depth (λ ()) (fit base))
  shape (suc i) q h = D.fit-mono (P.max-right _ _) h
  covered = λ s → shape (n s) (proof above s) (fits above s)
  costs : ∀ {Γ m} (i : Nat) (q : Γ H.⊢ P.translate N.predecessor (P.input (suc (previous i)))) →
    D.lines q ≤ m → D.lines (select i base q) ≤ D.lines base Agda.Builtin.Nat.+ m
  costs {Γ} {m} zero q h rewrite D.weaken-lines {Δ = Γ} (λ ()) base = Z.≤sum-left (D.lines base) _
  costs (suc i) q h = ≤trans h (Z.≤sum-right (D.lines base) _)
  size = λ s → costs (n s) (proof above s) (bounds (lines above) s)
  width′ = Z.plus (Z.K (largest base)) (width above)
  shape-width : ∀ {Γ k} (i : Nat) (q : Γ H.⊢ P.translate N.predecessor (P.input (suc (previous i)))) →
    E.Labels k q → E.Labels (largest base Agda.Builtin.Nat.+ k) (select i base q)
  shape-width {k = k} zero q h = E.labels-mono (Z.≤sum-left (largest base) k)
    (E.weaken-labels (λ ()) (all-labels base))
  shape-width {k = k} (suc i) q h = E.labels-mono (Z.≤sum-right (largest base) k) h
  cap = λ s → shape-width (n s) (proof above s) (labels above s)


below-zero : ∀ i → (i < zero) ≡ false
below-zero zero = refl
below-zero (suc _) = refl

numeric : ∀ {a} → N.Numeric a → ∀ e Γ → NumericEnv e → U a e Γ
numeric (N.nonzero t) e Γ h = fixed Γ (H.mp (H.ax H.ni) H.identity)
numeric (N.injective s t) e Γ h = reflexive (λ z → P.evalT s (e z) == P.evalT t (e z)) Γ
numeric N.pred e Γ h = predecessorU e Γ h
numeric (N.add-zero t) e Γ h = constant-rule _ (N.add-zero t) _ (λ ρ → refl) e Γ
numeric (N.add-succ s t) e Γ h = constant-rule _ (N.add-succ s t) _ (λ ρ → refl) e Γ
numeric (N.mul-zero t) e Γ h = constant-rule _ (N.mul-zero t) _ (λ ρ → refl) e Γ
numeric (N.mul-succ s t) e Γ h = constant-rule _ (N.mul-succ s t) _ (λ ρ → refl) e Γ
numeric (N.below-zero t) e Γ h = U.retag (λ z → B.sym (B.cong (λ q → P.negP (P.constant q)) (below-zero (P.evalT t (e z))))) (fixed Γ (H.mp (H.ax H.ni) H.identity))
numeric (N.zero-below-succ t) e Γ h = fixed Γ (H.ax H.truth)
numeric (N.lt-succ-elim s t) e Γ h = reflexive (λ z → P.evalT s (e z) < P.evalT t (e z)) Γ
numeric (N.lt-succ-intro s t) e Γ h = reflexive (λ z → P.evalT s (e z) < P.evalT t (e z)) Γ

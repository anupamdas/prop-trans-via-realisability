{-# OPTIONS --safe --without-K #-}
module PWUniform where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
import Hilbert as H
import HilbertBounds as HB
import PW as P
import PWSize as Z
import PWBridge as B
import PWEncoding as E
open P using (_≤_; ≤refl; z≤; s≤; ≤trans; max; ≤step)
open Z using (Poly; K; X; value; plus; times)

-- A single family index can hold the parameters of a proof construction
-- followed by arbitrarily many local indices. New local indices are pushed
-- at the head; the norm pays for both each list cell and its unary value.
Index = List Nat
norm : Index → Nat
norm [] = 0
norm (i ∷ s) = suc (i + norm s)

record Polynomial (f : Index → Nat) : Set where
  constructor by
  field expression : Poly
        bounds : ∀ s → f s ≤ value expression (norm s)
open Polynomial

poly-mono : ∀ p {x y} → x ≤ y → value p x ≤ value p y
poly-mono (K c) h = ≤refl
poly-mono X h = h
poly-mono (plus p q) h = Z.sum-mono (poly-mono p h) (poly-mono q h)
poly-mono (times p q) h = Z.prod-mono (poly-mono p h) (poly-mono q h)

record Map : Set where
  constructor map
  field act : Index → Index
        feasible : Polynomial (λ s → norm (act s))
open Map

pull : ∀ {f} → Polynomial f → (r : Map) → Polynomial (λ s → f (act r s))
pull {f = target} (by p h) (map f (by q k)) = by (Z.compose p q) cast
  where
  cast : ∀ s → target (f s) ≤ value (Z.compose p q) (norm s)
  cast s rewrite Z.compose-correct p q (norm s) = ≤trans (h (f s)) (poly-mono p (k s))

id : Map
id = map (λ s → s) (by X (λ _ → ≤refl))

infixl 25 _∘_
_∘_ : Map → Map → Map
r ∘ s = map (λ i → act r (act s i)) (pull (feasible r) s)

World = Index → List P.Prop
Proposition = Index → P.Prop

Envs = Index → P.Env

atIndex : Envs → Map → Envs
atIndex env r s = env (act r s)

bind : (Index → Nat) → Envs → Envs
bind v env s = P.extend (v s) (env s)

record NumericEnv (env : Envs) : Set where
  constructor bounded-by
  field poly : Poly
        bounded : ∀ s → Z.EnvBound (env s) (value poly (norm s))
open NumericEnv

env-pull : ∀ {env} → NumericEnv env → (r : Map) → NumericEnv (atIndex env r)
env-pull (bounded-by p h) (map f (by q bound)) = bounded-by (Z.compose p q) result
  where
  result : ∀ s n → _
  result s n = coerce (Z.compose-correct p q (norm s))
    (≤trans (h (f s) n) (poly-mono p (bound s)))
    where
    coerce : ∀ {a b c} → b ≡ c → a ≤ c → a ≤ b
    coerce refl u = u

env-bind : ∀ {env v} → Polynomial v → NumericEnv env → NumericEnv (bind v env)
env-bind {env} {v} (by pv vh) (bounded-by pe eh) =
  bounded-by (plus pe pv) (λ s → Z.bound-extended (vh s) (eh s))

term-feasible : ∀ t env → NumericEnv env → Polynomial (λ s → P.evalT t (env s))
term-feasible t env (bounded-by p h) = by (Z.compose (Z.term-majorant t) p) result
  where
  result : ∀ s → P.evalT t (env s) ≤ value (Z.compose (Z.term-majorant t) p) (norm s)
  result s rewrite Z.compose-correct (Z.term-majorant t) p (norm s) = Z.bound-term t (env s) _ (h s)

mass-feasible : ∀ b env → NumericEnv env → Polynomial (λ s → Z.mass (P.translate b (env s)))
mass-feasible b env (bounded-by p h) = by (Z.compose (Z.majorant b) p) result
  where
  result : ∀ s → Z.mass (P.translate b (env s)) ≤ value (Z.compose (Z.majorant b) p) (norm s)
  result s rewrite Z.compose-correct (Z.majorant b) p (norm s) = Z.size-bound b (env s) _ (h s)

record Small (p : Proposition) : Set where
  constructor small
  field cap : Poly
        narrow : ∀ s → E.Narrow (value cap (norm s)) (p s)
open Small

small-formula : ∀ b env → NumericEnv env → Small (λ s → P.translate b (env s))
small-formula b env h with mass-feasible b env h
... | by poly bound = small poly (λ s → E.narrow-from-mass (P.translate b (env s)) (bound s))

small-true : Small (λ _ → P.yesP)
small-true = small (K 0) (λ _ → E.T)
small-false : Small (λ _ → P.noP)
small-false = small (K 0) (λ _ → E.F)
small-imp : ∀ {p q} → Small p → Small q → Small (λ s → p s H.⇒ q s)
small-imp (small p hp) (small q hq) = small (plus p q) (λ s → E.I
  (E.narrow-mono (Z.≤sum-left (value p (norm s)) (value q (norm s))) (hp s))
  (E.narrow-mono (Z.≤sum-right (value p (norm s)) (value q (norm s))) (hq s)))
small-neg : ∀ {p} → Small p → Small (λ s → H.notP (p s))
small-neg p = small-imp p small-false

record Family (Γ : World) (p : Proposition) : Set where
  constructor family
  field
    proof : ∀ s → Γ s H.⊢ p s
    lines : Polynomial (λ s → HB.lines (proof s))
    ceiling : Nat
    fits : ∀ s → HB.Fits ceiling (proof s)
    width : Poly
    labels : ∀ s → E.Labels (value width (norm s)) (proof s)
open Family

Extension : World → Map → World → Set
Extension Γ r Δ = ∀ s → Γ (act r s) H.⊆ Δ s

identityExtension : ∀ {Γ} → Extension Γ id Γ
identityExtension s = H.same

join : ∀ {Γ Δ Θ} {r k} → Extension Γ r Δ → Extension Δ k Θ → Extension Γ (r ∘ k) Θ
join {k = k} i j s = i (act k s) H.then j s

weakenFamily : ∀ {p Γ Δ} (r : Map) → Extension Γ r Δ → Family Γ p → Family Δ (λ s → p (act r s))
weakenFamily {p} r i (family d h u ud w wd) = family
  (λ s → H.weaken (i s) (d (act r s)))
  (by (expression bound) (λ s → count s))
  u (λ s → HB.weaken-depth (i s) (ud (act r s)))
  (Z.compose w (expression (feasible r))) wide
  where
  wide : ∀ s → E.Labels (value (Z.compose w (expression (feasible r))) (norm s)) (H.weaken (i s) (d (act r s)))
  wide s rewrite Z.compose-correct w (expression (feasible r)) (norm s) =
    E.weaken-labels (i s) (E.labels-mono (poly-mono w (bounds (feasible r) s)) (wd (act r s)))
  bound = pull h r
  count : ∀ s → HB.lines (H.weaken (i s) (d (act r s))) ≤ value (expression bound) (norm s)
  count s rewrite HB.weaken-lines (i s) (d (act r s)) = bounds bound s

cut : ∀ {p q Γ} → Family Γ (λ s → p s H.⇒ q s) → Family Γ p → Family Γ q
cut (family d (by pd hd) u ud dw dwide) (family e (by pe he) v ve ew ewide) = family
  (λ s → H.mp (d s) (e s))
  (by (plus (K 1) (plus pd pe)) (λ s → s≤ (Z.sum-mono (hd s) (he s))))
  (max u v) (λ s → HB.M (HB.fit-mono (P.max-left u v) (ud s)) (HB.fit-mono (P.max-right u v) (ve s)))
  (plus dw ew) (λ s → E.mp (E.labels-mono (Z.≤sum-left (value dw (norm s)) (value ew (norm s))) (dwide s))
                           (E.labels-mono (Z.≤sum-right (value dw (norm s)) (value ew (norm s))) (ewide s)))

assumption : ∀ {p : Proposition} {Γ : World} d → (∀ s → P.depth (p s) ≤ d) → Small p → Family (λ s → p s ∷ Γ s) p
assumption d h (small w k) = family (λ s → H.hyp H.here) (by (K 1) (λ s → ≤refl)) d (λ s → HB.H (h s)) w (λ s → E.hypL (k s))

axiom : ∀ {p : Proposition} {Γ : World} d → (∀ s → H.Ax (p s)) → (∀ s → P.depth (p s) ≤ d) → Small p → Family Γ p
axiom d ax h (small w k) = family (λ s → H.ax (ax s)) (by (K 1) (λ s → ≤refl)) d (λ s → HB.A (h s)) w (λ s → E.ax (k s))

-- Five is expressed by repeated addition in HilbertBounds; use the same
-- recurrence to rewrite it to a polynomial in the incoming line count.
five-times : ∀ n → HB.five n ≡ n * 5
five-times zero = refl
five-times (suc n) rewrite five-times n = refl

discharge : ∀ {Γ : World} {p q : Proposition} h → (∀ s → P.depth (p s) ≤ h) → Small p → Family (λ s → p s ∷ Γ s) q →
  Family Γ (λ s → p s H.⇒ q s)
discharge {p = p} h ph (small a ah) (family d (by poly bound) u ud w wd) = family
  (λ s → H.deduct (d s))
  (by (times poly (K 5)) line-bound)
  (4 + max h u) (λ s → HB.deduction-depth (d s) (≤trans (ph s) (P.max-left h u))
                       (HB.fit-mono (P.max-right h u) (ud s)))
  (plus a w) (λ s → E.deduct-labels (E.narrow-mono (Z.≤sum-left (value a (norm s)) (value w (norm s))) (ah s))
                                     (E.labels-mono (Z.≤sum-right (value a (norm s)) (value w (norm s))) (wd s)))
  where
  line-bound : ∀ s → HB.lines (H.deduct (d s)) ≤ value poly (norm s) * 5
  line-bound s with HB.deduction-lines (d s)
  ... | bound′ rewrite five-times (HB.lines (d s)) = ≤trans bound′ (Z.prod-mono (bound s) (≤refl {5}))

-- Resource-indexed logical relation. A bounded leaf receives an actual
-- proof family. Arrows and universals must work after EVERY polynomially
-- bounded reindexing and every enlargement of the target hypotheses.
U : B.First → Envs → World → Set
U (B.bounded b) env Γ = Family Γ (λ s → P.translate b (env s))
U (B.arr a b) env Γ = ∀ r {Δ} → Extension Γ r Δ → U a (atIndex env r) Δ → U b (atIndex env r) Δ
U (B.all a) env Γ = ∀ r {Δ} → Extension Γ r Δ → (v : Index → Nat) → Polynomial v →
                    U a (bind v (atIndex env r)) Δ

future : ∀ a env Γ Δ r → Extension Γ r Δ → U a env Γ → U a (atIndex env r) Δ
future (B.bounded a) env Γ Δ r h d = weakenFamily r h d
future (B.arr a b) env Γ Δ r h d k j arg = d (r ∘ k) (λ s → h (act k s) H.then j s) arg
future (B.all a) env Γ Δ r h d k j v bound = d (r ∘ k) (λ s → h (act k s) H.then j s) v bound

atom-stable : ∀ b env Γ → NumericEnv env → U (B.notF (B.notF (B.bounded b))) env Γ → U (B.bounded b) env Γ
atom-stable b env Γ envBound nn =
  cut (axiom {p = λ s → H.notP (H.notP (p s)) H.⇒ p s} (3 + rank)
         (λ _ → H.DNE) (λ s → HB.arr-depth {p = H.notP (np s)} {q = p s} (nnd s) (≤step (≤step (pd s)))) (small-imp (small-neg (small-neg wp)) wp))
      (discharge {p = np} (suc rank) nd (small-neg wp) refutation)
  where
  wp = small-formula b env envBound
  rank = P.rank b
  p = λ s → P.translate b (env s)
  np = λ s → H.notP (p s)
  pd = λ s → P.depth-bound b (env s)
  nd : ∀ s → P.depth (np s) ≤ suc rank
  nd s = HB.arr-depth {p = p s} {q = P.noP} (pd s) z≤
  nnd : ∀ s → P.depth (H.notP (np s)) ≤ suc (suc rank)
  nnd s = HB.arr-depth {p = np s} {q = P.noP} (nd s) z≤
  negativeHyp = assumption {p = np} {Γ = Γ} (suc rank) nd (small-neg wp)
  refutation : Family (λ s → np s ∷ Γ s) (λ _ → P.noP)
  refutation = nn id (λ _ → H.there) (λ k i d → cut (weakenFamily k i negativeHyp) d)

stable : ∀ a env Γ → NumericEnv env → U (B.notF (B.notF a)) env Γ → U a env Γ
stable (B.bounded b) = atom-stable b
stable (B.arr a b) env Γ envBound nn r {Δ} i x = stable b (atIndex env r) Δ (env-pull envBound r)
  (λ k {Θ} j refute → nn (r ∘ k) (λ s → i (act k s) H.then j s)
      (λ l {Ω} h f → refute l h
        (f id (λ _ → H.same)
            (future a (atIndex env r) Δ Ω (k ∘ l) (λ s → j (act l s) H.then h s) x))))
stable (B.all a) env Γ envBound nn r {Δ} i v pv = stable a (bind v (atIndex env r)) Δ (env-bind pv (env-pull envBound r))
  (λ k j refute → nn (r ∘ k) (λ s → i (act k s) H.then j s)
    (λ l h f → refute l h (f id (λ _ → H.same) (λ s → v (act k (act l s))) (pull pv (k ∘ l)))))

K-preserves : ∀ a b env Γ → U (B.arr a (B.arr b a)) env Γ
K-preserves a b env Γ r {Δ} i x k {Θ} j y = future a (atIndex env r) Δ Θ k j x

S-preserves : ∀ a b c env Γ → U (B.arr (B.arr a (B.arr b c)) (B.arr (B.arr a b) (B.arr a c))) env Γ
S-preserves a b c env Γ r i f k j g l h x =
  f (k ∘ l) (λ s → j (act l s) H.then h s) x id (λ _ → H.same) (g l h x)

DNE-preserves : ∀ a env Γ → NumericEnv env → U (B.arr (B.notF (B.notF a)) a) env Γ
DNE-preserves a env Γ h r {Δ} i nn = stable a (atIndex env r) Δ (env-pull h r) nn

retag : ∀ {p q Γ} → (∀ s → p s ≡ q s) → Family Γ p → Family Γ q
retag {p} {q} {Γ} e (family d (by poly h) u ud w wd) =
  family (λ s → B.transport (e s) (d s)) (by poly lines′) u fits′ w (λ s → moved-width (e s) (d s) (wd s))
  where
  moved-width : ∀ {p q Γ w} (e : p ≡ q) (d : Γ H.⊢ p) → E.Labels w d → E.Labels w (B.transport e d)
  moved-width refl d h = h
  moved-lines : ∀ {p q Γ} (e : p ≡ q) (d : Γ H.⊢ p) → HB.lines (B.transport e d) ≡ HB.lines d
  moved-lines refl d = refl
  moved-fits : ∀ {p q Γ} (e : p ≡ q) (d : Γ H.⊢ p) → HB.Fits u d → HB.Fits u (B.transport e d)
  moved-fits refl d h = h
  lines′ : ∀ s → HB.lines (B.transport (e s) (d s)) ≤ value poly (norm s)
  lines′ s rewrite moved-lines (e s) (d s) = h s
  fits′ = λ s → moved-fits (e s) (d s) (ud s)

head : Index → Nat
head [] = 0
head (i ∷ s) = i

drop : Index → Index
drop [] = []
drop (i ∷ s) = s

head-fits : ∀ s → head s ≤ norm s
head-fits [] = z≤
head-fits (i ∷ s) = ≤step (Z.≤sum-left i (norm s))

drop-fits : ∀ s → norm (drop s) ≤ norm s
drop-fits [] = z≤
drop-fits (i ∷ s) = ≤step (Z.≤sum-right i (norm s))

tailMap = map drop (by X drop-fits)
head-bound = by X head-fits

-- The bound for a step is polynomial in the AUGMENTED index (i,s).
-- This premise lets the step be built under its own assumption, without
-- ever passing it the growing proof. It is discharged by U-induction below.
chainFamily : ∀ (Γ : World) (p : Nat → Index → P.Prop) n → Polynomial n →
  Family Γ (p 0) →
  Family (λ z → Γ (drop z)) (λ z → p (head z) (drop z) H.⇒ p (suc (head z)) (drop z)) →
  Family Γ (λ s → p (n s) s)
chainFamily Γ p n (by np nv) base steps = family output (by total size) d fit width′ wide
  where
  ps = expression (lines steps)
  pb = expression (lines base)
  input-cost = plus (K 1) (plus np X)
  budget = Z.compose ps input-cost
  total = plus (times np (plus (K 1) budget)) pb
  d = max (ceiling base) (ceiling steps)
  each : ∀ s i → Γ s H.⊢ (p i s H.⇒ p (suc i) s)
  each s i = proof steps (i ∷ s)
  output = λ s → H.chain (λ i → p i s) (proof base s) (each s) (n s)
  step-size : ∀ s i → suc i ≤ n s → HB.lines (each s i) ≤ value budget (norm s)
  step-size s i h rewrite Z.compose-correct ps input-cost (norm s) =
    ≤trans (bounds (lines steps) (i ∷ s))
      (poly-mono ps (s≤ (Z.sum-mono (≤trans (≤step ≤refl) (≤trans h (nv s))) (≤refl {norm s}))))
  step-width = Z.compose (width steps) input-cost
  width′ = plus step-width (width base)
  cap-step : ∀ s i → suc i ≤ n s → E.Labels (value step-width (norm s)) (each s i)
  cap-step s i h rewrite Z.compose-correct (width steps) input-cost (norm s) =
    E.labels-mono (poly-mono (width steps) (s≤ (Z.sum-mono (≤trans (≤step ≤refl) (≤trans h (nv s))) (≤refl {norm s}))))
      (labels steps (i ∷ s))
  wide : ∀ s → E.Labels (value width′ (norm s)) (output s)
  wide s = E.chain-labels (λ i → p i s) (proof base s) (each s) (n s)
    (E.labels-mono (Z.≤sum-right (value step-width (norm s)) (value (width base) (norm s))) (labels base s))
    (λ i h → E.labels-mono (Z.≤sum-left (value step-width (norm s)) (value (width base) (norm s))) (cap-step s i h))
  size : ∀ s → HB.lines (output s) ≤ value total (norm s)
  size s = ≤trans (HB.chain-lines (λ i → p i s) (proof base s) (each s) (n s)
                                  (value budget (norm s)) (step-size s))
                  (Z.sum-mono (Z.prod-mono (nv s) (≤refl {suc (value budget (norm s))})) (bounds (lines base) s))
  fit : ∀ s → HB.Fits d (output s)
  fit s = HB.chain-depth (λ i → p i s) (proof base s) (each s) (n s)
    (HB.fit-mono (P.max-left (ceiling base) (ceiling steps)) (fits base s))
    (λ i _ → HB.fit-mono (P.max-right (ceiling base) (ceiling steps)) (fits steps (i ∷ s)))

U-induction : ∀ b env Γ → NumericEnv env → U (B.inductionFormula b) env Γ
U-induction b env Γ envBound r {Δ} h base k {Θ} j step l {Ω} w n pn =
  chainFamily Ω p n pn base′ steps
  where
  e = atIndex (atIndex (atIndex env r) k) l
  p = λ i s → P.translate b (P.extend i (e s))
  base′ : Family Ω (p 0)
  base′ = retag (λ s → B.bounded-sub b (B.plug (P.lit 0)) (e s) _ (B.plug-law (P.lit 0) (e s)))
                (weakenFamily (k ∘ l) (λ s → j (act l s) H.then w s) base)
  Γi = λ z → p (head z) (drop z) ∷ Ω (drop z)
  be = env-bind head-bound (env-pull (env-pull (env-pull (env-pull envBound r) k) l) tailMap)
  wp = small-formula b (bind head (atIndex e tailMap)) be
  previous : Family Γi (λ z → p (head z) (drop z))
  previous = assumption (P.rank b) (λ z → P.depth-bound b (P.extend (head z) (e (drop z)))) wp
  rhs = step (l ∘ tailMap) {Γi} (λ z → w (drop z) H.then H.there)
         head head-bound id (λ _ → H.same) previous
  lhs = λ z → P.extend (head z) (e (drop z))
  next : Family Γi (λ z → p (suc (head z)) (drop z))
  next = retag (λ z → B.bounded-sub b B.advanceSub (lhs z) _ (B.advance-law (head z) (e (drop z)))) rhs
  steps = discharge {p = λ z → p (head z) (drop z)} (P.rank b)
            (λ z → P.depth-bound b (lhs z)) wp next

uniform-subst : ∀ a σ env env′ Γ → (∀ s → B.Cor σ (env s) (env′ s)) →
  B.Both (U (B.sub σ a) env Γ) (U a env′ Γ)
uniform-subst (B.bounded a) σ env env′ Γ h = B.both
  (retag (λ s → B.bounded-sub a σ (env s) (env′ s) (h s)))
  (retag (λ s → B.sym (B.bounded-sub a σ (env s) (env′ s) (h s))))
uniform-subst (B.arr a b) σ env env′ Γ h = B.both
  (λ f r {Δ} j x →
    B.Both.forward (uniform-subst b σ (atIndex env r) (atIndex env′ r) Δ (λ s → h (act r s)))
      (f r j (B.Both.backward (uniform-subst a σ (atIndex env r) (atIndex env′ r) Δ (λ s → h (act r s))) x)))
  (λ f r {Δ} j x →
    B.Both.backward (uniform-subst b σ (atIndex env r) (atIndex env′ r) Δ (λ s → h (act r s)))
      (f r j (B.Both.forward (uniform-subst a σ (atIndex env r) (atIndex env′ r) Δ (λ s → h (act r s))) x)))
uniform-subst (B.all a) σ env env′ Γ h = B.both
  (λ f r {Δ} j v pv → B.Both.forward (uniform-subst a (B.lift σ) _ _ Δ
    (λ s → B.lift-law σ _ _ (h (act r s)) (v s))) (f r j v pv))
  (λ f r {Δ} j v pv → B.Both.backward (uniform-subst a (B.lift σ) _ _ Δ
    (λ s → B.lift-law σ _ _ (h (act r s)) (v s))) (f r j v pv))

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (_==_)

-- Pointwise transport is needed when equality of two terms is itself
-- an object-language hypothesis. A false arithmetic equality does not
-- eliminate the Agda context: its supplied derivation is a proof of ⊥.
explodeP : ∀ {Γ} p → Γ H.⊢ P.noP → Γ H.⊢ p
explodeP p c = H.mp (H.ax H.DNE) (H.mp (H.ax H.K) c)

explode-lines : ∀ {Γ} p (c : Γ H.⊢ P.noP) → HB.lines (explodeP p c) ≡ 4 + HB.lines c
explode-lines p c = refl

explode-depth : ∀ {Γ} p d (c : Γ H.⊢ P.noP) →
 P.depth p ≤ d → HB.Fits d c → HB.Fits (3 + d) (explodeP p c)
explode-depth p d c dp dc =
  HB.M (HB.A (HB.arr-depth {p = H.notP (H.notP p)} {q = p}
               (HB.arr-depth {p = H.notP p} {q = P.noP}
                 (HB.arr-depth {p = p} {q = P.noP} dp z≤) z≤) (≤step (≤step dp))))
       (HB.M (HB.A (HB.K-depth {p = P.noP} {q = H.notP p} z≤
                 (HB.arr-depth {p = p} {q = P.noP} dp z≤)))
             (HB.fit-mono (≤step (≤step (≤step ≤refl))) dc))

guarded-cast : ∀ {p q Γ} flag → (flag ≡ true → p ≡ q) → Γ H.⊢ P.constant flag → Γ H.⊢ p → Γ H.⊢ q
guarded-cast true eq g d = B.transport (eq refl) d
guarded-cast {q = q} false eq g d = explodeP q g

cast-lines : ∀ {p q Γ} flag (eq : flag ≡ true → p ≡ q)
  (g : Γ H.⊢ P.constant flag) (d : Γ H.⊢ p) →
  HB.lines (guarded-cast flag eq g d) ≤ 4 + HB.lines g + HB.lines d
cast-lines true eq g d with eq refl
... | refl = Z.≤sum-right (4 + HB.lines g) (HB.lines d)
cast-lines false eq g d = Z.≤sum-left (4 + HB.lines g) (HB.lines d)

cast-depth : ∀ {p q Γ} flag (eq : flag ≡ true → p ≡ q)
  (g : Γ H.⊢ P.constant flag) (d : Γ H.⊢ p) depth →
  HB.Fits depth g → HB.Fits depth d → P.depth q ≤ depth → HB.Fits (3 + depth) (guarded-cast flag eq g d)
cast-depth true eq g d depth dg dd dq with eq refl
... | refl = HB.fit-mono (≤step (≤step (≤step ≤refl))) dd
cast-depth {q = q} false eq g d depth dg dd dq = explode-depth q depth g dq dg

cast-width : ∀ {p q Γ} flag (eq : flag ≡ true → p ≡ q)
  (g : Γ H.⊢ P.constant flag) (d : Γ H.⊢ p) w →
  E.Labels w g → E.Labels w d → E.Narrow w q → E.Labels w (guarded-cast flag eq g d)
cast-width true eq g d w ag ad aq with eq refl
... | refl = ad
cast-width false eq g d w ag ad aq =
  E.mp (E.ax (E.I (E.I (E.I aq E.F) E.F) aq)) (E.mp (E.ax (E.K-narrow E.F (E.I aq E.F))) ag)

cast-family : ∀ {p q : Proposition} {Γ : World} (flag : Index → Bool) → (∀ s → flag s ≡ true → p s ≡ q s) →
  Family Γ (λ s → P.constant (flag s)) → Family Γ p → ∀ depth → (∀ s → P.depth (q s) ≤ depth) → Small q → Family Γ q
cast-family {q = q} flag eq (family g (by pg hg) u ug wg gw) (family d (by pd hd) v vd wd dw) w wq (small wv qw) =
  family (λ s → guarded-cast (flag s) (eq s) (g s) (d s))
    (by (plus (plus (K 4) pg) pd)
        (λ s → ≤trans (cast-lines (flag s) (eq s) (g s) (d s)) (Z.sum-mono (Z.sum-mono (≤refl {4}) (hg s)) (hd s))))
    (3 + k) (λ s → cast-depth (flag s) (eq s) (g s) (d s) k
      (HB.fit-mono (≤trans (P.max-left u v) (P.max-left (max u v) w)) (ug s))
      (HB.fit-mono (≤trans (P.max-right u v) (P.max-left (max u v) w)) (vd s))
      (≤trans (wq s) (P.max-right (max u v) w)))
    (plus wg (plus wd wv)) (λ s → cast-width (flag s) (eq s) (g s) (d s) _
      (E.labels-mono (Z.≤sum-left _ _) (gw s))
      (E.labels-mono (≤trans (Z.≤sum-left _ _) (Z.≤sum-right (value wg (norm s)) _)) (dw s))
      (E.narrow-mono (≤trans (Z.≤sum-right (value wd (norm s)) _) (Z.≤sum-right (value wg (norm s)) _)) (qw s)))
  where k = max (max u v) w

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e

congr-env : ∀ a ρ ξ → (∀ i → ρ i ≡ ξ i) → P.translate a ρ ≡ P.translate a ξ
congr-env a ρ ξ h = trans (B.sym (B.bounded-sub a P.var ρ ρ (λ _ → refl))) (B.bounded-sub a P.var ρ ξ h)

extend-env : ∀ {ρ ξ : P.Env} → (∀ n → ρ n ≡ ξ n) → ∀ i j → P.extend i ρ j ≡ P.extend i ξ j
extend-env h i zero = refl
extend-env h i (suc j) = h j

uniform-equality : ∀ a (env env′ : Envs) (Γ : World) (flag : Index → Bool) → NumericEnv env → NumericEnv env′ → (∀ s → flag s ≡ true → ∀ i → env s i ≡ env′ s i) →
  Family Γ (λ s → P.constant (flag s)) → B.Both (U a env Γ) (U a env′ Γ)
uniform-equality (B.bounded b) env env′ Γ flag eh eh′ h g = B.both
  (λ d → cast-family flag (λ s eq → congr-env b _ _ (h s eq)) g d (P.rank b) (λ s → P.depth-bound b (env′ s)) (small-formula b env′ eh′))
  (λ d → cast-family flag (λ s eq → B.sym (congr-env b _ _ (h s eq))) g d (P.rank b) (λ s → P.depth-bound b (env s)) (small-formula b env eh))
uniform-equality (B.arr a b) env env′ Γ flag eh eh′ h g = B.both
  (λ f r {Δ} j x → B.Both.forward (adapt b r Δ j) (f r j (B.Both.backward (adapt a r Δ j) x)))
  (λ f r {Δ} j x → B.Both.backward (adapt b r Δ j) (f r j (B.Both.forward (adapt a r Δ j) x)))
  where
  adapt : ∀ z r Δ → Extension Γ r Δ → B.Both (U z (atIndex env r) Δ) (U z (atIndex env′ r) Δ)
  adapt z r Δ j = uniform-equality z _ _ Δ (λ s → flag (act r s))
    (env-pull eh r) (env-pull eh′ r) (λ s → h (act r s)) (weakenFamily r j g)
uniform-equality (B.all a) env env′ Γ flag eh eh′ h g = B.both
  (λ f r {Δ} j v pv → B.Both.forward (adapt r Δ j v pv) (f r j v pv))
  (λ f r {Δ} j v pv → B.Both.backward (adapt r Δ j v pv) (f r j v pv))
  where
  adapt : ∀ r Δ → Extension Γ r Δ → ∀ v → Polynomial v → B.Both (U a (bind v (atIndex env r)) Δ) (U a (bind v (atIndex env′ r)) Δ)
  adapt r Δ j v pv = uniform-equality a _ _ Δ (λ s → flag (act r s))
    (env-bind pv (env-pull eh r)) (env-bind pv (env-pull eh′ r)) (λ s eq → extend-env (h (act r s) eq) (v s)) (weakenFamily r j g)

true-equality : ∀ x y → (x == y) ≡ true → x ≡ y
true-equality zero zero _ = refl
true-equality (suc x) (suc y) h = B.cong suc (true-equality x y h)

U-Leibniz : ∀ a l r env Γ → NumericEnv env → U (B.arr (B.bounded (P.eq l r))
                                     (B.arr (B.inst a l) (B.inst a r))) env Γ
U-Leibniz a l r env Γ envBound k {Δ} j e m {Θ} h arg =
  B.Both.backward (uniform-subst a (B.plug r) env′ right Θ (λ s → B.plug-law r (env′ s)))
    (B.Both.forward (uniform-equality a left right Θ flag (env-bind (term-feasible l env′ eb) eb) (env-bind (term-feasible r env′ eb) eb) align (weakenFamily m h e))
      (B.Both.forward (uniform-subst a (B.plug l) env′ left Θ (λ s → B.plug-law l (env′ s))) arg))
  where
  env′ = atIndex (atIndex env k) m
  eb = env-pull (env-pull envBound k) m
  l′ = λ s → P.evalT l (env′ s)
  r′ = λ s → P.evalT r (env′ s)
  left = bind l′ env′
  right = bind r′ env′
  flag = λ s → l′ s == r′ s
  align : ∀ s → flag s ≡ true → ∀ i → left s i ≡ right s i
  align s v zero = true-equality (l′ s) (r′ s) v
  align s v (suc i) = refl

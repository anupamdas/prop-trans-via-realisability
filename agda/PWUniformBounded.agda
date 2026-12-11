{-# OPTIONS --safe --without-K #-}
module PWUniformBounded where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
import PW as P
import Hilbert as H
import HilbertBounds as HB
import PWBridge as B
import PWSize as Z
import PWUniform as U
import PWEncoding as E
import PWWidthBoundedOps as W
open P using (_≤_; z≤; s≤; ≤trans; ≤step; ≤refl)
open U using (U; Family; Envs; World; NumericEnv; Polynomial; Index)
open U.Family
open U.Polynomial
open U.Map
open H using (_⊢_; _⇒_; _then_)

-- A code for the two directions of bounded readback, stable under all
-- polynomial size changes of index and extensions of the hypothesis list.
record Converts (a : B.First) (p : P.Formula) : Set where
  constructor converts
  field readBack : ∀ env Γ → NumericEnv env → U a env Γ → U (B.bounded p) env Γ
        reflect : ∀ env Γ → NumericEnv env → U (B.bounded p) env Γ → U a env Γ
open Converts

leaf : ∀ p → Converts (B.bounded p) p
leaf p = converts (λ e Γ h x → x) (λ e Γ h x → x)

arrow : ∀ {a b p q} → Converts a p → Converts b q → Converts (B.arr a b) (P.imp p q)
arrow {a} {b} {p} {q} c d = converts out into
  where
  out : ∀ e Γ → NumericEnv e → U (B.arr a b) e Γ → U (B.bounded (P.imp p q)) e Γ
  out e Γ bound f = U.discharge (P.rank p) (λ s → P.depth-bound p (e s)) (U.small-formula p e bound)
    (readBack d e next bound (f U.id (λ s → H.there) (reflect c e next bound
      (U.assumption (P.rank p) (λ s → P.depth-bound p (e s)) (U.small-formula p e bound)))))
    where next = λ s → P.translate p (e s) ∷ Γ s
  into : ∀ e Γ → NumericEnv e → U (B.bounded (P.imp p q)) e Γ → U (B.arr a b) e Γ
  into e Γ bound f r {Δ} i x = reflect d _ Δ (U.env-pull bound r)
    (U.cut (U.weakenFamily r i f) (readBack c _ Δ (U.env-pull bound r) x))

axFamily : ∀ a b (e : Envs) (Γ : World) → NumericEnv e → (∀ ρ → H.Ax (P.translate a ρ ⇒ P.translate b ρ)) →
            Family Γ (λ s → P.translate a (e s) ⇒ P.translate b (e s))
axFamily a b e Γ bounded h = U.axiom (suc d) (λ s → h (e s)) (λ s →
  HB.arr-depth {P.translate a (e s)} {P.translate b (e s)}
    (≤trans (P.depth-bound a (e s)) (P.max-left (P.rank a) (P.rank b)))
    (≤trans (P.depth-bound b (e s)) (P.max-right (P.rank a) (P.rank b))))
  (U.small-imp (U.small-formula a e bounded) (U.small-formula b e bounded))
  where d = P.max (P.rank a) (P.rank b)

equiv : ∀ {a p} q → Converts a p →
  (∀ ρ → H.Ax (P.translate p ρ ⇒ P.translate q ρ)) →
  (∀ ρ → H.Ax (P.translate q ρ ⇒ P.translate p ρ)) → Converts a q
equiv {a} {p} q c f g = converts
  (λ e Γ h x → U.cut (axFamily p q e Γ h f) (readBack c e Γ h x))
  (λ e Γ h x → reflect c e Γ h (U.cut (axFamily q p e Γ h g) x))

guard : P.Term → P.Formula
guard t = P.lt (P.var 0) (B.renameT suc t)

guard-value : ∀ t i ρ → P.translate (guard t) (P.extend i ρ) ≡ P.constant (i < P.evalT t ρ)
guard-value t i ρ rewrite B.shift-law t i ρ = refl

trueAx : ∀ {p} → p ≡ P.yesP → H.Ax p
trueAx refl = H.truth

to≤ : ∀ i n → (i < n) ≡ true → suc i ≤ n
to≤ zero (suc n) t = s≤ z≤
to≤ (suc i) (suc n) t = s≤ (to≤ i n t)

concatEq : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
concatEq refl q = q

module ReadAll (t : P.Term) (a p : P.Formula) (c : Converts (B.bounded a) p)
               (e : Envs) (Γ : World) (bound : NumericEnv e)
               (f : U (B.asGuard t a) e Γ) where
  n = λ s → P.evalT t (e s)
  g = λ z → P.translate (guard t) (P.extend (U.head z) (e (U.drop z)))
  m = λ s i → P.translate p (P.extend i (e s))
  Γ' = λ z → g z ∷ Γ (U.drop z)
  e' = U.bind U.head (U.atIndex e U.tailMap)
  g-depth = λ z → P.depth-bound (guard t) (e' z)

  guardSmall = U.small-formula (guard t) e' (U.env-bind U.head-bound (U.env-pull bound U.tailMap))

  -- Build the guarded piece once as a family in the extra numerical
  -- coordinate. Out-of-range indices still have a well-typed guard.
  pieces : Family Γ' (λ z → m (U.drop z) (U.head z))
  pieces = readBack c e' Γ' (U.env-bind U.head-bound (U.env-pull bound U.tailMap))
    (f U.tailMap (λ _ → H.same) U.head U.head-bound
       U.id (λ _ → H.there) (U.assumption 0 g-depth guardSmall))

  links = U.discharge 0 g-depth guardSmall pieces
  polynomialRange = U.term-feasible t e bound
  lp = expression (lines links)
  np = expression polynomialRange
  augmented = Z.plus (Z.K 1) (Z.plus np Z.X)
  budget = Z.compose lp augmented
  single = Z.plus (Z.K 1) (Z.plus budget (Z.K 1))
  total = Z.plus (Z.times np (Z.plus (Z.K 3) single)) (Z.K 1)
  limit = P.max (P.rank p) (ceiling links)

  at : ∀ s → H.Fin (n s) → Nat
  at s i = H.index 0 i
  good : ∀ s i → g (at s i ∷ s) ≡ P.yesP
  good s i = concatEq (guard-value t (at s i) (e s)) (B.cong P.constant (B.index-small (n s) i))

  piece : ∀ s (i : H.Fin (n s)) → Γ s ⊢ m s (at s i)
  piece s i = H.mp (proof links (at s i ∷ s)) (H.ax (trueAx (good s i)))

  piece-fit : ∀ s i → HB.Fits limit (piece s i)
  piece-fit s i = HB.M (HB.fit-mono (P.max-right (P.rank p) (ceiling links)) (fits links (at s i ∷ s)))
                       (HB.A (≤trans (g-depth (at s i ∷ s)) z≤))

  piece-size : ∀ s i → HB.lines (piece s i) ≤ Z.value single (U.norm s)
  piece-size s i rewrite Z.compose-correct lp augmented (U.norm s) =
    s≤ (Z.sum-mono (≤trans (bounds (lines links) (at s i ∷ s))
      (U.poly-mono lp (s≤ (Z.sum-mono (≤trans (≤step ≤refl)
        (≤trans (to≤ (at s i) (n s) (B.index-small (n s) i)) (bounds polynomialRange s))) ≤refl)))) ≤refl)

  result : Family Γ (λ s → P.translate (P.allB t p) (e s))
  result = U.family collect (U.by total count) (3 + limit) covered capPoly capOK
    where
    collect = λ s → H.collect (n s) 0 (m s) (piece s)
    count : ∀ s → HB.lines (collect s) ≤ Z.value total (U.norm s)
    count s = ≤trans (HB.collect-lines (n s) 0 (m s) (piece s) (Z.value single (U.norm s)) (piece-size s))
          (Z.sum-mono (Z.prod-mono (bounds polynomialRange s) ≤refl) ≤refl)
    covered : ∀ s → HB.Fits (3 + limit) (collect s)
    covered s = HB.collect-depth (n s) 0 (m s) (piece s)
      (λ i → ≤trans (P.depth-bound p (P.extend i (e s))) (P.max-left (P.rank p) (ceiling links))) (piece-fit s)

    capPoly = Z.plus np (Z.compose (width links) augmented)
    cap = λ s → Z.value capPoly (U.norm s)
    room : ∀ s → n s ≤ cap s
    room s = ≤trans (bounds polynomialRange s) (Z.≤sum-left _ _)
    child : ∀ s i → Z.value (width links) (U.norm (at s i ∷ s)) ≤ cap s
    child s i rewrite Z.compose-correct (width links) augmented (U.norm s) =
      ≤trans (U.poly-mono (width links) (s≤ (Z.sum-mono
        (≤trans (≤step ≤refl) (≤trans (to≤ (at s i) (n s) (B.index-small (n s) i)) (bounds polynomialRange s))) ≤refl)))
        (Z.≤sum-right _ _)
    capOK : ∀ s → E.Labels (cap s) (collect s)
    capOK s = E.collect-labels (n s) 0 (m s) (piece s) (room s)
      (λ i → E.mp (E.labels-mono (child s i) (labels links (at s i ∷ s))) (E.ax (W.truth (good s i))))

-- For projection, either the supplied index names a conjunct, or its
-- arithmetic guard reduces to false, permitting Hilbert explosion.
record Limited (Γ : List P.Prop) (p : P.Prop) (k d : Nat) : Set where
  constructor limited
  field derivation : Γ ⊢ p
        count : HB.lines derivation ≤ k
        covered : HB.Fits d derivation
open Limited

transportLimited : ∀ {Γ p q k d} → p ≡ q → Limited Γ p k d → Limited Γ q k d
transportLimited refl x = x

asFalse : ∀ {Γ p} (d : Γ ⊢ p) → p ≡ P.noP → Γ ⊢ P.noP
asFalse d refl = d

module Project (Γ : List P.Prop) (n i : Nat) (ps : Nat → P.Prop) (gd : P.Prop)
               (fl : Γ ⊢ P.allP (P.build n 0 ps)) (gd' : Γ ⊢ gd)
               (f d : Nat) (hf : HB.Fits f fl) (hd : HB.Fits d gd')
               (r : Nat) (rank : ∀ k → P.depth (ps k) ≤ r) where
  size = (n * 2 + HB.lines fl) + (5 + HB.lines gd')
  height = 3 + P.max (P.max r f) d
  based = P.max r f
  branch : (i < n) ≡ true → Limited Γ (ps i) size height
  branch h = transportLimited (B.cong ps (B.asFin-index n i h)) (limited proj lens fit)
    where
    j = B.asFin n i h
    proj = H.project n 0 ps j fl
    lens = ≤trans (HB.project-lines n 0 ps j fl) (Z.≤sum-left _ _)
    low = HB.fit-mono (≤step (≤step (P.max-right r f))) hf
    allRanks = λ k → ≤trans (rank k) (P.max-left r f)
    fit = HB.fit-mono (≤step (s≤ (s≤ (P.max-left based d))))
          (HB.project-depth n 0 ps j fl allRanks low)

  outside : gd ≡ P.noP → Limited Γ (ps i) size height
  outside eq with eq
  ... | refl = limited blasted lens fit
    where
    goal = ps i
    b = P.max based d
    goalBound : P.depth goal ≤ b
    goalBound = ≤trans (rank i) (≤trans (P.max-left r f) (P.max-left based d))
    ng = H.notP goal
    ngBound = HB.arr-depth {goal} {P.noP} goalBound z≤
    nngBound = HB.arr-depth {ng} {P.noP} ngBound z≤
    blasted : Γ ⊢ goal
    blasted = H.mp (H.ax H.DNE) (H.mp (H.ax H.K) gd')
    lens = ≤trans (≤step (≤refl {4 + HB.lines gd'})) (Z.≤sum-right (n * 2 + HB.lines fl) (5 + HB.lines gd'))
    fit = HB.M (HB.A (HB.arr-depth {H.notP ng} {goal} nngBound (≤step (≤step goalBound))))
            (HB.M (HB.A (HB.K-depth {P.noP} {ng} z≤ ngBound))
                  (HB.fit-mono (≤step (≤step (≤step (P.max-right based d)))) hd))

  branchLabels : ∀ {b} → E.Labels b fl → (h : (i < n) ≡ true) → E.Labels b (derivation (branch h))
  branchLabels {b} w h = via (B.cong ps (B.asFin-index n i h)) _ (W.inherited n 0 ps (B.asFin n i h) w)
    where
    via : ∀ {p q k d} (e : p ≡ q) (x : Limited Γ p k d) →
          E.Labels b (derivation x) → E.Labels b (derivation (transportLimited e x))
    via refl x ev = ev

  outsideLabels : ∀ {b} → E.Narrow b (ps i) → E.Labels b gd' →
    (h : gd ≡ P.noP) → E.Labels b (derivation (outside h))
  outsideLabels goal wf refl = E.mp (E.ax (E.I (E.I (E.I goal E.F) E.F) goal))
                             (E.mp (E.ax (E.K-narrow E.F (E.I goal E.F))) wf)

projectFamily : (t : P.Term) (p : P.Formula) (e : Envs) (Γ : World) (x : Index → Nat) → NumericEnv e → Polynomial x →
  Family Γ (λ s → P.translate (P.allB t p) (e s)) →
  Family Γ (λ s → P.translate (guard t) (P.extend (x s) (e s))) →
  Family Γ (λ s → P.translate p (P.extend (x s) (e s)))
projectFamily t p e Γ x bound px flat gu = U.family
  (λ s → derivation (piece s)) (U.by cost size) height′ (λ s → covered (piece s)) widthPoly allLabels
  where
  n = λ s → P.evalT t (e s)
  m = λ s i → P.translate p (P.extend i (e s))
  gd = λ s → P.translate (guard t) (P.extend (x s) (e s))
  band = U.term-feasible t e bound
  cost = Z.plus (Z.plus (Z.times (expression band) (Z.K 2)) (expression (lines flat)))
                (Z.plus (Z.K 5) (expression (lines gu)))
  module At (s : Index) = Project (Γ s) (n s) (x s) (m s) (gd s) (proof flat s) (proof gu s)
    (ceiling flat) (ceiling gu) (fits flat s) (fits gu s) (P.rank p) (λ i → P.depth-bound p (P.extend i (e s)))
  height′ = 3 + P.max (P.max (P.rank p) (ceiling flat)) (ceiling gu)
  piece : ∀ s → Limited (Γ s) (m s (x s)) (At.size s) height′
  piece s = B.boolCase (x s < n s) (At.branch s)
    (λ no → At.outside s (concatEq (guard-value t (x s) (e s)) (B.cong P.constant no)))
  size : ∀ s → HB.lines (derivation (piece s)) ≤ Z.value cost (U.norm s)
  size s = ≤trans (count (piece s))
    (Z.sum-mono (Z.sum-mono (Z.prod-mono (bounds band s) ≤refl) (bounds (lines flat) s))
       (Z.sum-mono ≤refl (bounds (lines gu) s)))

  matrix-bound = U.mass-feasible p (U.bind x e) (U.env-bind px bound)
  widthPoly = Z.plus (Z.plus (width flat) (width gu)) (expression matrix-bound)
  cap = λ s → Z.value widthPoly (U.norm s)
  flatCap : ∀ s → E.Labels (cap s) (proof flat s)
  flatCap s = E.labels-mono (≤trans (Z.≤sum-left _ _) (Z.≤sum-left _ _)) (labels flat s)
  guardCap : ∀ s → E.Labels (cap s) (proof gu s)
  guardCap s = E.labels-mono (≤trans (Z.≤sum-right (Z.value (width flat) (U.norm s)) (Z.value (width gu) (U.norm s)))
                                    (Z.≤sum-left _ (Z.value (expression matrix-bound) (U.norm s)))) (labels gu s)
  goalCap : ∀ s → E.Narrow (cap s) (m s (x s))
  goalCap s = E.narrow-from-mass _ (≤trans (bounds matrix-bound s) (Z.≤sum-right _ _))
  split : ∀ {A : Set} (T : A → Set) b (t : b ≡ true → A) (f : b ≡ false → A) →
          (∀ h → T (t h)) → (∀ h → T (f h)) → T (B.boolCase b t f)
  split T true t f yes no = yes refl
  split T false t f yes no = no refl
  allLabels : ∀ s → E.Labels (cap s) (derivation (piece s))
  allLabels s = split (λ z → E.Labels (cap s) (derivation z)) (x s < n s) (At.branch s) _
       (At.branchLabels s (flatCap s))
       (λ no → At.outsideLabels s (goalCap s) (guardCap s)
          (concatEq (guard-value t (x s) (e s)) (B.cong P.constant no)))

quantified : ∀ t a p → Converts (B.bounded a) p → Converts (B.asGuard t a) (P.allB t p)
quantified t a p c = converts (ReadAll.result t a p c) into
  where
  into : ∀ e Γ → NumericEnv e → U (B.bounded (P.allB t p)) e Γ → U (B.asGuard t a) e Γ
  into e Γ bound fl r {Δ} i x px k {Θ} j gu =
    reflect c _ Θ (U.env-bind (U.pull px k) bound′)
      (projectFamily t p e′ Θ x′ bound′ (U.pull px k) fl′ gu)
    where
    e′ = U.atIndex e (r U.∘ k)
    x′ = λ s → x (act k s)
    bound′ = U.env-pull bound (r U.∘ k)
    fl′ = U.weakenFamily (r U.∘ k) (λ s → i (act k s) H.then j s) fl

rightSpelling : ∀ {p a} → B.Spelling (B.bounded p) a → Converts a p
rightSpelling (B.implies-form p q) = arrow (leaf p) (leaf q)
rightSpelling (B.not-form p) = equiv (P.neg p) (arrow (leaf p) (leaf P.bot)) (λ _ → H.ni) (λ _ → H.ne)
rightSpelling (B.and-form p q) = equiv (P.conj p q)
  (arrow (arrow (leaf p) (arrow (leaf q) (leaf P.bot))) (leaf P.bot)) (λ _ → H.ci) (λ _ → H.ce)
rightSpelling (B.or-form p q) = equiv (P.disj p q) (arrow (arrow (leaf p) (leaf P.bot)) (leaf q))
  (λ _ → H.oi) (λ _ → H.oe)
rightSpelling (B.all-form t p) = quantified t p p (leaf p)
rightSpelling (B.ex-form t p) = equiv (P.exB t p) intermediate
  (λ e → H.ei (P.evalT t e) 0 (λ i → P.translate p (P.extend i e)))
  (λ e → H.ee (P.evalT t e) 0 (λ i → P.translate p (P.extend i e)))
  where
  nc = equiv (P.imp p P.bot) (leaf (P.neg p)) (λ _ → H.ne) (λ _ → H.ni)
  intermediate = arrow (quantified t (P.neg p) (P.imp p P.bot) nc) (leaf P.bot)

spellingU : ∀ {a b} → B.Spelling a b → ∀ env Γ → NumericEnv env → B.Both (U a env Γ) (U b env Γ)
spellingU {B.bounded p} h e Γ env = B.both (reflect c e Γ env) (readBack c e Γ env)
  where c = rightSpelling h

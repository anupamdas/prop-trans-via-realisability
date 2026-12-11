{-# OPTIONS --safe --without-K #-}
module PVLibraryBounds where

open import PVLibrary
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
import Cook as C
import PW as P
open P using (_≤_; z≤; s≤; ≤refl; ≤trans; ≤step)
import PWSize as Q
open Q using (Poly; K; X; plus; times; compose; value; sum-mono; prod-mono; ≤sum-left; ≤sum-right)

widths : ∀ {A k} → Vec (List A) k → Vec Nat k
widths = mapV C.len

largest : ∀ {k} → Vec Nat k → Nat
largest nil = 0
largest (n ∷ᵥ ns) = P.max n (largest ns)

largest-widths : ∀ {A k} (xs : Vec (List A) k) → largest (widths xs) ≡ width xs
largest-widths nil = refl
largest-widths (x ∷ᵥ xs) rewrite largest-widths xs = refl

-- Storage widths are fixed by the program and input widths alone.
mutual
  output : ∀ {k} → Code k → Vec Nat k → Nat
  output zeroF ns = 0
  output (proj j) ns = at j ns
  output bit0 (n ∷ᵥ nil) = suc n
  output bit1 (n ∷ᵥ nil) = suc n
  output (comp f gs) ns = output f (outputs gs ns)
  output (recN p g e o) ns = value p (largest ns)
  outputs : ∀ {k m} → Codes k m → Vec Nat k → Vec Nat m
  outputs end ns = nil
  outputs (arg t ts) ns = output t ns ∷ᵥ outputs ts ns

module Width {A : Set} (op : C.BitOps A) where
  open Build op
  fit-size : ∀ n w → C.len (fit n w) ≡ n
  fit-size zero w = refl
  fit-size (suc n) w rewrite fit-size n (C.tail w) = refl
  select-size : ∀ n c u v → C.len (select n c u v) ≡ n
  select-size zero c u v = refl
  select-size (suc n) c u v rewrite select-size n c (C.tail u) (C.tail v) = refl
  loop-size : ∀ n e o z w → C.len (loop n e o z w) ≡ n
  loop-size n e o z [] = fit-size n z
  loop-size n e o z (x ∷ xs) = select-size n _ _ _
  mutual
    exact : ∀ {k} (t : Code k) xs → C.len (compile t xs) ≡ output t (widths xs)
    exact zeroF xs = refl
    exact (proj j) xs = lk j xs where
      lk : ∀ {k} (j : Ix k) xs → C.len (at j xs) ≡ at j (widths {A} xs)
      lk vz (x ∷ᵥ xs) = refl
      lk (vs j) (x ∷ᵥ xs) = lk j xs
    exact bit0 (x ∷ᵥ nil) = refl
    exact bit1 (x ∷ᵥ nil) = refl
    exact (comp f gs) xs rewrite exact f (arguments gs xs) | exacts gs xs = refl
    exact (recN p g e o) (x ∷ᵥ xs) rewrite largest-widths (x ∷ᵥ xs) = loop-size _ _ _ _ x
    exacts : ∀ {k m} (ts : Codes k m) xs → widths (arguments ts xs) ≡ outputs ts (widths xs)
    exacts end xs = refl
    exacts (arg t ts) xs rewrite exact t xs | exacts ts xs = refl

-- One straight-line gate-construction cost model. Primitive symbols have
-- unit charge. Each register layer evaluates both step circuits once,
-- charges for the prefix OR and two banks of b four-gate multiplexers.
-- Base-register initialisation costs b wire writes. The previous register
-- is available as a vector of references. Hash-table and machine-level
-- implementation costs are outside this gate-operation count.
sumBelow : Nat → (Nat → Nat) → Nat
sumBelow zero f = 0
sumBelow (suc n) f = f n + sumBelow n f

mutual
  charge : ∀ {k} → Code k → Vec Nat k → Nat
  charge zeroF ns = 1
  charge (proj j) ns = 1
  charge bit0 ns = 1
  charge bit1 ns = 1
  charge (comp f gs) ns = charges gs ns + charge f (outputs gs ns)
  charge (recN p g e o) (n ∷ᵥ ns) = (charge g ns + b) + sumBelow n stage
    where
    b = value p (largest (n ∷ᵥ ns))
    stage : Nat → Nat
    stage i = (suc i + 8 * b) + (charge e (i ∷ᵥ b ∷ᵥ ns) + charge o (i ∷ᵥ b ∷ᵥ ns))
  charges : ∀ {k m} → Codes k m → Vec Nat k → Nat
  charges end ns = 0
  charges (arg t ts) ns = charge t ns + charges ts ns

mutual
  widthPoly : ∀ {k} → Code k → Poly
  widthPoly zeroF = K 0
  widthPoly (proj j) = X
  widthPoly bit0 = plus (K 1) X
  widthPoly bit1 = plus (K 1) X
  widthPoly (comp f gs) = compose (widthPoly f) (widthsPoly gs)
  widthPoly (recN p g e o) = p
  widthsPoly : ∀ {k m} → Codes k m → Poly
  widthsPoly end = K 0
  widthsPoly (arg t ts) = plus (widthPoly t) (widthsPoly ts)

mutual
  workPoly : ∀ {k} → Code k → Poly
  workPoly zeroF = K 1
  workPoly (proj j) = K 1
  workPoly bit0 = K 1
  workPoly bit1 = K 1
  workPoly (comp f gs) = plus (worksPoly gs) (compose (workPoly f) (widthsPoly gs))
  workPoly (recN p g e o) = plus (plus (workPoly g) p) (times X layer)
    where
    argW = plus X p
    layer = plus (plus (plus (K 1) X) (times (K 8) p)) (plus (compose (workPoly e) argW) (compose (workPoly o) argW))
  worksPoly : ∀ {k m} → Codes k m → Poly
  worksPoly end = K 0
  worksPoly (arg t ts) = plus (workPoly t) (worksPoly ts)

private
  Bounds : ∀ {k} → Vec Nat k → Nat → Set
  Bounds ns N = ∀ j → at j ns ≤ N
  mono : ∀ p {u v} → u ≤ v → value p u ≤ value p v
  mono (K k) le = ≤refl
  mono X le = le
  mono (plus p q) le = sum-mono (mono p le) (mono q le)
  mono (times p q) le = prod-mono (mono p le) (mono q le)
  maxBound : ∀ {k N} {ns : Vec Nat k} → Bounds ns N → largest ns ≤ N
  maxBound {ns = nil} h = z≤
  maxBound {ns = _ ∷ᵥ ns} h = P.max-bound (h vz) (maxBound {ns = ns} (λ j → h (vs j)))
  sum-bound : ∀ n f w → (∀ i → suc i ≤ n → f i ≤ w) → sumBelow n f ≤ n * w
  sum-bound zero f w h = z≤
  sum-bound (suc n) f w h = sum-mono (h n ≤refl) (sum-bound n f w (λ i l → h i (≤step l)))

mutual
  width-bound : ∀ {k} (t : Code k) ns N → (∀ j → at j ns ≤ N) → output t ns ≤ value (widthPoly t) N
  width-bound zeroF ns N h = z≤
  width-bound (proj j) ns N h = h j
  width-bound bit0 (n ∷ᵥ nil) N h = s≤ (h vz)
  width-bound bit1 (n ∷ᵥ nil) N h = s≤ (h vz)
  width-bound (comp f gs) ns N h rewrite Q.compose-correct (widthPoly f) (widthsPoly gs) N =
    width-bound f (outputs gs ns) _ (widths-bound gs ns N h)
  width-bound (recN p g e o) ns N h = mono p (maxBound {ns = ns} h)
  widths-bound : ∀ {k m} (ts : Codes k m) ns N → Bounds ns N → Bounds (outputs ts ns) (value (widthsPoly ts) N)
  widths-bound end ns N h ()
  widths-bound (arg t ts) ns N h vz = ≤trans (width-bound t ns N h) (≤sum-left _ _)
  widths-bound (arg t ts) ns N h (vs j) = ≤trans (widths-bound ts ns N h j) (≤sum-right _ _)

mutual
  work-bound : ∀ {k} (t : Code k) ns N → (∀ j → at j ns ≤ N) → charge t ns ≤ value (workPoly t) N
  work-bound zeroF ns N h = ≤refl
  work-bound (proj j) ns N h = ≤refl
  work-bound bit0 ns N h = ≤refl
  work-bound bit1 ns N h = ≤refl
  work-bound (comp f gs) ns N h rewrite Q.compose-correct (workPoly f) (widthsPoly gs) N =
    sum-mono (works-bound gs ns N h) (work-bound f (outputs gs ns) _ (widths-bound gs ns N h))
  work-bound (recN p g e o) (n ∷ᵥ ns) N h
    rewrite Q.compose-correct (workPoly e) (plus X p) N | Q.compose-correct (workPoly o) (plus X p) N =
      sum-mono (sum-mono (work-bound g ns N (λ j → h (vs j))) b≤) (≤trans (sum-bound n stage layer layer≤) (prod-mono (h vz) ≤refl))
    where
    b = value p (largest (n ∷ᵥ ns))
    B = value p N
    b≤ : b ≤ B
    b≤ = mono p (maxBound {ns = n ∷ᵥ ns} h)
    M = N + B
    layer = (suc N + 8 * B) + (value (workPoly e) M + value (workPoly o) M)
    stage = λ i → (suc i + 8 * b) + (charge e (i ∷ᵥ b ∷ᵥ ns) + charge o (i ∷ᵥ b ∷ᵥ ns))
    layer≤ : ∀ i → suc i ≤ n → stage i ≤ layer
    layer≤ i u = sum-mono (sum-mono (s≤ i≤) (prod-mono {a = 8} {b = 8} ≤refl b≤))
      (sum-mono (work-bound e _ M args≤) (work-bound o _ M args≤))
      where
      i≤ : i ≤ N
      i≤ = ≤trans (≤step ≤refl) (≤trans u (h vz))
      args≤ : Bounds (i ∷ᵥ b ∷ᵥ ns) M
      args≤ vz = ≤trans i≤ (≤sum-left N B)
      args≤ (vs vz) = ≤trans b≤ (≤sum-right N B)
      args≤ (vs (vs j)) = ≤trans (h (vs j)) (≤sum-left N B)
  works-bound : ∀ {k m} (gs : Codes k m) ns N → Bounds ns N → charges gs ns ≤ value (worksPoly gs) N
  works-bound end ns N h = z≤
  works-bound (arg t ts) ns N h = sum-mono (work-bound t ns N h) (works-bound ts ns N h)

{-# OPTIONS --safe --without-K #-}
module CookCaseCost where

import CookCaseReadback as K
import Witness as W
import WitnessCost as C
open W using (F; bot; Word; _▸_; ε; Ctx; Matrix; _⇛_; fixed; arg; Equiv; bit; Fin; first; next;
              Der; _·_; _∈_; head; later; _⇒_; Empty; Extend; name; rename; wk; here; hyp)
open C using (nodes; _≤_; rr; trans≤; s≤; plus≤; Within; times≤)
open K using (Entry; entry; rep; active; top; left; right; _∧_; _∨_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Proof sizes of constant schematic derivations. Instantiation does not
-- change their proof-tree shape. Formula sizes are not counted by nodes.
lc rc oc cc ec pc : Nat
lc = nodes (left {Empty} {bot} {bot})
rc = nodes (right {Empty} {bot} {bot})
oc = nodes (K.inr {Empty} {bot} {bot})
cc = nodes (K.byCases {Empty} {bot} {bot} {bot})
ec = nodes (K.efq {Empty} {bot})
pc = nodes (K.pair {Empty} {bot} {bot})

-- Linear in the bit position and in s (the bit equality hypothesis).
bitBudget : ∀ {b} → Fin b → Nat → Nat
bitBudget first s = suc ((lc + rc) + suc (lc + s))
bitBudget (next i) s = bitBudget i (suc (rc + s))

bit-bound : ∀ {Γ b} (u v : Word b) (i : Fin b) (p : Der Γ (K.sameWord u v)) →
            Within (K.bitwise u v i p) (bitBudget i (nodes p))
bit-bound (u ▸ us) (v ▸ vs) first p = C.pair
  (s≤ (plus≤ (C.left≤sum lc rc) (rr _))) (s≤ (plus≤ (C.right≤sum lc rc) (rr _)))
bit-bound (u ▸ us) (v ▸ vs) (next i) p = bit-bound us vs i (right · p)

-- The weight of a matrix is additive at an implication gate; the cost
-- of projecting a witness bit is charged once at each occurrence.
weight : ∀ {b} → Matrix b → (Fin b → Nat) → Nat
weight (fixed a) f = 5
weight (arg i) f = f i
weight (l ⇛ r) f = 3 + (weight l f + weight r f)

through-bound : ∀ {Γ b u v} (r : Matrix b) (p : ∀ i → Equiv Γ (bit u i) (bit v i)) f →
  (∀ i → Within (p i) (f i)) → Within (W.through {u = u} {v = v} r p) (weight r f)
through-bound (fixed a) p f h = C.pair (rr 5) (rr 5)
through-bound (arg i) p f h = h i
through-bound {u = u} {v = v} (l ⇛ r) p f h with W.through {u = u} {v = v} l p | W.through {u = u} {v = v} r p
                                               | through-bound {u = u} {v = v} l p f h | through-bound {u = u} {v = v} r p f h
... | W.iff ll lr | W.iff rl rr' | C.pair a b | C.pair c d =
  C.pair (s≤ (s≤ (s≤ (plus≤ b c)))) (s≤ (s≤ (s≤ (plus≤ a d))))

projectBudget : ∀ {b a} {as : List (Entry b)} → a ∈ as → Nat
projectBudget head = lc
projectBudget (later i) = 5 + (projectBudget i + rc)

project-size : ∀ {Γ b a} (as : List (Entry b)) r (i : a ∈ as) →
               nodes (K.project {Γ} as r i) ≡ projectBudget i
project-size (a ∷ as) r head = refl
project-size {Γ} (a ∷ as) r (later i) rewrite project-size {Γ} as r i = refl

branchBudget : ∀ {b a} {as : List (Entry b)} → Matrix b → a ∈ as → Nat
branchBudget r i = suc (weight r (λ j → bitBudget j (suc (lc + 1))) +
                     suc (suc (projectBudget i + 1) + suc (rc + 1))) * 5

branch-bound : ∀ {Δ b a} (as : List (Entry b)) r v (i : a ∈ as) →
               nodes (K.branch {Δ} as r v i) ≤ branchBudget r i
branch-bound {Δ} {a = a} as r v i = trans≤ (C.ded-bound raw) (times≤ pre 5)
  where
  Γ = Extend (Extend Δ (K.universal as r)) (K.hit v a)
  t : Der Γ (K.sameWord (rep a) v)
  t = left · hyp here
  local = λ j → K.bitwise (rep a) v j t
  raw = W.Equiv.forth (W.through {u = rep a} {v = v} r local) ·
           ((K.project as r i · hyp (W.old here)) · (right · hyp here))
  pre : nodes raw ≤ _
  pre rewrite project-size {Γ} as r i =
    s≤ (plus≤ (Within.forward (through-bound {u = rep a} {v = v} r local (λ j → bitBudget j (nodes t))
                                  (λ j → bit-bound (rep a) v j t))) (rr _))

-- One additive term per representative; its projection scans at most the
-- number of rows, and its matrix scan pays at most the width per bit leaf.
caseBudget : ∀ {b} (as : List (Entry b)) → (∀ {a} → a ∈ as → Nat) → Nat
caseBudget [] f = ec
caseBudget (a ∷ as) f = suc (suc (cc + f head) + caseBudget as (λ i → f (later i)))

eliminate-bound : ∀ {Γ b q} (as : List (Entry b)) v (p : ∀ {a} → a ∈ as → Der Γ (K.hit v a ⇒ q)) (f : ∀ {a} → a ∈ as → Nat) →
  (∀ {a} (i : a ∈ as) → nodes (p i) ≤ f i) →
  nodes (K.eliminate as v p) ≤ caseBudget as f
eliminate-bound [] v p f h = rr ec
eliminate-bound (a ∷ as) v p f h =
  s≤ (plus≤ (s≤ (plus≤ (rr cc) (h head))) (eliminate-bound as v (λ i → p (later i))
                                     (λ i → f (later i)) (λ i → h (later i))))

reflect-bound : ∀ {Γ b Δ} (as : List (Entry b)) r (p : Der Γ (K.universal as r)) (inc : W.Incl Γ Δ)
                v (g : Der Δ (K.guard as v)) →
  nodes (K.reflect as r p inc v g) ≤ suc (nodes p + suc (caseBudget as (branchBudget r) + nodes g))
reflect-bound {Δ = Δ} as r p inc v g rewrite C.ren-size inc p | C.ren-size {Δ = Extend Δ (K.universal as r)} W.old g =
  s≤ (plus≤ (rr _) (s≤ (plus≤ (eliminate-bound as v (K.branch as r v) (branchBudget r) (branch-bound {Δ = Δ} as r v)) (rr _))))

-- The input to the realiser contains its own bitwise reflexivity proof
-- and a chain of injections. Both have additive, rather than iterated
-- deduction, growth.
selfBudget : Nat → Nat
selfBudget zero = 5
selfBudget (suc b) = suc (suc (pc + suc (suc (pc + 5) + 5)) + selfBudget b)

self-size : ∀ {Γ b} (v : Word b) → nodes (K.self {Γ} v) ≡ selfBudget b
self-size ε = refl
self-size {Γ} (a ▸ v) rewrite self-size {Γ} v = refl

injectBudget : ∀ {b a} {as : List (Entry b)} → a ∈ as → Nat
injectBudget head = nodes (K.inl {Empty} {bot} {bot})
injectBudget (later i) = 5 + (oc + injectBudget i)

inject-size : ∀ {Γ b a} (as : List (Entry b)) v (i : a ∈ as) →
   nodes (K.inject {Γ} as v i) ≡ injectBudget i
inject-size (a ∷ as) v head = refl
inject-size {Γ} (a ∷ as) v (later i) rewrite inject-size {Γ} as v i = refl

supply : ∀ {Γ b a} (as : List (Entry b)) (i : a ∈ as) → Der (Extend Γ (active a)) (K.guard as (rep a))
supply {a = a} as i = K.inject as (rep a) i · (K.pair · K.self (rep a) · hyp here)

supply-size : ∀ {Γ b a} (as : List (Entry b)) (i : a ∈ as) →
  nodes (supply {Γ} as i) ≡ suc (injectBudget i + suc (suc (pc + selfBudget b) + 1))
supply-size {Γ} {a = a} as i rewrite inject-size {Extend Γ (active a)} as (rep a) i | self-size {Extend Γ (active a)} (rep a) = refl

-- A uniform bound on the response of the caller at each numeral, under
-- one temporary activity hypothesis, suffices for the whole readback.
collectBudget : ∀ {b} → List (Entry b) → Nat → Nat
collectBudget [] k = 5
collectBudget (a ∷ as) k = suc (suc (pc + k) + collectBudget as k)

collect-bound : ∀ {Γ b} (as : List (Entry b)) r (p : ∀ {a} → a ∈ as → Der Γ (K.row r a)) k →
  (∀ {a} (i : a ∈ as) → nodes (p i) ≤ k) →
  nodes (K.collect as r p) ≤ collectBudget as k
collect-bound [] r p k ok = rr 5
collect-bound (a ∷ as) r p k ok = s≤ (plus≤ (s≤ (plus≤ (rr pc) (ok head)))
  (collect-bound as r (λ i → p (later i)) k (λ i → ok (later i))))

readback-bound : ∀ {Γ b} (as : List (Entry b)) r (op : K.RealAll as r Γ) k →
  (∀ {a} (i : a ∈ as) → nodes (op W.old (rep a) (supply as i)) ≤ k) →
  nodes (K.readback as r op) ≤ collectBudget as (k * 5)
readback-bound as r op k ok = collect-bound as r
  (λ {a} i → W.ded (op W.old (rep a) (supply as i))) (k * 5)
  (λ {a} i → trans≤ (C.ded-bound (op W.old (rep a) (supply as i))) (times≤ (ok i) 5))

{-# OPTIONS --safe --without-K #-}
module WitnessCost where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Witness
open import WitnessNet using (cong; trans; sym; +-assoc; +-zero; +-comm)

data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {a b} → a ≤ b → suc a ≤ suc b
infix 4 _≤_

rr : ∀ n → n ≤ n
rr zero = z≤
rr (suc n) = s≤ (rr n)

trans≤ : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
trans≤ z≤ q = z≤
trans≤ (s≤ p) (s≤ q) = s≤ (trans≤ p q)

step≤ : ∀ {a b} → a ≤ b → a ≤ suc b
step≤ z≤ = z≤
step≤ (s≤ p) = s≤ (step≤ p)

plus≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
plus≤ {b = b} z≤ q = trans≤ q (lem b _)
  where
  lem : ∀ a b → b ≤ a + b
  lem zero b = rr b
  lem (suc a) b = step≤ (lem a b)
plus≤ (s≤ p) q = s≤ (plus≤ p q)

dist : ∀ a b k → (a + b) * k ≡ a * k + b * k
dist zero b k = refl
dist (suc a) b k rewrite dist a b k = sym (+-assoc k (a * k) (b * k))

nodes : ∀ {Γ b} → Der Γ b → Nat
nodes (hyp h) = 1
nodes (ax k) = 1
nodes (p · q) = suc (nodes p + nodes q)
nodes (name p q) = suc (nodes p + nodes q)

ren-size : ∀ {Γ Δ b} (f : Incl Γ Δ) (p : Der Γ b) → nodes (rename f p) ≡ nodes p
ren-size f (hyp h) = refl
ren-size f (ax k) = refl
ren-size f (p · q) rewrite ren-size f p | ren-size f q = refl
ren-size f (name p q) rewrite ren-size f p | ren-size (lift f) q = refl

-- Counts proof constructors, including named lines, independently of the
-- size of formula labels and the representation of circuit gates.
dedMap-bound : ∀ {Γ Δ h b} (p : Der Γ b)
  (f : ∀ {a} → Γ a → Der Δ (h ⇒ a)) →
  (∀ {a} (g : Γ a) → nodes (f g) ≤ 5) →
  nodes (dedMap f p) ≤ nodes p * 5
dedMap-bound (hyp g) f ok = ok g
dedMap-bound (ax k) f ok = s≤ (s≤ (s≤ z≤))
dedMap-bound (p · q) f ok rewrite dist (nodes p) (nodes q) 5 =
  s≤ (s≤ (s≤ (step≤ (step≤ (plus≤ (dedMap-bound p f ok) (dedMap-bound q f ok))))))
dedMap-bound {Γ} {Δ} {h} (name {a} p q) f ok rewrite dist (nodes p) (nodes q) 5 =
  s≤ (step≤ (step≤ (step≤ (step≤ (plus≤ (dedMap-bound p f ok) (dedMap-bound q (extendDed f) ext-ok))))))
  where
  ext-ok : ∀ {b} (g : Extend Γ a b) → nodes (extendDed f g) ≤ 5
  ext-ok here = s≤ z≤
  ext-ok (old g) rewrite ren-size {Δ = Extend Δ (h ⇒ a)} old (f g) = ok g

ded-bound : ∀ {Γ h a} (p : Der (Extend Γ h) a) → nodes (ded p) ≤ nodes p * 5
ded-bound {Γ} {h} p = dedMap-bound p dischargeVar ok
  where
  ok : ∀ {a} (g : Extend Γ h a) → nodes (dischargeVar g) ≤ 5
  ok here = rr 5
  ok (old g) = s≤ (s≤ (s≤ z≤))

-- The higher-level proof constructor for transitivity costs five new
-- nodes: two axiom instances and three MP applications (five nodes).
compose-size : ∀ {Γ a b c} (p : Der Γ (a ⇒ b)) (q : Der Γ (b ⇒ c)) →
               nodes (compose p q) ≡ 5 + (nodes q + nodes p)
compose-size p q = refl

taggedNodes : ∀ {n Γ a} {r : Matrix n} → Tagged r Γ a → Nat
taggedNodes (ordinary h) = 1
taggedNodes (schema s) = 1
taggedNodes (tag v) = 1
taggedNodes (apply p q) = suc (taggedNodes p + taggedNodes q)
taggedNodes (letLine p q) = suc (taggedNodes p + taggedNodes q)

replay-bound : ∀ {n Γ Δ a} {r : Matrix n} (p : Tagged r Γ a) (f : Incl Γ Δ)
  (g : ∀ v → v ∈ uses p → Der Δ (neg (at r v))) (budget : Nat) →
  (∀ v i → nodes (g v i) ≤ suc budget) →
  nodes (replay p f g) ≤ taggedNodes p * suc budget
replay-bound (ordinary h) f g budget ok = s≤ z≤
replay-bound (schema s) f g budget ok = s≤ z≤
replay-bound (tag v) f g budget ok rewrite +-zero (suc budget) = ok v head
replay-bound (apply p q) f g budget ok rewrite dist (taggedNodes p) (taggedNodes q) (suc budget) =
  plus≤ (s≤ {0} {budget} z≤) (plus≤
    (replay-bound p f _ budget (λ v i → ok v (inL (uses q) i)))
    (replay-bound q f _ budget (λ v i → ok v (inR (uses p) i))))
replay-bound {Δ = Δ} (letLine {a} p q) f g budget ok rewrite dist (taggedNodes p) (taggedNodes q) (suc budget) =
  plus≤ (s≤ {0} {budget} z≤) (plus≤
    (replay-bound p f _ budget (λ v i → ok v (inL (uses q) i)))
    (replay-bound q (lift f) _ budget bound))
  where
  bound : ∀ v i → nodes (wk {h = a} (g v (inR (uses p) i))) ≤ suc budget
  bound v i rewrite ren-size {Δ = Extend Δ a} old (g v (inR (uses p) i)) = ok v (inR (uses p) i)

-- Matrix congruence traverses each node of the displayed matrix once per
-- direction. The bound counts nodes in one direction, with a three-node
-- proof of each bitwise congruence (a mux axiom applied to a hypothesis).
mcost : ∀ {n} → Matrix n → Nat
mcost (fixed a) = 5
mcost (arg i) = 3
mcost (a ⇛ b) = 3 + (mcost a + mcost b)

record Within {Γ a b} (e : Equiv Γ a b) (k : Nat) : Set where
  constructor pair
  field forward : nodes (Equiv.forth e) ≤ k
        reverse : nodes (Equiv.back e) ≤ k
open Within

through-bound : ∀ {Γ n u v} (r : Matrix n)
  (e : ∀ i → Equiv Γ (bit u i) (bit v i)) →
  (∀ i → Within (e i) 3) → Within (through {u = u} {v = v} r e) (mcost r)
through-bound (fixed a) e ok = pair (rr 5) (rr 5)
through-bound (arg i) e ok = ok i
through-bound {u = u} {v = v} (l ⇛ r) e ok with through {u = u} {v = v} l e | through {u = u} {v = v} r e | through-bound {u = u} {v = v} l e ok | through-bound {u = u} {v = v} r e ok
... | iff lf lb | iff rf rb | pair fl bl | pair fr br =
  pair (s≤ (s≤ (s≤ (plus≤ bl fr)))) (s≤ (s≤ (s≤ (plus≤ fl br))))

yes-bound : ∀ {Γ n h} (u v : Word n) i (p : Der Γ h) →
            Within (yesBits u v i p) (2 + nodes p)
yes-bound (a ▸ u) (b ▸ v) first p = pair (rr _) (rr _)
yes-bound (a ▸ u) (b ▸ v) (next i) p = yes-bound u v i p

no-bound : ∀ {Γ n h} (u v : Word n) i (p : Der Γ (neg h)) →
           Within (noBits u v i p) (2 + nodes p)
no-bound (a ▸ u) (b ▸ v) first p = pair (rr _) (rr _)
no-bound (a ▸ u) (b ▸ v) (next i) p = no-bound u v i p

times≤ : ∀ {a b} → a ≤ b → ∀ k → a * k ≤ b * k
times≤ z≤ k = z≤
times≤ (s≤ p) k = plus≤ (rr k) (times≤ p k)

leftBudget : ∀ {n} → Matrix n → Nat
leftBudget r = suc (mcost r + 1) * 5

left-bound : ∀ {Γ n} (r : Matrix n) (u v : Word n) →
             nodes (leftOK {Γ} r u v) ≤ leftBudget r
left-bound {Γ} r u v = trans≤ (ded-bound proof) (times≤
  (s≤ (plus≤ (forward (through-bound {u = u} {v = w} r e
               (λ i → yes-bound u v i h))) (rr 1))) 5)
  where
  Δ = Extend Γ (at r u)
  w = choose (at r u) u v
  h : Der Δ (at r u)
  h = hyp here
  e : ∀ i → Equiv Δ (bit u i) (bit w i)
  e i = yesBits u v i h
  proof = Equiv.forth (through {u = u} {v = w} r e) · h

tailBudget : ∀ {n} → Matrix n → Nat
tailBudget r = (3 + (leftBudget r + leftBudget r)) * 5

tail-bound : ∀ {Γ n} (r : Matrix n) (u v : Word n) →
             nodes (tailOK {Γ} r u v) ≤ tailBudget r
tail-bound {Γ} r u v =
  trans≤ (ded-bound proof₂) (times≤ (s≤ (s≤ (s≤ (plus≤ (left-bound {Θ} r u v) branch)))) 5)
  where
  Θ = Extend Γ (at r v)
  Δ = Extend Θ (neg (at r u))
  w = choose (at r u) u v
  h : Der Δ (neg (at r u))
  h = hyp here
  e : ∀ i → Equiv Δ (bit v i) (bit w i)
  e i = noBits u v i h
  proof = Equiv.forth (through {u = v} {v = w} r e) · hyp (old here)
  branch : nodes (ded proof) ≤ leftBudget r
  branch = trans≤ (ded-bound proof) (times≤ (s≤ (plus≤
    (forward (through-bound {u = v} {v = w} r e (λ i → no-bound u v i h))) (rr 1))) 5)
  proof₂ = ax cases · leftOK {Θ} r u v · ded proof

coverUnit : ∀ {n} → Matrix n → Nat
coverUnit r = 5 + (tailBudget r + leftBudget r)

left≤sum : ∀ a b → a ≤ a + b
left≤sum zero b = z≤
left≤sum (suc a) b = s≤ (left≤sum a b)
right≤sum : ∀ a b → b ≤ a + b
right≤sum zero b = rr b
right≤sum (suc a) b = step≤ (right≤sum a b)

cover-bound : ∀ {Γ n u} (r : Matrix n) (us : List (Word n)) (i : u ∈ us) →
              nodes (cover {Γ} r us i) ≤ WitnessNet.len us * coverUnit r
cover-bound {Γ} r (u ∷ us) head =
  trans≤ (left-bound {Γ} r u (select r us)) (trans≤ (right≤sum (5 + tailBudget r) (leftBudget r)) (left≤sum _ _))
cover-bound {Γ} r (u ∷ us) (later i) =
  plus≤ (rr 5) (plus≤
    (trans≤ (tail-bound {Γ} r u (select r us)) (left≤sum (tailBudget r) (leftBudget r)))
    (cover-bound {Γ} r us i))

open import Agda.Builtin.Sigma using (snd)

-- Explicit overall polynomial bound in abstract Hilbert proof nodes. P is
-- the input proof size, k its tag count, and coverUnit is affine in the
-- number of nodes of the (unfolded) matrix. Formula/circuit encodings must
-- be accounted for separately when claiming a bit-complexity bound.
extract-bound : ∀ {n Γ} (r : Matrix n) (p : Tagged r Γ bot) →
  nodes (snd (extract r p)) ≤
  2 + ((taggedNodes p * (6 + WitnessNet.len (uses p) * coverUnit r)) * 5)
extract-bound {Γ = Γ} r p = s≤ (s≤ (trans≤ (ded-bound raw) (times≤
  (replay-bound p old (refuteCandidate r us) (5 + WitnessNet.len us * coverUnit r) bound) 5)))
  where
  us = uses p
  Δ = Extend Γ (neg (at r (select r us)))
  raw : Der Δ bot
  raw = replay p old (refuteCandidate r us)
  bound : ∀ v i → nodes (refuteCandidate {Γ = Γ} r us v i) ≤ 6 + WitnessNet.len us * coverUnit r
  bound v i = plus≤ (rr 6) (cover-bound {Δ} r us i)

len-++ : ∀ {A : Set} (xs ys : List A) →
         WitnessNet.len (xs ++ ys) ≡ WitnessNet.len xs + WitnessNet.len ys
len-++ [] ys = refl
len-++ (x ∷ xs) ys = cong suc (len-++ xs ys)

tags≤nodes : ∀ {n Γ a} {r : Matrix n} (p : Tagged r Γ a) →
             WitnessNet.len (uses p) ≤ taggedNodes p
tags≤nodes (ordinary h) = z≤
tags≤nodes (schema s) = z≤
tags≤nodes (tag v) = rr 1
tags≤nodes (apply p q) rewrite len-++ (uses p) (uses q) =
  step≤ (plus≤ (tags≤nodes p) (tags≤nodes q))
tags≤nodes (letLine p q) rewrite len-++ (uses p) (uses q) =
  step≤ (plus≤ (tags≤nodes p) (tags≤nodes q))

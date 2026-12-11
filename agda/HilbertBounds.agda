{-# OPTIONS --safe --without-K #-}
module HilbertBounds where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (_∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Hilbert
open import PW using (Prop; depth; depths; _≤_; z≤; s≤; ≤refl; ≤step; ≤trans;
                     max-right; max-mono; max-bound; depth-range; impP; allP; build)
open import PWSize using (sum-mono)

-- One axiom, hypothesis or MP equals one printed line (including repeats).
lines : ∀ {Γ p} → Γ ⊢ p → Nat
lines (hyp h) = 1
lines (ax a) = 1
lines (mp f a) = suc (lines f + lines a)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

five : Nat → Nat
five zero = zero
five (suc n) = 5 + five n

five-plus : ∀ n m → five (n + m) ≡ five n + five m
five-plus zero m = refl
five-plus (suc n) m rewrite five-plus n m = refl

deduction-lines : ∀ {Γ p q} (d : (p ∷ Γ) ⊢ q) →
  lines (deduct d) ≤ five (lines d)
deduction-lines (hyp here) = ≤refl
deduction-lines (hyp (there h)) = ≤step (≤step ≤refl)
deduction-lines (ax a) = ≤step (≤step ≤refl)
deduction-lines (mp f a) rewrite five-plus (lines f) (lines a) =
  ≤step (≤step (s≤ (s≤ (s≤ (sum-mono (deduction-lines f) (deduction-lines a))))))

weaken-lines : ∀ {Γ Δ p} (k : Γ ⊆ Δ) (d : Γ ⊢ p) → lines (weaken k d) ≡ lines d
weaken-lines k (hyp h) = refl
weaken-lines k (ax a) = refl
weaken-lines k (mp f a) rewrite weaken-lines k f | weaken-lines k a = refl

-- The bound only has to cover those steps which will actually be used.
chain-lines : ∀ {Γ} (P : Nat → Prop) (base : Γ ⊢ P zero) steps n budget →
  (∀ i → suc i ≤ n → lines (steps i) ≤ budget) →
  lines (chain P base steps n) ≤ n * suc budget + lines base
chain-lines P base steps zero budget u = ≤refl
chain-lines P base steps (suc n) budget u rewrite assoc budget (n * suc budget) (lines base) =
  s≤ (sum-mono (u n ≤refl) (chain-lines P base steps n budget (λ i h → u i (≤step h))))

-- 'Fits d' checks axiom lines and hypothesis lines. At an MP the new
-- conclusion is a subformula of the implication line, as conclusion-depth
-- proves. Consequently this certificate bounds *every* formula in a proof.
data Fits (d : Nat) {Γ} : ∀ {p} → Γ ⊢ p → Set where
  H : ∀ {p h} → depth p ≤ d → Fits d (hyp {p = p} h)
  A : ∀ {p a} → depth p ≤ d → Fits d (ax {p = p} a)
  M : ∀ {p q} {f : Γ ⊢ impP p q} {a : Γ ⊢ p} →
      Fits d f → Fits d a → Fits d (mp f a)

conclusion-depth : ∀ {d Γ p} {s : Γ ⊢ p} → Fits d s → depth p ≤ d
conclusion-depth (H b) = b
conclusion-depth (A b) = b
conclusion-depth (M {p} {q} b c) = ≤trans (≤step (max-right (depth p) (depth q))) (conclusion-depth b)

fit-mono : ∀ {d e Γ p} {s : Γ ⊢ p} → d ≤ e → Fits d s → Fits e s
fit-mono le (H b) = H (≤trans b le)
fit-mono le (A b) = A (≤trans b le)
fit-mono le (M f a) = M (fit-mono le f) (fit-mono le a)

arr-depth : ∀ {p q d} → depth p ≤ d → depth q ≤ d → depth (p ⇒ q) ≤ suc d
arr-depth p q = s≤ (max-bound p q)

K-depth : ∀ {p q d} → depth p ≤ d → depth q ≤ d → depth (p ⇒ q ⇒ p) ≤ 2 + d
K-depth {p} {q} a b = arr-depth {p} {q ⇒ p} (≤step a) (arr-depth {q} {p} b a)

S-depth : ∀ {p q r d} → depth p ≤ d → depth q ≤ d → depth r ≤ d →
  depth ((p ⇒ q ⇒ r) ⇒ (p ⇒ q) ⇒ p ⇒ r) ≤ 3 + d
S-depth {p} {q} {r} a b c =
  arr-depth {p ⇒ q ⇒ r} {(p ⇒ q) ⇒ p ⇒ r}
    (arr-depth {p} {q ⇒ r} (≤step a) (arr-depth {q} {r} b c))
    (arr-depth {p ⇒ q} {p ⇒ r} (arr-depth {p} {q} a b) (arr-depth {p} {r} a c))

identity-depth : ∀ {Γ p d} → depth p ≤ d → Fits (4 + d) (identity {Γ} {p})
identity-depth {p = p} a = M (M (A (S-depth {p} {p ⇒ p} {p} (≤step a)
                                              (arr-depth {p} {p} a a) (≤step a)))
                                  (A (≤step (K-depth {p} {p ⇒ p} (≤step a) (arr-depth {p} {p} a a)))))
                             (A (≤step (≤step (K-depth {p} {p} a a))))

deduction-depth : ∀ {Γ p q d} (s : (p ∷ Γ) ⊢ q) →
  depth p ≤ d → Fits d s → Fits (4 + d) (deduct s)
deduction-depth (hyp here) ph (H h) = identity-depth ph
deduction-depth {p = p} {q} (hyp (there i)) ph (H h) =
  M (A (≤step (≤step (K-depth {q} {p} h ph)))) (H (≤step (≤step (≤step (≤step h)))))
deduction-depth {p = p} {q} (ax a) ph (A h) =
  M (A (≤step (≤step (K-depth {q} {p} h ph)))) (A (≤step (≤step (≤step (≤step h)))))
deduction-depth {p = p} (mp {p = u} {q} f s) ph (M hf hs) =
  M (M (A (≤step (S-depth {p} {u} {q} ph (conclusion-depth hs) (conclusion-depth (M hf hs)))))
       (deduction-depth f ph hf)) (deduction-depth s ph hs)

weaken-depth : ∀ {d Γ Δ p} (k : Γ ⊆ Δ) {s : Γ ⊢ p} → Fits d s → Fits d (weaken k s)
weaken-depth k (H h) = H h
weaken-depth k (A h) = A h
weaken-depth k (M f a) = M (weaken-depth k f) (weaken-depth k a)

chain-depth : ∀ {d Γ} (P : Nat → Prop) (base : Γ ⊢ P zero) steps n →
  Fits d base → (∀ i → suc i ≤ n → Fits d (steps i)) → Fits d (chain P base steps n)
chain-depth P base steps zero b u = b
chain-depth P base steps (suc n) b u =
  M (u n ≤refl) (chain-depth P base steps n b (λ i h → u i (≤step h)))

-- All n input derivations can be built independently at one common depth.
-- Collection adds one conjunction gate and at most two implication gates.
collect-depth : ∀ {Γ d} n j p (parts : (i : Fin n) → Γ ⊢ p (index j i)) →
  (∀ i → depth (p i) ≤ d) → (∀ i → Fits d (parts i)) →
  Fits (3 + d) (collect n j p parts)
collect-depth zero j p parts b h = A (s≤ z≤)
collect-depth {d = d} (suc n) j p parts b h =
  M (M (A schema) (fit-mono (≤step (≤step (≤step ≤refl))) (h fz)))
    (collect-depth n (suc j) p (λ i → parts (fs i)) b (λ i → h (fs i)))
  where
  small big : Prop
  small = allP (build n (suc j) p)
  big = allP (build (suc n) j p)
  schema : depth (p j ⇒ small ⇒ big) ≤ 3 + d
  schema = arr-depth {p j} {small ⇒ big} (≤step (≤step (b j)))
             (arr-depth {small} {big} (s≤ (depth-range n (suc j) p d b))
                                      (s≤ (depth-range (suc n) j p d b)))

project-depth : ∀ {Γ d} n j p (i : Fin n) (proof : Γ ⊢ allP (build n j p)) →
  (∀ k → depth (p k) ≤ d) → Fits (2 + d) proof → Fits (2 + d) (project n j p i proof)
project-depth {d = d} (suc n) j p fz proof b h =
  M (A (arr-depth {allP (build (suc n) j p)} {p j}
       (s≤ (depth-range (suc n) j p d b)) (≤step (b j)))) h
project-depth {d = d} (suc n) j p (fs i) proof b h =
  project-depth n (suc j) p i (mp (ax tail-and) proof) b
    (M (A (arr-depth {allP (build (suc n) j p)} {allP (build n (suc j) p)}
       (s≤ (depth-range (suc n) j p d b)) (s≤ (depth-range n (suc j) p d b)))) h)

collect-lines : ∀ {Γ} n j p (parts : (i : Fin n) → Γ ⊢ p (index j i)) b →
  (∀ i → lines (parts i) ≤ b) → lines (collect n j p parts) ≤ n * (3 + b) + 1
collect-lines zero j p parts b h = ≤refl
collect-lines (suc n) j p parts b h rewrite assoc b (n * (3 + b)) 1 =
  s≤ (s≤ (s≤ (sum-mono (h fz) (collect-lines n (suc j) p (λ i → parts (fs i)) b (λ i → h (fs i))))))

slide : ∀ x y → x + (2 + y) ≡ 2 + (x + y)
slide zero y = refl
slide (suc x) y rewrite slide x y = refl

project-lines : ∀ {Γ} n j p (i : Fin n) (x : Γ ⊢ allP (build n j p)) →
  lines (project n j p i x) ≤ n * 2 + lines x
project-lines (suc n) j p fz x = s≤ (s≤ (PWSize.≤sum-right (n * 2) (lines x)))
project-lines (suc n) j p (fs i) x with project-lines n (suc j) p i (mp (ax tail-and) x)
... | v rewrite slide (n * 2) (lines x) = v

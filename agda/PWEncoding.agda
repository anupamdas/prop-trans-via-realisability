{-# OPTIONS --safe --without-K #-}
module PWEncoding where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
import Agda.Builtin.List
open import PW
import Hilbert as H
import HilbertBounds as HB
import PWSize as Z

arity : Props → Nat
arity nilP = 0
arity (consP _ ps) = suc (arity ps)

-- A single cap is paid for every flat gate's arity and every input label.
-- The ordinary (binary) gates need no side condition.
mutual
  data Narrow (b : Nat) : Prop → Set where
    T : Narrow b yesP
    F : Narrow b noP
    V : ∀ {i} → i ≤ b → Narrow b (atomP i)
    N : ∀ {p} → Narrow b p → Narrow b (negP p)
    A : ∀ {p q} → Narrow b p → Narrow b q → Narrow b (andP p q)
    O : ∀ {p q} → Narrow b p → Narrow b q → Narrow b (orP p q)
    I : ∀ {p q} → Narrow b p → Narrow b q → Narrow b (impP p q)
    All : ∀ {ps} → arity ps ≤ b → Narrows b ps → Narrow b (allP ps)
    Any : ∀ {ps} → arity ps ≤ b → Narrows b ps → Narrow b (anyP ps)
  data Narrows (b : Nat) : Props → Set where
    nil : Narrows b nilP
    cons : ∀ {p ps} → Narrow b p → Narrows b ps → Narrows b (consP p ps)

-- For fixed depth d this is an explicit polynomial in the cap.
poly : Nat → Z.Poly
poly zero = Z.plus (Z.K 1) Z.X
poly (suc d) = Z.plus (Z.K 1) (Z.times (Z.plus (Z.K 2) Z.X) (poly d))

Budget : Nat → Nat → Nat
Budget d b = Z.value (poly d) b

unary : ∀ d b {x} → x ≤ Budget d b → suc x ≤ Budget (suc d) b
unary d b h = s≤ (≤trans h (Z.≤sum-left _ _))

binary : ∀ d b {x y} → x ≤ Budget d b → y ≤ Budget d b → suc (x + y) ≤ Budget (suc d) b
binary d b a c = s≤ (Z.sum-mono a (≤trans c (Z.≤sum-left _ _)))

pred≤ : ∀ {n m} → suc n ≤ suc m → n ≤ m
pred≤ (s≤ h) = h

mutual
  cap-size : ∀ {p b} d → Narrow b p → depth p ≤ d → Z.mass p ≤ Budget d b
  cap-size zero T _ = s≤ z≤
  cap-size (suc d) T _ = s≤ z≤
  cap-size zero F _ = s≤ z≤
  cap-size (suc d) F _ = s≤ z≤
  cap-size zero (V h) _ = s≤ h
  cap-size (suc d) (V h) dp = ≤trans (cap-size d (V h) z≤) (≤trans (≤step ≤refl) (unary d _ ≤refl))
  cap-size (suc d) (N p) (s≤ dp) = unary d _ (cap-size d p dp)
  cap-size (suc d) (A p q) (s≤ dp) = binary d _ (cap-size d p (≤trans (max-left _ _) dp)) (cap-size d q (≤trans (max-right _ _) dp))
  cap-size (suc d) (O p q) (s≤ dp) = binary d _ (cap-size d p (≤trans (max-left _ _) dp)) (cap-size d q (≤trans (max-right _ _) dp))
  cap-size (suc d) (I p q) (s≤ dp) = binary d _ (cap-size d p (≤trans (max-left _ _) dp)) (cap-size d q (≤trans (max-right _ _) dp))
  cap-size (suc d) (All fan ps) (s≤ dp) = s≤ (≤trans (spine-size d ps dp) (Z.prod-mono (≤step (≤step fan)) ≤refl))
  cap-size (suc d) (Any fan ps) (s≤ dp) = s≤ (≤trans (spine-size d ps dp) (Z.prod-mono (≤step (≤step fan)) ≤refl))

  spine-size : ∀ {ps b} d → Narrows b ps → depths ps ≤ d → Z.masses ps ≤ arity ps * Budget d b
  spine-size d nil dp = z≤
  spine-size d (cons p ps) dp = Z.sum-mono (cap-size d p (≤trans (max-left _ _) dp))
                                    (spine-size d ps (≤trans (max-right _ _) dp))

-- The number of *symbols* in a printed proof, charging a unary subscript to
-- each propositional letter. It includes the conclusion of every MP.
proofMass : ∀ {Γ p} → Γ H.⊢ p → Nat
proofMass {p = p} (H.hyp _) = Z.mass p
proofMass {p = p} (H.ax _) = Z.mass p
proofMass {p = p} (H.mp f a) = Z.mass p + (proofMass f + proofMass a)

data Labels (b : Nat) : ∀ {Γ p} → Γ H.⊢ p → Set where
  hypL : ∀ {Γ p} {i : p H.∈ Γ} → Narrow b p → Labels b (H.hyp i)
  ax : ∀ {Γ p} {a : H.Ax p} → Narrow b p → Labels b (H.ax {Γ} a)
  mp : ∀ {Γ p q} {f : Γ H.⊢ (p H.⇒ q)} {a : Γ H.⊢ p} →
       Labels b f → Labels b a → Labels b (H.mp f a)

last-label : ∀ {Γ p b} {d : Γ H.⊢ p} → Labels b d → Narrow b p
last-label (hypL w) = w
last-label (ax w) = w
last-label (mp f _) with last-label f
... | I _ q = q

distrib : ∀ a b c → (a + b) * c ≡ a * c + b * c
distrib zero b c = refl
distrib (suc a) b c rewrite distrib a b c | HB.assoc c (a * c) (b * c) = refl

proof-bound : ∀ {Γ p b d} {π : Γ H.⊢ p} → HB.Fits d π → Labels b π →
              proofMass π ≤ HB.lines π * Budget d b
proof-bound (HB.H height) (hypL width) = ≤trans (cap-size _ width height) (Z.≤sum-left _ 0)
proof-bound (HB.A height) (ax width) = ≤trans (cap-size _ width height) (Z.≤sum-left _ 0)
proof-bound {b = b} {d} {π = H.mp f a} tall@(HB.M hf ha) wide@(mp wf wa)
  rewrite distrib (HB.lines f) (HB.lines a) (Budget d b) =
    Z.sum-mono (cap-size d (last-label wide) (HB.conclusion-depth tall))
               (Z.sum-mono (proof-bound hf wf) (proof-bound ha wa))

mutual
  narrow-mono : ∀ {b c p} → b ≤ c → Narrow b p → Narrow c p
  narrow-mono h T = T
  narrow-mono h F = F
  narrow-mono h (V j) = V (≤trans j h)
  narrow-mono h (N p) = N (narrow-mono h p)
  narrow-mono h (A p q) = A (narrow-mono h p) (narrow-mono h q)
  narrow-mono h (O p q) = O (narrow-mono h p) (narrow-mono h q)
  narrow-mono h (I p q) = I (narrow-mono h p) (narrow-mono h q)
  narrow-mono h (All u ps) = All (≤trans u h) (narrows-mono h ps)
  narrow-mono h (Any u ps) = Any (≤trans u h) (narrows-mono h ps)
  narrows-mono : ∀ {b c ps} → b ≤ c → Narrows b ps → Narrows c ps
  narrows-mono h nil = nil
  narrows-mono h (cons p ps) = cons (narrow-mono h p) (narrows-mono h ps)

labels-mono : ∀ {b c Γ p} {d : Γ H.⊢ p} → b ≤ c → Labels b d → Labels c d
labels-mono le (hypL w) = hypL (narrow-mono le w)
labels-mono le (ax w) = ax (narrow-mono le w)
labels-mono le (mp f a) = mp (labels-mono le f) (labels-mono le a)

K-narrow : ∀ {b p q} → Narrow b p → Narrow b q → Narrow b (p H.⇒ q H.⇒ p)
K-narrow p q = I p (I q p)

S-narrow : ∀ {b p q r} → Narrow b p → Narrow b q → Narrow b r →
           Narrow b ((p H.⇒ q H.⇒ r) H.⇒ (p H.⇒ q) H.⇒ p H.⇒ r)
S-narrow p q r = I (I p (I q r)) (I (I p q) (I p r))

id-labels : ∀ {b p Γ} → Narrow b p → Labels b (H.identity {Γ} {p})
id-labels p = mp (mp (ax (S-narrow p (I p p) p)) (ax (K-narrow p (I p p)))) (ax (K-narrow p p))

deduct-labels : ∀ {b Γ p q} {d : (p Agda.Builtin.List.∷ Γ) H.⊢ q} →
                Narrow b p → Labels b d → Labels b (H.deduct d)
deduct-labels {d = H.hyp H.here} p (hypL w) = id-labels p
deduct-labels {d = H.hyp (H.there _)} p (hypL w) = mp (ax (K-narrow w p)) (hypL w)
deduct-labels {d = H.ax a} p (ax w) = mp (ax (K-narrow w p)) (ax w)
deduct-labels {d = H.mp f a} p both@(mp wf wa) =
  mp (mp (ax (S-narrow p (last-label wa) (last-label both))) (deduct-labels p wf)) (deduct-labels p wa)

weaken-labels : ∀ {b Γ Δ p} (inc : Γ H.⊆ Δ) {d : Γ H.⊢ p} → Labels b d → Labels b (H.weaken inc d)
weaken-labels inc (hypL p) = hypL p
weaken-labels inc (ax p) = ax p
weaken-labels inc (mp f a) = mp (weaken-labels inc f) (weaken-labels inc a)

chain-labels : ∀ {b Γ} (p : Nat → Prop) (base : Γ H.⊢ p zero) steps n →
   Labels b base → (∀ i → suc i ≤ n → Labels b (steps i)) → Labels b (H.chain p base steps n)
chain-labels p base steps zero a f = a
chain-labels p base steps (suc n) a f =
  mp (f n ≤refl) (chain-labels p base steps n a (λ i h → f i (≤step h)))

arity-range : ∀ n j f → arity (build n j f) ≡ n
arity-range zero j f = refl
arity-range (suc n) j f rewrite arity-range n (suc j) f = refl

range-labels : ∀ {b} n j p → ((i : H.Fin n) → Narrow b (p (H.index j i))) →
               Narrows b (build n j p)
range-labels zero j p f = nil
range-labels (suc n) j p f = cons (f H.fz) (range-labels n (suc j) p (λ i → f (H.fs i)))

flat-label : ∀ {b} n j p → n ≤ b → ((i : H.Fin n) → Narrow b (p (H.index j i))) →
             Narrow b (allP (build n j p))
flat-label n j p room f = All ar (range-labels n j p f)
  where
    ar : arity (build n j p) ≤ _
    ar rewrite arity-range n j p = room

collect-labels : ∀ {b Γ} n j p (parts : (i : H.Fin n) → Γ H.⊢ p (H.index j i)) →
                 n ≤ b → (∀ i → Labels b (parts i)) → Labels b (H.collect n j p parts)
collect-labels zero j p parts room f = ax (All z≤ nil)
collect-labels (suc n) j p parts room f =
  mp (mp (ax (I (last-label (f H.fz)) (I small large))) (f H.fz))
    (collect-labels n (suc j) p (λ i → parts (H.fs i)) (≤trans (≤step ≤refl) room) (λ i → f (H.fs i)))
  where
    large = flat-label (suc n) j p room (λ i → last-label (f i))
    small = flat-label n (suc j) p (≤trans (≤step ≤refl) room) (λ i → last-label (f (H.fs i)))

project-labels : ∀ {b Γ} n j p (i : H.Fin n) {d : Γ H.⊢ allP (build n j p)} →
                 n ≤ b → ((k : H.Fin n) → Narrow b (p (H.index j k))) → Labels b d →
                 Labels b (H.project n j p i d)
project-labels (suc n) j p H.fz room f v = mp (ax (I (last-label v) (f H.fz))) v
project-labels (suc n) j p (H.fs i) room f v =
  project-labels n (suc j) p i smaller (λ i → f (H.fs i))
    (mp (ax (I (last-label v) (flat-label n (suc j) p smaller (λ k → f (H.fs k))))) v)
  where smaller = ≤trans (≤step ≤refl) room

positive : ∀ p → 1 ≤ Z.mass p
positive yesP = s≤ z≤
positive noP = s≤ z≤
positive (atomP i) = s≤ z≤
positive (negP p) = s≤ z≤
positive (andP p q) = s≤ z≤
positive (orP p q) = s≤ z≤
positive (impP p q) = s≤ z≤
positive (allP ps) = s≤ z≤
positive (anyP ps) = s≤ z≤

arity-masses : ∀ ps → arity ps ≤ Z.masses ps
arity-masses nilP = z≤
arity-masses (consP p ps) = Z.sum-mono (positive p) (arity-masses ps)

mutual
  own-mass : ∀ p → Narrow (Z.mass p) p
  own-mass yesP = T
  own-mass noP = F
  own-mass (atomP i) = V (≤step ≤refl)
  own-mass (negP p) = N (narrow-mono (≤step ≤refl) (own-mass p))
  own-mass (andP p q) = A (narrow-mono (≤step (Z.≤sum-left _ _)) (own-mass p))
                          (narrow-mono (≤step (Z.≤sum-right _ _)) (own-mass q))
  own-mass (orP p q) = O (narrow-mono (≤step (Z.≤sum-left _ _)) (own-mass p))
                         (narrow-mono (≤step (Z.≤sum-right _ _)) (own-mass q))
  own-mass (impP p q) = I (narrow-mono (≤step (Z.≤sum-left _ _)) (own-mass p))
                          (narrow-mono (≤step (Z.≤sum-right _ _)) (own-mass q))
  own-mass (allP ps) = All (≤step (arity-masses ps)) (narrows-mono (≤step ≤refl) (own-masses ps))
  own-mass (anyP ps) = Any (≤step (arity-masses ps)) (narrows-mono (≤step ≤refl) (own-masses ps))
  own-masses : ∀ ps → Narrows (Z.masses ps) ps
  own-masses nilP = nil
  own-masses (consP p ps) = cons (narrow-mono (Z.≤sum-left _ _) (own-mass p))
                                 (narrows-mono (Z.≤sum-right _ _) (own-masses ps))

narrow-from-mass : ∀ {b} p → Z.mass p ≤ b → Narrow b p
narrow-from-mass p le = narrow-mono le (own-mass p)

{-# OPTIONS --safe --without-K #-}
module WitnessSource where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ)
open import Witness
import WitnessReal as W

-- A Hilbert calculus after symbolic interpretation of terms. Universal
-- binders range over a specified small type (in particular circuit words).
-- Additional arithmetic axioms enter by an explicitly supplied realiser.
data Ty : Set₁ where
  ground : F → Ty
  _⊃_ : Ty → Ty → Ty
  every : (D : Set) → (D → Ty) → Ty
infixr 10 _⊃_

⊥' : Ty
⊥' = ground bot

¬'_ : Ty → Ty
¬' A = A ⊃ ⊥'

record Up (A : Set) : Set₁ where
  constructor up
  field down : A
open Up

Real : Ty → Ctx → Set₁
Real (ground a) Γ = Up (Der Γ a)
Real (A ⊃ B) Γ = ∀ {Δ} → Incl Γ Δ → Real A Δ → Real B Δ
Real (every D B) Γ = ∀ {Δ} → Incl Γ Δ → (x : D) → Real (B x) Δ


weaken : ∀ A {Γ Δ} → Incl Γ Δ → Real A Γ → Real A Δ
weaken (ground p) i (up d) = up (rename i d)
weaken (A ⊃ B) i f j x = f (λ {a} z → j {a} (i {a} z)) x
weaken (every D B) i f j x = f (λ {a} z → j {a} (i {a} z)) x

stability : ∀ A {Γ} → Real (¬' (¬' A)) Γ → Real A Γ
stability (ground a) nn = up
  (ax DN · ded (down (nn old (λ j c → up (hyp (j here) · down c)))))
stability (A ⊃ B) nn i a = stability B (λ j h →
  nn (λ {a} z → j {a} (i {a} z)) (λ k f → h k (f (λ g → g) (weaken A (λ {a} z → k {a} (j {a} z)) a))))
stability (every D B) nn i v = stability (B v) (λ j h →
  nn (λ {a} z → j {a} (i {a} z)) (λ k f → h k (f (λ g → g) v)))

NP : ∀ {n} → Matrix n → Ty
NP {n} r = ¬' (every (Word n) (λ v → ¬' (ground (at r v))))

downNP : ∀ {n Γ} (r : Matrix n) → Real (NP r) Γ → W.Negative r Γ
downNP r e i h = down (e i (λ j u k x → up (h j u k (down x))))

upNP : ∀ {n Γ} (r : Matrix n) → W.Negative r Γ → Real (NP r) Γ
upNP r e i h = up (e i (λ j u k x → down (h j u k (up x))))

PIND : ∀ {b} → (List F → Matrix b) → Ty
PIND r = NP (r []) ⊃
         every F (λ d → every (List F) (λ xs → NP (r xs) ⊃ NP (r (d ∷ xs)))) ⊃
         every (List F) (λ xs → NP (r xs))

pind : ∀ {b Γ} (r : List F → Matrix b) → Real (PIND r) Γ
pind r i base j step k xs =
  upNP (r xs) (W.inductionRealiser r
    (downNP (r []) (weaken (NP (r [])) (λ {a} z → k {a} (j {a} z)) base))
    (λ d ys h ih → downNP (r (d ∷ ys)) (step (λ {a} z → h {a} (k {a} z)) d (λ z → z) ys (λ z → z) (upNP (r ys) ih)))
    xs)

data Proof : Ty → Set₁ where
  K' : ∀ {A B} → Proof (A ⊃ B ⊃ A)
  S' : ∀ {A B C} → Proof ((A ⊃ B ⊃ C) ⊃ (A ⊃ B) ⊃ A ⊃ C)
  DN' : ∀ {A} → Proof ((¬' (¬' A)) ⊃ A)
  MP : ∀ {A B} → Proof (A ⊃ B) → Proof A → Proof B
  generalise : ∀ {D B} → ((x : D) → Proof (B x)) → Proof (every D B)
  instantiate : ∀ {D B} (x : D) → Proof (every D B ⊃ B x)
  dist : ∀ {D A B} → Proof (every D (λ x → A ⊃ B x) ⊃ A ⊃ every D B)
  binaryInduction : ∀ {b} (r : List F → Matrix b) → Proof (PIND r)
  interpretedAxiom : ∀ {A} → (∀ {Γ} → Real A Γ) → Proof A

interpret : ∀ {A} → Proof A → ∀ {Γ} → Real A Γ
interpret (K' {A}) i a j b = weaken A j a
interpret (S' {A} {B}) i f j g k a =
  f (λ {a} z → k {a} (j {a} z)) a (λ h → h) (g k a)
interpret (DN' {A}) i nn = stability A nn
interpret (MP f p) = interpret f (λ h → h) (interpret p)
interpret (generalise t) i x = interpret (t x)
interpret (instantiate x) i f = f (λ h → h) x
interpret (dist {A = A}) i f j a k x = f (λ {a} z → k {a} (j {a} z)) x (λ h → h) (weaken A k a)
interpret (binaryInduction r) = pind r
interpret (interpretedAxiom v) = v

-- Uniform as a function of a symbolic parameter: the certificate is an
-- ordinary propositional Hilbert derivation under the empty context.
witnessTheorem : ∀ {D b} (r : D → Matrix b) →
  Proof (every D (λ x → NP (r x))) →
  (x : D) → Σ (Word b) (λ w → Der Empty (at (r x) w))
witnessTheorem {D} r p x =
  W.readExists (r x) (downNP (r x) (interpret p {Empty} (λ h → h) x))

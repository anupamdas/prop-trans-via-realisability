{-# OPTIONS --safe --without-K #-}
module HilbertSource where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
import PW
open PW using (Env; extend)
open import Hilbert

-- A judgement is open in a numerical environment. Each constructor has
-- finitely many subproofs. In particular genRule has ONE subproof, in
-- an extended variable context; there is no infinitary omega-rule.
Judgement = Env → F
Context = List Judgement

infixr 12 _implies_
_implies_ : Judgement → Judgement → Judgement
(A implies B) ρ = A ρ ⊃ B ρ

tail : Env → Env
tail ρ k = ρ (suc k)

liftJ : Judgement → Judgement
liftJ A ρ = A (tail ρ)

liftΓ : Context → Context
liftΓ [] = []
liftΓ (A ∷ Γ) = liftJ A ∷ liftΓ Γ

forallJ : Judgement → Judgement
forallJ A ρ = every (λ n → A (extend n ρ))

embedJ : PW.Formula → Judgement
embedJ = embed

indJ : PW.Formula → Judgement
indJ B ρ = let A = λ i → embed B (extend i ρ)
           in A zero ⊃ every (λ i → A i ⊃ A (suc i)) ⊃ every A

-- Ax₀ is a signature of extra nonlogical axiom instances. The logical
-- soundness theorem explicitly requires an interpretation of that signature.
data Proof (Ax₀ : Judgement → Set) : Context → Judgement → Set₁ where
  assume : ∀ {Γ A} → A ∈ Γ → Proof Ax₀ Γ A
  kRule : ∀ {Γ} (A B : Judgement) → Proof Ax₀ Γ (A implies B implies A)
  sRule : ∀ {Γ} (A B C : Judgement) →
    Proof Ax₀ Γ ((A implies B implies C) implies (A implies B) implies A implies C)
  dneRule : ∀ {Γ} (A : Judgement) → Proof Ax₀ Γ (λ ρ → neg (neg (A ρ)) ⊃ A ρ)
  instRule : ∀ {Γ} (A : Judgement) (t : PW.Term) →
    Proof Ax₀ Γ (forallJ A implies (λ ρ → A (extend (PW.evalT t ρ) ρ)))
  distRule : ∀ {Γ} (A B : Judgement) →
    Proof Ax₀ Γ (forallJ (liftJ A implies B) implies A implies forallJ B)
  mpRule : ∀ {Γ A B} → Proof Ax₀ Γ (A implies B) → Proof Ax₀ Γ A → Proof Ax₀ Γ B
  genRule : ∀ {Γ A} → Proof Ax₀ (liftΓ Γ) A → Proof Ax₀ Γ (forallJ A)
  indRule : ∀ {Γ} (B : PW.Formula) → Proof Ax₀ Γ (indJ B)
  arithmetic : ∀ {Γ} (B : PW.Formula) →
    ((ρ : Env) → PW.translate B ρ ≡ PW.yesP) → Proof Ax₀ Γ (embedJ B)
  nonlogical : ∀ {Γ A} → Ax₀ A → Proof Ax₀ Γ A

Hypotheses : Context → Env → List PW.Prop → Set
Hypotheses Γ ρ Δ = ∀ {A} → A ∈ Γ → Real (A ρ) Δ

raiseHyps : ∀ {Γ ρ Δ Θ} → Δ ⊆ Θ → Hypotheses Γ ρ Δ → Hypotheses Γ ρ Θ
raiseHyps {ρ = ρ} i h {A} u = future (A ρ) i (h u)

liftHyps : ∀ {Γ ρ Δ} n → Hypotheses Γ ρ Δ → Hypotheses (liftΓ Γ) (extend n ρ) Δ
liftHyps {Γ = a ∷ Γ} n h here = h here
liftHyps {Γ = a ∷ Γ} n h (there u) = liftHyps {Γ = Γ} n (λ i → h (there i)) u

trueProof : ∀ {p Δ} → p ≡ PW.yesP → Δ ⊢ p
trueProof refl = ax truth

AxiomInterpretation : (Judgement → Set) → Set
AxiomInterpretation Ax₀ = ∀ {A} → Ax₀ A → (ρ : Env) → ∀ {Δ} → Real (A ρ) Δ

derive : ∀ {Ax₀ Γ A} → AxiomInterpretation Ax₀ → Proof Ax₀ Γ A →
  (ρ : Env) → ∀ {Δ} → Hypotheses Γ ρ Δ → Real (A ρ) Δ
derive T (assume a) ρ h = h a
derive T (kRule A B) ρ h i a j b = future (A ρ) j a
derive T (sRule A B C) ρ h i f j g k a =
  f (j then k) a same (g k a)
derive T (dneRule A) ρ h i nn = stable (A ρ) nn
derive T (instRule A t) ρ h i f = f same (PW.evalT t ρ)
derive T (distRule A B) ρ h i f j a k n = f (j then k) n same (future (A ρ) k a)
derive T (mpRule f a) ρ h = derive T f ρ h same (derive T a ρ h)
derive T (genRule {Γ} d) ρ h i n =
  derive T d (extend n ρ) (liftHyps {Γ = Γ} n (raiseHyps i h))
derive T (indRule B) ρ h i base j step =
  induct (λ n → embed B (extend n ρ)) (λ n → PW.translate B (extend n ρ))
         (λ n → bounded B (extend n ρ)) (future (embed B (extend zero ρ)) j base) step
derive T (arithmetic B t) ρ h = reflect (bounded B ρ) (trueProof (t ρ))
derive T (nonlogical a) ρ h = T a ρ

emptyHyps : ∀ {ρ Δ} → Hypotheses [] ρ Δ
emptyHyps ()

-- The executable output is a constructor tree of genuine Hilbert axioms
-- and MP. Middle formulas in the input need not be bounded.
compile : ∀ {Ax₀} → AxiomInterpretation Ax₀ → (B : PW.Formula) →
  Proof Ax₀ [] (forallJ (embedJ B)) → (n : Nat) → [] ⊢ PW.run B n
compile T B d n = readback (bounded B (PW.input n))
  (derive T d (λ _ → zero) emptyHyps same n)

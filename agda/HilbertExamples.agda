{-# OPTIONS --safe --without-K #-}
module HilbertExamples where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([])
open import Agda.Builtin.String using (String)
open import Hilbert
open import HilbertSource
open import HilbertTrace using (renderProof)
import PW

-- No extra nonlogical axioms are needed in this example.
data EmptyTheory (A : Judgement) : Set where

noAxiom : AxiomInterpretation EmptyTheory
noAxiom ()

idProof : ∀ {T Γ} (A : Judgement) → Proof T Γ (A implies A)
idProof A = mpRule (mpRule (sRule A (A implies A) A)
                   (kRule A (A implies A))) (kRule A A)

body : PW.Formula
body = PW.imp (PW.rel (PW.var zero)) (PW.rel (PW.var zero))

-- A small example deliberately proved by induction in order to expose
-- the unbounded middle formula ∀i.(B(i) → B(i+1)) and its interpretation.
-- The step's antecedent is unused, since B(i+1) is an identity.
example : Proof EmptyTheory [] (forallJ (embedJ body))
example = mpRule (mpRule (indRule body) (idProof (λ _ → ground (PW.atomP zero))))
                 (genRule (mpRule (kRule next prev) (idProof nextAtom)))
  where
    nextAtom : Judgement
    nextAtom ρ = ground (PW.atomP (suc (ρ zero)))
    next prev : Judgement
    next = nextAtom implies nextAtom
    prev = λ ρ → let a = ground (PW.atomP (ρ zero)) in a ⊃ a

inductionProof : ∀ n → [] ⊢ PW.run body n
inductionProof = compile noAxiom body example

inductionTrace : Nat → String
inductionTrace n = renderProof (inductionProof n)

trace : ∀ {p} → [] ⊢ p → String
trace = renderProof

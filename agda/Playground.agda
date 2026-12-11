{-# OPTIONS --safe --without-K --erasure #-}
module Playground where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primShowNat)
import Input as I
import ProofInput as Q
open Q using (_++_; Result; good; bad)
open import Adapter
import PW
import Cook
import CookShared
import ProofCook
import ProofPW
import HilbertExamples
import WitnessArithmeticDemo
import WitnessInput
import WitnessDemo
import PWScript

formula : Mode → Nat → I.Form → Result String
formula m n a with allowed m a
... | false = bad "The formula uses a symbol outside the selected arithmetic language."
formula pw n a | true = good (PW.render (PW.run (pwFormula a) n))
formula cook n a | true = good (Cook.render (CookShared.compileShared n (cookFormula a)))

allAllowed : Mode → List I.Form → Bool
allAllowed m [] = true
allAllowed m (a ∷ as) = both (allowed m a) (allAllowed m as)

emit : Mode → Nat → Q.Checked → Result String
emit m n (Q.checked [] d) = bad "Empty proof."
emit m n (Q.checked (a ∷ Γ) d) with allAllowed m (a ∷ Γ)
... | false = bad "A proof line uses a symbol outside the selected arithmetic language."
emit pw n (Q.checked (a ∷ Γ) d) | true = good (HilbertExamples.trace (ProofPW.compile n d))
emit cook n (Q.checked (a ∷ Γ) d) | true = good (ProofCook.render n d)

proof : Mode → Nat → List Q.Command → Result String
proof m n cs with Q.check cs
... | bad message = bad message
... | good d = emit m n d

inductionDemo = HilbertExamples.inductionTrace

witnessDemo = WitnessDemo.run

arithmeticProof = PWScript.run

copyWitness = WitnessArithmeticDemo.run

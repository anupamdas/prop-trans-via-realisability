{-# OPTIONS --safe --without-K #-}
module WitnessArithmeticDemo where

import Witness as W
import WitnessNet as N
import WitnessIdentity as Example
import Cook as C
import WitnessCook as B
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (fst)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)
open W using (Fin; first; next)
infixr 3 _&_
_&_ = primStringAppend

index : ∀ {n} → Fin n → Nat
index first = 0
index (next i) = suc (index i)

wire : ∀ {n} → Fin n → String
wire {n} i = "g" & primShowNat (n - suc (index i))

gate : ∀ {n} → N.Gate n → String
gate (N.source N.low) = "0"
gate (N.source N.high) = "1"
gate (N.source (N.pin i)) = "x[" & primShowNat i & "]"
gate (N.imp i j) = "(" & wire i & " → " & wire j & ")"
gate (N.cond i j k) = "if(" & wire i & ", " & wire j & ", " & wire k & ")"

comma : List String → String
comma [] = ""
comma (x ∷ []) = x
comma (x ∷ y ∷ ys) = x & ", " & comma (y ∷ ys)

-- Limit the displayed listing while computing the actual net and count
-- completely. Selected output wires are always reported separately.
showPrefix : ∀ {n b} → Nat → N.Net n b → String
showPrefix zero p = ""
showPrefix (suc k) (N.out o) = ""
showPrefix {n} (suc k) (N.put g p) = "g" & primShowNat n & " = " & gate g & "\n" & showPrefix k p

outputs : ∀ {n b} → N.Net n b → String
outputs {b = b} (N.out o) = comma (B.tab b (λ i → wire (o i)))
outputs (N.put g p) = outputs p

render : ∀ {b} → Nat → N.Net 0 b → String
render n net =
  "Arithmetic theorem\n  ∀x ∃y ≤ x. y = x\n\n" &
     "Source proof\n  1. At y = x, prove y ≤ x and y = x by ripple-borrow and bitwise reflexivity.\n" &
     "  2. Apply bounded witness introduction.\n  3. Generalise over x.\n\n" &
     "Witness width: " & primShowNat n & "\n" &
     "Extracted gates: " & primShowNat (N.size net) & "\n" &
     "Output wires (least-significant bit first): [" & outputs net & "]\n\n" &
     "Gate listing (first 80 gates)\n" & showPrefix 80 net

run : Nat → String
run n = render n (fst (Example.compileCopy (C.map W.letter (C.indices 0 n))))

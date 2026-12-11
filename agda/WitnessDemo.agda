{-# OPTIONS --safe --without-K #-}
module WitnessDemo where

open import Witness
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)
open import Agda.Builtin.Sigma using (fst; snd; _,_)

infixr 2 _&_
_&_ = primStringAppend

showF : F → String
showF bot = "⊥"
showF (letter n) = "p_" & primShowNat n
showF (a ⇒ bot) = "¬(" & showF a & ")"
showF (a ⇒ b) = "(" & showF a & " → " & showF b & ")"
showF (mux h a b) = "if(" & showF h & ", " & showF a & ", " & showF b & ")"

showWord : ∀ {n} → Word n → String
showWord ε = ""
showWord (x ▸ ε) = showF x
showWord (x ▸ y ▸ xs) = showF x & ", " & showWord (y ▸ xs)

showUses : ∀ {n} → List (Word n) → String
showUses [] = ""
showUses (v ∷ vs) = "  [" & showWord v & "]\n" & showUses vs

record Trace : Set where
  constructor trace
  field
    lastLine : Nat
    resultLine : Nat
    lines : List String
open Trace

emit : String → Trace → Trace
emit s (trace n i xs) = trace (suc n) (suc n)
  ((primShowNat (suc n) & ". " & s & "\n") ∷ xs)

label : ∀ {a} → Axiom a → String
label K = "K"
label S = "S"
label DN = "DNE"
label cases = "CASES"
label zipImp = "IMPLICATION CONGRUENCE"
label yes₁ = "MUX YES ELIM"
label yes₂ = "MUX YES INTRO"
label no₁ = "MUX NO ELIM"
label no₂ = "MUX NO INTRO"

lineFor : ∀ {Γ a} → Der Γ a → (∀ {b} → Γ b → Nat) → Trace → Trace
lineFor (hyp g) ρ (trace n i xs) = trace n (ρ g) xs
lineFor {a = a} (ax k) ρ t = emit (label k & "  " & showF a) t
lineFor {a = a} (f · p) ρ t with lineFor f ρ t
... | ff with lineFor p ρ ff
...   | pp = emit ("MP " & primShowNat (resultLine ff) & " " &
             primShowNat (resultLine pp) & "  " & showF a) pp
lineFor {Γ} (name {a} p q) ρ t with lineFor p ρ t
... | pp = lineFor q ext pp
  where
  ext : ∀ {b} → Extend Γ a b → Nat
  ext here = resultLine pp
  ext (old g) = ρ g

joinReverse : List String → String → String
joinReverse [] acc = acc
joinReverse (s ∷ ss) acc = joinReverse ss (s & acc)

lastFew : Nat → List String → List String
lastFew zero xs = []
lastFew (suc k) [] = []
lastFew (suc k) (s ∷ ss) = s ∷ lastFew k ss

bool : Bool → String
bool false = "false"
bool true = "true"

run : Nat → String
run n with extract oneBit (complements n)
... | w , p with lineFor p (λ ()) (trace 0 0 [])
...   | tr =
  "Matrix: R(y) = y₀, with y a one-bit word.\n\n" &
  "Tagged refutation: take ¬R([¬p_" & primShowNat n & "]) and ¬R([p_" &
  primShowNat n & "]); modus ponens yields ⊥.\n\n" &
  "Recorded candidate words\n" & showUses (uses (complements n)) & "\n" &
  "Extracted selector\n  W = [" & showWord w & "]\n\n" &
  "Evaluation of R(W)\n  p_" & primShowNat n & " = 0: " &
  bool (eval (λ _ → false) (at oneBit w)) & "\n  p_" & primShowNat n &
  " = 1: " & bool (eval (λ _ → true) (at oneBit w)) & "\n\n" &
  "Frege certificate: " & primShowNat (lastLine tr) & " lines; conclusion on line " &
  primShowNat (resultLine tr) & ". Final six lines:\n" & joinReverse (lastFew 6 (lines tr)) ""

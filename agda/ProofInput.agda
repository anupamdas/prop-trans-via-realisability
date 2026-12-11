{-# OPTIONS --safe --without-K #-}
module ProofInput where

open import Input
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- Line references in the external language are one-based. Contexts are
-- stored newest first, so previously derived lines are shared by reference.
data Command : Set where
  K : Form → Form → Command
  S : Form → Form → Form → Command
  ID DNE : Form → Command
  REFL : Term → Command
  MP : Nat → Nat → Command

data At (A : Form) : List Form → Set where
  here : ∀ {Γ} → At A (A ∷ Γ)
  there : ∀ {B Γ} → At A Γ → At A (B ∷ Γ)

kForm : Form → Form → Form
kForm a b = imp a (imp b a)
sForm : Form → Form → Form → Form
sForm a b c = imp (imp a (imp b c)) (imp (imp a b) (imp a c))

data Rule (Γ : List Form) : Form → Set where
  axK : ∀ a b → Rule Γ (kForm a b)
  axS : ∀ a b c → Rule Γ (sForm a b c)
  identity : ∀ a → Rule Γ (imp a a)
  doubleNegation : ∀ a → Rule Γ (imp (neg (neg a)) a)
  reflexivity : ∀ t → Rule Γ (eq t t)
  apply : ∀ {a b} → At (imp a b) Γ → At a Γ → Rule Γ b

data Derivation : List Form → Set where
  empty : Derivation []
  extend : ∀ {Γ a} → Derivation Γ → Rule Γ a → Derivation (a ∷ Γ)

lookup : (Γ : List Form) → Nat → Maybe (Σ Form (λ a → At a Γ))
lookup [] i = nothing
lookup (a ∷ Γ) zero = just (a , here)
lookup (a ∷ Γ) (suc i) with lookup Γ i
... | nothing = nothing
... | just (b , p) = just (b , there p)

-- Countdown rejects zero and forward references, including after truncating subtraction.
position : Nat → Nat → Maybe Nat
position n zero = nothing
position zero (suc j) = nothing
position (suc n) (suc zero) = just n
position (suc n) (suc (suc j)) = position n (suc j)

get : (Γ : List Form) → Nat → Nat → Maybe (Σ Form (λ a → At a Γ))
get Γ n i with position n i
... | nothing = nothing
... | just j = lookup Γ j

infixr 5 _++_
_++_ = primStringAppend

data Result (A : Set) : Set where
  good : A → Result A
  bad : String → Result A

step : ∀ Γ → Nat → Command → Result (Σ Form (Rule Γ))
step Γ n (K a b) = good (_ , axK a b)
step Γ n (S a b c) = good (_ , axS a b c)
step Γ n (ID a) = good (_ , identity a)
step Γ n (DNE a) = good (_ , doubleNegation a)
step Γ n (REFL t) = good (_ , reflexivity t)
step Γ n (MP i j) with get Γ n i | get Γ n j
... | nothing | _ = bad ("invalid implication reference " ++ primShowNat i)
... | just _ | nothing = bad ("invalid antecedent reference " ++ primShowNat j)
... | just (imp a b , p) | just (c , q) with same a c
...   | just refl = good (b , apply p q)
...   | nothing = bad "modus ponens antecedents differ"
step Γ n (MP i j) | just _ | just _ = bad "first reference must prove an implication"

record Checked : Set where
  constructor checked
  field conclusions : List Form
        derivation : Derivation conclusions

checkFrom : ∀ Γ → Derivation Γ → Nat → List Command → Result Checked
checkFrom Γ d n [] = good (checked Γ d)
checkFrom Γ d n (cmd ∷ cmds) with step Γ n cmd
... | bad why = bad ("Line " ++ primShowNat (suc n) ++ ": " ++ why)
... | good (a , p) = checkFrom (a ∷ Γ) (extend d p) (suc n) cmds

check : List Command → Result Checked
check [] = bad "Enter at least one proof line."
check (c ∷ cs) = checkFrom [] empty zero (c ∷ cs)

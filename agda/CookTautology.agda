{-# OPTIONS --safe --without-K #-}
module CookTautology where

import Witness as W
open W using (Ctx; F; bot; letter; _⇒_; mux; Der; _·_; Incl; Extend; here; old;
             neg; ded; rename; wk; ax; hyp; ident; compose; _→ᵇ_; ifᵇ; _∈_; head; later; _++_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

Signed : Ctx → F → Bool → Set
Signed Γ a true = Der Γ a
Signed Γ a false = Der Γ (neg a)

exf : ∀ {Γ a} → Der Γ (bot ⇒ a)
exf = ded (ax W.DN · ded (hyp (old here)))

→sign : ∀ {Γ a b} x y → Signed Γ a x → Signed Γ b y → Signed Γ (a ⇒ b) (x →ᵇ y)
→sign false y x* y* = compose x* exf
→sign true true x* y* = W.under y*
→sign true false x* y* = ded (wk y* · (hyp here · wk x*))

muxSign : ∀ {Γ h a b} g x y → Signed Γ h g → Signed Γ a x → Signed Γ b y →
  Signed Γ (mux h a b) (ifᵇ g x y)
muxSign true true y h a b = ax W.yes₂ · h · a
muxSign true false y h a b = compose (ax W.yes₁ · h) a
muxSign false x true h a b = ax W.no₂ · h · b
muxSign false x false h a b = compose (ax W.no₁ · h) b

atoms : F → List Nat
atoms bot = []
atoms (letter i) = i ∷ []
atoms (a ⇒ b) = atoms a ++ atoms b
atoms (mux h a b) = atoms h ++ (atoms a ++ atoms b)

Agrees : Ctx → (Nat → Bool) → List Nat → Set
Agrees Γ σ xs = ∀ {i} → i ∈ xs → Signed Γ (letter i) (σ i)

signed : ∀ {Γ} a σ → Agrees Γ σ (atoms a) → Signed Γ a (W.eval σ a)
signed bot σ known = ident
signed (letter i) σ known = known head
signed (a ⇒ b) σ known = →sign (W.eval σ a) (W.eval σ b)
  (signed a σ (λ i → known (W.inL (atoms b) i))) (signed b σ (λ i → known (W.inR (atoms a) i)))
signed (mux h a b) σ known = muxSign (W.eval σ h) (W.eval σ a) (W.eval σ b)
  (signed h σ (λ i → known (W.inL (atoms a ++ atoms b) i)))
  (signed a σ (λ i → known (W.inR (atoms h) (W.inL (atoms b) i))))
  (signed b σ (λ i → known (W.inR (atoms h) (W.inR (atoms a) i))))

data Void : Set where
absurd : ∀ {A : Set} → Void → A
absurd ()

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → Void) → Dec A

equal : ∀ (a b : Nat) → Dec (a ≡ b)
equal zero zero = yes refl
equal zero (suc b) = no λ ()
equal (suc a) zero = no λ ()
equal (suc a) (suc b) with equal a b
... | yes refl = yes refl
... | no neq = no λ { refl → neq refl }

member : ∀ (j : Nat) xs → Dec (j ∈ xs)
member j [] = no λ ()
member j (x ∷ xs) with equal j x
... | yes refl = yes head
... | no ne with member j xs
...   | yes i = yes (later i)
...   | no absent = no λ { head → ne refl ; (later i) → absent i }

update : (Nat → Bool) → Nat → Bool → Nat → Bool
update σ k b i with equal i k
... | yes _ = b
... | no _ = σ i

update-here : ∀ σ k b → update σ k b k ≡ b
update-here σ k b with equal k k
... | yes _ = refl
... | no ne = absurd (ne refl)

keep : ∀ {Γ a} {b c} → b ≡ c → Signed Γ a b → Signed Γ a c
keep refl p = p

signed-wk : ∀ {Γ a p} b → Signed Γ p b → Signed (Extend Γ a) p b
signed-wk true = wk
signed-wk false = wk

literal : Bool → F → F
literal true a = a
literal false a = neg a

self-lit : ∀ {Γ a} b → Signed (Extend Γ (literal b a)) a b
self-lit true = hyp here
self-lit false = hyp here

update-tail : ∀ σ k b i → (i ≡ k → Void) → σ i ≡ update σ k b i
update-tail σ k b i neq with equal i k
... | yes eq = absurd (neq eq)
... | no _ = refl

with-bit : ∀ {Γ} (σ : Nat → Bool) (xs : List Nat) (k : Nat) → (k ∈ xs → Void) →
  Agrees Γ σ xs → (b : Bool) → Agrees (Extend Γ (literal b (letter k))) (update σ k b) (k ∷ xs)
with-bit σ xs k absent h b head = keep (sym (update-here σ k b)) (self-lit b)
  where sym : ∀ {a b : Bool} → a ≡ b → b ≡ a
        sym refl = refl
with-bit σ xs k absent h b {i = i} (later j) =
  keep (update-tail σ k b i (λ { refl → absent j })) (signed-wk (σ i) (h j))

fold-cases : ∀ {Γ a} xs →
             (∀ {Δ} → Incl Γ Δ → (σ : Nat → Bool) → Agrees Δ σ xs → Der Δ a) → Der Γ a
fold-cases [] cont = cont (λ i → i) (λ _ → false) (λ ())
fold-cases (k ∷ xs) cont with member k xs
... | yes i = fold-cases xs (λ w σ h → cont w σ (λ { head → h i ; (later j) → h j }))
... | no ne = fold-cases xs (λ w σ h → ax W.cases
  · ded (cont (λ j → old (w j)) (update σ k true) (with-bit σ xs k ne h true))
  · ded (cont (λ j → old (w j)) (update σ k false) (with-bit σ xs k ne h false)))

-- This proof-producing decision procedure branches on distinct atoms of
-- the formula. Its number of branches can be exponential in that support.
complete : ∀ {Γ} a → (∀ σ → W.Holds (W.eval σ a)) → Der Γ a
complete a taut = fold-cases (atoms a) (λ w σ h → positive (W.eval σ a) (taut σ) (signed a σ h))
  where positive : ∀ {Γ a} b → W.Holds b → Signed Γ a b → Der Γ a
        positive true W.tt d = d

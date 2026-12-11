{-# OPTIONS --safe --without-K #-}
module WitnessTruth where

-- Constructive semantic completeness for a finite propositional formula.
-- This proof-producing truth-table procedure is exponential in the support
-- bound. Witness extraction itself does not invoke it unless an arithmetic
-- axiom realiser explicitly chooses this route.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Witness using (F; bot; letter; _⇒_; mux; neg; Ctx; Der; Extend;
  Holds; tt; eval; _→ᵇ_; ifᵇ; hyp; here; ax; DN; cases; no₁; no₂; yes₁; yes₂;
  _·_; ded; wk; under; ident; compose)
open import WitnessCost using (_≤_; z≤; s≤; trans≤; step≤; rr)

data Evidence (Γ : Ctx) (p : F) : Bool → Set where
  yes : Der Γ p → Evidence Γ p true
  no : Der Γ (neg p) → Evidence Γ p false

weaken : ∀ {Γ a h b} → Evidence Γ a b → Evidence (Extend Γ h) a b
weaken (yes p) = yes (wk p)
weaken (no p) = no (wk p)

exfAlso : ∀ {Γ a} → Der Γ bot → Der Γ a
exfAlso p = ax DN · under p

arrow : ∀ {Γ p q a b} → Evidence Γ p a → Evidence Γ q b → Evidence Γ (p ⇒ q) (a →ᵇ b)
arrow (no fp) _ = yes (ded (exfAlso (wk fp · hyp here)))
arrow (yes p) (yes q) = yes (under q)
arrow (yes p) (no fq) = no (ded (wk fq · (hyp here · wk p)))

select : ∀ {Γ p q r a b c} → Evidence Γ p a → Evidence Γ q b →
         Evidence Γ r c → Evidence Γ (mux p q r) (ifᵇ a b c)
select (yes p) (yes q) _ = yes (ax yes₂ · p · q)
select (yes p) (no q) _ = no (compose (ax yes₁ · p) q)
select (no p) _ (yes r) = yes (ax no₂ · p · r)
select (no p) _ (no r) = no (compose (ax no₁ · p) r)

max : Nat → Nat → Nat
max zero n = n
max (suc n) zero = suc n
max (suc n) (suc m) = suc (max n m)

left : ∀ a b → a ≤ max a b
left zero b = z≤
left (suc a) zero = rr _
left (suc a) (suc b) = s≤ (left a b)
right : ∀ a b → b ≤ max a b
right zero b = rr _
right (suc a) zero = z≤
right (suc a) (suc b) = s≤ (right a b)

cap : F → Nat
cap bot = 0
cap (letter i) = suc i
cap (p ⇒ q) = max (cap p) (cap q)
cap (mux h p q) = max (cap h) (max (cap p) (cap q))

formula : ∀ {Γ} (p : F) (σ : Nat → Bool) →
  ((i : Nat) → suc i ≤ cap p → Evidence Γ (letter i) (σ i)) →
  Evidence Γ p (eval σ p)
formula bot σ v = no ident
formula (letter i) σ v = v i (rr _)
formula (p ⇒ q) σ v = arrow (formula p σ (λ i h → v i (trans≤ h (left _ (cap q)))))
  (formula q σ (λ i h → v i (trans≤ h (right (cap p) _))))
formula (mux h p q) σ v = select
  (formula h σ (λ i l → v i (trans≤ l (left _ (max (cap p) (cap q))))))
  (formula p σ (λ i l → v i (trans≤ l (trans≤ (left _ (cap q)) (right (cap h) _)))))
  (formula q σ (λ i l → v i (trans≤ l (trans≤ (right (cap p) _) (right (cap h) _)))))

overwrite : Nat → Bool → (Nat → Bool) → Nat → Bool
overwrite zero b σ zero = b
overwrite zero b σ (suc i) = σ (suc i)
overwrite (suc k) b σ zero = σ zero
overwrite (suc k) b σ (suc i) = overwrite k b (λ j → σ (suc j)) i

at-same : ∀ k b σ → overwrite k b σ k ≡ b
at-same zero b σ = refl
at-same (suc k) b σ = at-same k b (λ j → σ (suc j))

above : ∀ k i b σ → suc k ≤ i → overwrite k b σ i ≡ σ i
above zero (suc i) b σ h = refl
above (suc k) (suc i) b σ (s≤ h) = above k i b (λ j → σ (suc j)) h

data Position (k i : Nat) : Set where
  same : k ≡ i → Position k i
  higher : suc k ≤ i → Position k i

compare : ∀ {k i} → k ≤ i → Position k i
compare {zero} {zero} z≤ = same refl
compare {zero} {suc i} z≤ = higher (s≤ z≤)
compare (s≤ h) with compare h
... | same refl = same refl
... | higher g = higher (s≤ g)

Known : Ctx → Nat → Nat → (Nat → Bool) → Set
Known Γ maxIndex k σ = ∀ i → k ≤ i → suc i ≤ maxIndex → Evidence Γ (letter i) (σ i)

shift : ∀ {Γ a b c} → b ≡ c → Evidence Γ a c → Evidence Γ a b
shift refl p = p

learn : ∀ {Γ n h} k b σ → Known Γ n (suc k) σ → Evidence (Extend Γ h) (letter k) b →
        Known (Extend Γ h) n k (overwrite k b σ)
learn k b σ known p i l hi with compare l
... | same refl = shift (at-same k b σ) p
... | higher g = shift (above k i b σ g) (weaken (known i g hi))

extract : ∀ {Γ a b} → Evidence Γ a b → Holds b → Der Γ a
extract (yes p) tt = p

enumerate : ∀ {Γ} (a : F) (valid : ∀ σ → Holds (eval σ a))
            (k : Nat) (σ : Nat → Bool) → Known Γ (cap a) k σ → Der Γ a
enumerate a valid zero σ known = extract (formula a σ (λ i → known i z≤)) (valid σ)
enumerate a valid (suc k) σ known =
  ax cases · ded (enumerate a valid k (overwrite k true σ)
                   (learn k true σ known (yes (hyp here))))
           · ded (enumerate a valid k (overwrite k false σ)
                   (learn k false σ known (no (hyp here))))

noSucc : ∀ {k} {A : Set} → suc k ≤ k → A
noSucc {suc k} (s≤ h) = noSucc h

complete : ∀ {Γ} (a : F) → (∀ σ → Holds (eval σ a)) → Der Γ a
complete a valid = enumerate a valid (cap a) (λ _ → false)
  (λ i h l → noSucc (trans≤ l h))

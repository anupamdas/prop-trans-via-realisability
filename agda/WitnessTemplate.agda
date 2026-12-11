{-# OPTIONS --safe --without-K #-}
module WitnessTemplate where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Witness
open import WitnessReal using (Negative; readExists)
open import WitnessNet using (Net; Env; Wiring; toWord; run; wire; unroll; certify)

Subst = Nat → F

sub : Subst → F → F
sub f bot = bot
sub f (letter i) = f i
sub f (a ⇒ b) = sub f a ⇒ sub f b
sub f (mux h a b) = mux (sub f h) (sub f a) (sub f b)

subWord : ∀ {n} → Subst → Word n → Word n
subWord f ε = ε
subWord f (a ▸ u) = sub f a ▸ subWord f u

subAx : ∀ {a} (f : Subst) → Axiom a → Axiom (sub f a)
subAx f K = K
subAx f S = S
subAx f DN = DN
subAx f cases = cases
subAx f zipImp = zipImp
subAx f yes₁ = yes₁
subAx f yes₂ = yes₂
subAx f no₁ = no₁
subAx f no₂ = no₂

-- Substitute in a Frege proof (including all uses of named lines).
subProof : ∀ {Γ Δ a} (f : Subst) →
           (∀ {b} → Γ b → Δ (sub f b)) → Der Γ a → Der Δ (sub f a)
subProof f g (hyp h) = hyp (g h)
subProof f g (ax s) = ax (subAx f s)
subProof f g (p · q) = subProof f g p · subProof f g q
subProof {Γ} {Δ} f g (name {a} p q) = name (subProof f g p) (subProof f ext q)
  where
  ext : ∀ {b} → Extend Γ a b → Extend Δ (sub f a) (sub f b)
  ext here = here
  ext (old h) = old (g h)

-- Reuse exactly one proof-step template. The two equalities are the
-- wiring obligations for a chosen arithmetic matrix and variable layout:
-- substituting the prefix and register into its premise/conclusion must
-- give the previous/next matrix. No proof is assumed for a specialised
-- step; it is produced by subProof from the single generic certificate.
record Template {b : Nat} (Γ : Ctx) (step : Net b b)
                (r : List Wiring → Matrix b) : Set where
  field
    premise conclusion : F
    certificate : Der Γ (premise ⇒ conclusion)
    fill : Wiring → List Wiring → Env b → Subst
    fixesContext : ∀ f fs u {a} → Γ a → Γ (sub (fill f fs u) a)
    premiseWire : ∀ f fs u →
      sub (fill f fs u) premise ≡ at (r fs) (toWord u)
    conclusionWire : ∀ f fs u →
      sub (fill f fs u) conclusion ≡ at (r (f ∷ fs)) (toWord (run (wire f step) u))
open Template

specialise : ∀ {b Γ step r} (t : Template {b} Γ step r) →
             ∀ f fs (u : Env b) → Der Γ
               (at (r fs) (toWord u) ⇒ at (r (f ∷ fs)) (toWord (run (wire f step) u)))
specialise t f fs u
  rewrite WitnessNet.sym (premiseWire t f fs u) | WitnessNet.sym (conclusionWire t f fs u) =
    subProof (fill t f fs u) (fixesContext t f fs u) (certificate t)

certifyTemplate : ∀ {n b Γ} (base : Net n b) (step : Net b b) (e : Env n)
                  (r : List Wiring → Matrix b) →
                  Der Γ (at (r []) (toWord (run base e))) → Template Γ step r →
                  (fs : List Wiring) →
                  Der Γ (at (r fs) (toWord (run (unroll base step fs) e)))
certifyTemplate base step e r p t = certify base step e r p (specialise t)

-- Obtain the single discharged generic step certificate by probing a step
-- realiser once in the context containing its predecessor matrix.
genericStep : ∀ {b Γ} (pre : F) (post : Matrix b) →
              Negative post (Extend Γ pre) →
              Σ (Word b) (λ w → Der Γ (pre ⇒ at post w))
genericStep pre post real with readExists post real
... | w , p = w , ded p

{-# OPTIONS --safe --without-K #-}
module CookHilbertTaut where

import PW as P
import Hilbert as H
import CookInduction as I
import Witness as W
import CookTautology as T
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; _∷_)
open H using (_⊢_; _⇒_; notP; hyp; here; there; deduct; weaken; mp; ax)

-- Substitute arbitrary Hilbert formulas for the circuit input pins.
-- A multiplexer is presented by its two conditional implications.
lower : (Nat → P.Prop) → W.F → P.Prop
lower τ W.bot = P.noP
lower τ (W.letter i) = τ i
lower τ (a W.⇒ b) = lower τ a ⇒ lower τ b
lower τ (W.mux h a b) = P.andP (lower τ h ⇒ lower τ a) (notP (lower τ h) ⇒ lower τ b)

private
  explode : ∀ {Γ p} → Γ ⊢ P.noP → Γ ⊢ p
  explode d = mp (ax H.DNE) (mp (ax H.K) d)
  casesH : ∀ {Γ h a} → Γ ⊢ ((h ⇒ a) ⇒ (notP h ⇒ a) ⇒ a)
  casesH = deduct (deduct (mp (ax H.DNE) (deduct (mp (hyp here) (mp (hyp (there here))
    (deduct (mp (hyp (there here)) (mp (hyp (there (there (there here)))) (hyp here)))))))))

  accepted : ∀ {Γ a} τ → W.Axiom a → Γ ⊢ lower τ a
  accepted τ W.K = ax H.K
  accepted τ W.S = ax H.S
  accepted τ W.DN = ax H.DNE
  accepted τ W.cases = casesH
  accepted τ W.zipImp = deduct (deduct (deduct (deduct (mp (hyp (there (there here)))
    (mp (hyp (there here)) (mp (hyp (there (there (there here)))) (hyp here)))))))
  accepted τ W.yes₁ = deduct (deduct (mp (I.andL (hyp here)) (hyp (there here))))
  accepted τ W.no₁ = deduct (deduct (mp (I.andR (hyp here)) (hyp (there here))))
  accepted τ W.yes₂ = deduct (deduct (I.andI (mp (ax H.K) (hyp here))
    (deduct (explode (mp (hyp here) (hyp (there (there here))))))))
  accepted τ W.no₂ = deduct (deduct (I.andI (deduct (explode (mp (hyp (there (there here))) (hyp here))))
    (mp (ax H.K) (hyp here))))

  liftEnv : ∀ {Γ Δ a} τ → (∀ {p} → Γ p → Δ ⊢ lower τ p) →
    ∀ {p} → W.Extend Γ a p → (lower τ a ∷ Δ) ⊢ lower τ p
  liftEnv τ env W.here = hyp here
  liftEnv τ env (W.old i) = weaken there (env i)

transfer : ∀ {Γ Δ a} τ → (∀ {p} → Γ p → Δ ⊢ lower τ p) → W.Der Γ a → Δ ⊢ lower τ a
transfer τ env (W.hyp h) = env h
transfer τ env (W.ax a) = accepted τ a
transfer τ env (p W.· q) = mp (transfer τ env p) (transfer τ env q)
transfer τ env (W.name p q) = mp (deduct (transfer τ (liftEnv τ env) q)) (transfer τ env p)

-- Constructs an actual proof in precisely the target calculus of the
-- Cook Hilbert translation. Finite atom enumeration is exponential in
-- general, so this interface carries no polynomial resource guarantee.
complete : ∀ {Δ} τ a → (∀ σ → W.Holds (W.eval σ a)) → Δ ⊢ lower τ a
complete τ a sem = transfer τ (λ ()) (T.complete {Γ = λ _ → T.Void} a sem)

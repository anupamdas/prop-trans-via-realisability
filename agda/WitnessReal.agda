{-# OPTIONS --safe --without-K #-}
module WitnessReal where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Witness

idIncl : ∀ {Γ} → Incl Γ Γ
idIncl h = h

-- The negative existential has two Kripke implications. Both can be used
-- at any extension, including a world admitting the fresh template.
Refuter : ∀ {n} → Matrix n → Ctx → Set₁
Refuter {n} r Γ = ∀ {Δ} → Incl Γ Δ → (u : Word n) →
                  ∀ {Θ} → Incl Δ Θ → Der Θ (at r u) → Der Θ bot

Negative : ∀ {n} → Matrix n → Ctx → Set₁
Negative r Γ = ∀ {Δ} → Incl Γ Δ → Refuter r Δ → Der Δ bot

data WithTag {n} (r : Matrix n) (Γ : Ctx) : Ctx where
  keep : ∀ {a} → Γ a → WithTag r Γ a
  template : (v : Word n) → WithTag r Γ (neg (at r v))

renameT : ∀ {n Γ Δ a} {r : Matrix n} → Incl Γ Δ → Tagged r Γ a → Tagged r Δ a
renameT f (ordinary h) = ordinary (f h)
renameT f (schema s) = schema s
renameT f (apply p q) = apply (renameT f p) (renameT f q)
renameT f (letLine p q) = letLine (renameT f p) (renameT (lift f) q)
renameT f (tag v) = tag v

tagLines : ∀ {n Γ Δ a} {r : Matrix n} →
           (∀ {b} → Δ b → Tagged r Γ b) → Der Δ a → Tagged r Γ a
tagLines f (hyp h) = f h
tagLines f (ax s) = schema s
tagLines f (p · q) = apply (tagLines f p) (tagLines f q)
tagLines {Γ = Γ} {r = r} f (name {a} p q) =
  letLine (tagLines f p) (tagLines ext q)
  where
  ext : ∀ {b} → Extend _ a b → Tagged r (Extend Γ a) b
  ext here = ordinary here
  ext (old g) = renameT old (f g)

instanceRefuter : ∀ {n Γ} (r : Matrix n) → Refuter r (WithTag r Γ)
instanceRefuter r i v j p = hyp (j (i (template v))) · p

-- This is the only call to the supplied realiser. The transparent check
-- in tagLines preserves the argument of each citation of the fresh tag.
probe : ∀ {n Γ} (r : Matrix n) → Negative r Γ → Tagged r Γ bot
probe {Γ = Γ} r f = tagLines classify (f keep (instanceRefuter r))
  where
  classify : ∀ {b} → WithTag r Γ b → Tagged r Γ b
  classify (keep g) = ordinary g
  classify (template v) = tag v

readExists : ∀ {n Γ} (r : Matrix n) → Negative r Γ →
             Σ (Word n) (λ v → Der Γ (at r v))
readExists r f = extract r (probe r f)

reflectExists : ∀ {n Γ} (r : Matrix n) →
                Σ (Word n) (λ v → Der Γ (at r v)) → Negative r Γ
reflectExists r (v , p) {Δ} i counter = counter {Δ} (λ h → h) v {Δ} (λ h → h) (rename i p)

-- Negative-induction rule, curried in the step realiser. At a successor
-- prefix the only assumption given to the step is a one-line matrix proof.
IndStep : ∀ {n} → (List F → Matrix n) → Ctx → Set₁
IndStep r Γ = (d : F) (xs : List F) → ∀ {Δ} → Incl Γ Δ →
              Negative (r xs) Δ → Negative (r (d ∷ xs)) Δ

induction : ∀ {n Γ} (r : List F → Matrix n) → Negative (r []) Γ →
            IndStep r Γ → (xs : List F) →
            Σ (Word n) (λ v → Der Γ (at (r xs) v))
induction {n} {Γ} r base step = runRegister r (probe (r []) base) getStep
  where
  getStep : (d : F) (xs : List F) (u : Word n) →
            Tagged (r (d ∷ xs)) (Extend Γ (at (r xs) u)) bot
  getStep d xs u = probe (r (d ∷ xs))
    (step d xs old (reflectExists (r xs) (u , hyp here)))

inductionRealiser : ∀ {n Γ} (r : List F → Matrix n) → Negative (r []) Γ →
                    IndStep r Γ → (xs : List F) → Negative (r xs) Γ
inductionRealiser r base step xs = reflectExists (r xs) (induction r base step xs)

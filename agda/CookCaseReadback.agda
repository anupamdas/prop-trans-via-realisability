{-# OPTIONS --safe --without-K #-}
module CookCaseReadback where

import Witness as W
open W using (F; bot; _⇒_; Ctx; Der; Incl; neg; _·_; ax; ded; hyp; wk; here; old; ident; compose;
              Word; ε; _▸_; Matrix; at; Fin; first; next; bit; Equiv; iff; name; rename; _∈_; head; later)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

infixr 20 _∧_ _∨_
_∧_ _∨_ : F → F → F
a ∧ b = neg (a ⇒ neg b)
a ∨ b = neg a ⇒ b

top : F
top = bot ⇒ bot

-- Each combinator here has constant proof shape under circuit substitution.
efq : ∀ {Γ a} → Der Γ (bot ⇒ a)
efq = ded (ax W.DN · ded (hyp (old here)))

pair : ∀ {Γ a b} → Der Γ (a ⇒ b ⇒ (a ∧ b))
pair = ded (ded (ded ((hyp here · hyp (old (old here))) · hyp (old here))))

left : ∀ {Γ a b} → Der Γ ((a ∧ b) ⇒ a)
left = ded (ax W.DN · ded (hyp (old here) · ded (ded (hyp (old (old here)) · hyp (old here)))))

right : ∀ {Γ a b} → Der Γ ((a ∧ b) ⇒ b)
right = ded (ax W.DN · ded (hyp (old here) · ded (ded (hyp (old (old here)) · hyp here))))

inl : ∀ {Γ a b} → Der Γ (a ⇒ (a ∨ b))
inl = ded (ded (efq · (hyp here · hyp (old here))))

inr : ∀ {Γ a b} → Der Γ (b ⇒ (a ∨ b))
inr = ax W.K

byCases : ∀ {Γ a b r} → Der Γ ((a ⇒ r) ⇒ (b ⇒ r) ⇒ (a ∨ b) ⇒ r)
byCases = ded (ded (ded (ax W.cases · hyp (old (old here))
  · ded (hyp (old (old here)) · (hyp (old here) · hyp here)))))

-- A syntactic equality supplies both directions of a bitwise implication.
sameWord : ∀ {b} → Word b → Word b → F
sameWord ε ε = top
sameWord (u ▸ us) (v ▸ vs) = ((u ⇒ v) ∧ (v ⇒ u)) ∧ sameWord us vs

self : ∀ {Γ b} (v : Word b) → Der Γ (sameWord v v)
self ε = ident
self (v ▸ vs) = pair · (pair · ident · ident) · self vs

bitwise : ∀ {Γ b} (u v : Word b) (i : Fin b) → Der Γ (sameWord u v) →
          Equiv Γ (bit u i) (bit v i)
bitwise (u ▸ us) (v ▸ vs) first p = iff (left · (left · p)) (right · (left · p))
bitwise (u ▸ us) (v ▸ vs) (next i) p = bitwise us vs i (right · p)

record Entry (b : Nat) : Set where
  constructor entry
  field rep : Word b
        active : F
open Entry public

hit : ∀ {b} → Word b → Entry b → F
hit v a = sameWord (rep a) v ∧ active a

row : ∀ {b} → Matrix b → Entry b → F
row r a = active a ⇒ at r (rep a)

guard : ∀ {b} → List (Entry b) → Word b → F
guard [] v = bot
guard (a ∷ as) v = hit v a ∨ guard as v

universal : ∀ {b} → List (Entry b) → Matrix b → F
universal [] r = top
universal (a ∷ as) r = row r a ∧ universal as r

inject : ∀ {Γ b a} (as : List (Entry b)) v → a ∈ as → Der Γ (hit v a ⇒ guard as v)
inject (a ∷ as) v head = inl
inject (a ∷ as) v (later i) = compose (inject as v i) inr

project : ∀ {Γ b a} (as : List (Entry b)) r → a ∈ as → Der Γ (universal as r ⇒ row r a)
project (a ∷ as) r head = left
project (a ∷ as) r (later i) = compose right (project as r i)

collect : ∀ {Γ b} (as : List (Entry b)) r →
          (∀ {a} → a ∈ as → Der Γ (row r a)) → Der Γ (universal as r)
collect [] r f = ident
collect (a ∷ as) r f = pair · f head · collect as r (λ i → f (later i))

eliminate : ∀ {Γ b q} (as : List (Entry b)) v →
            (∀ {a} → a ∈ as → Der Γ (hit v a ⇒ q)) → Der Γ (guard as v ⇒ q)
eliminate [] v f = efq
eliminate (a ∷ as) v f = byCases · f head · eliminate as v (λ i → f (later i))

-- An index is symbolic and may involve any of the surrounding input wires.
-- The same padded width is used for the matrix's formal parameter, each row
-- representative and the queried index.
RealAll : ∀ {b} → List (Entry b) → Matrix b → Ctx → Set₁
RealAll {b} as r Γ = ∀ {Δ} → Incl Γ Δ → (v : Word b) → Der Δ (guard as v) → Der Δ (at r v)

branch : ∀ {Δ b a} (as : List (Entry b)) r v → a ∈ as →
  Der (W.Extend Δ (universal as r)) (hit v a ⇒ at r v)
branch {a = a} as r v i = ded (W.Equiv.forth (W.through r (λ j → bitwise (rep a) v j (left · hyp here)))
  · ((project as r i · hyp (old here)) · (right · hyp here)))

reflect : ∀ {Γ b} (as : List (Entry b)) r → Der Γ (universal as r) → RealAll as r Γ
reflect as r p inc v g = name (rename inc p) (eliminate as v (branch as r v) · wk g)

readback : ∀ {Γ b} (as : List (Entry b)) r → RealAll as r Γ → Der Γ (universal as r)
readback as r op = collect as r (λ {a} i → ded (op old (rep a)
  (inject as (rep a) i · (pair · self (rep a) · hyp here))))

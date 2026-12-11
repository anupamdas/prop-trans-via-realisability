{-# OPTIONS --safe --without-K #-}
module Witness where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- Target circuit expressions. The named line rule below shares subproofs.
data F : Set where
  bot : F
  letter : Nat → F
  _⇒_ : F → F → F
  mux : F → F → F → F

infixr 23 _⇒_
neg : F → F
neg a = a ⇒ bot

data Fin : Nat → Set where
  first : ∀ {n} → Fin (suc n)
  next  : ∀ {n} → Fin n → Fin (suc n)

data Word : Nat → Set where
  ε : Word zero
  _▸_ : ∀ {n} → F → Word n → Word (suc n)

infixr 24 _▸_

bit : ∀ {n} → Word n → Fin n → F
bit (a ▸ w) first = a
bit (a ▸ w) (next i) = bit w i

zeros : (n : Nat) → Word n
zeros zero = ε
zeros (suc n) = bot ▸ zeros n

choose : ∀ {n} → F → Word n → Word n → Word n
choose h ε ε = ε
choose h (a ▸ u) (b ▸ v) = mux h a b ▸ choose h u v

-- A matrix can contain arbitrary fixed parameter circuits. Its witness-bit
-- inputs and implication gates are explicit; negation/or/and are definable.
data Matrix (n : Nat) : Set where
  fixed : F → Matrix n
  arg : Fin n → Matrix n
  _⇛_ : Matrix n → Matrix n → Matrix n

infixr 23 _⇛_

at : ∀ {n} → Matrix n → Word n → F
at (fixed a) w = a
at (arg i) w = bit w i
at (l ⇛ r) w = at l w ⇒ at r w

-- A conventional finite Hilbert basis with fixed tautologies for cases
-- and the primitive multiplexer. All schemes are checked by truth below.
data Axiom : F → Set where
  K : ∀ {a b} → Axiom (a ⇒ b ⇒ a)
  S : ∀ {a b c} → Axiom ((a ⇒ b ⇒ c) ⇒ (a ⇒ b) ⇒ a ⇒ c)
  DN : ∀ {a} → Axiom (neg (neg a) ⇒ a)
  cases : ∀ {h a} → Axiom ((h ⇒ a) ⇒ (neg h ⇒ a) ⇒ a)
  zipImp : ∀ {a b c d} → Axiom ((c ⇒ a) ⇒ (b ⇒ d) ⇒ (a ⇒ b) ⇒ c ⇒ d)
  yes₁ : ∀ {h a b} → Axiom (h ⇒ mux h a b ⇒ a)
  yes₂ : ∀ {h a b} → Axiom (h ⇒ a ⇒ mux h a b)
  no₁ : ∀ {h a b} → Axiom (neg h ⇒ mux h a b ⇒ b)
  no₂ : ∀ {h a b} → Axiom (neg h ⇒ b ⇒ mux h a b)

Ctx = F → Set
data Extend (Γ : Ctx) (h : F) : Ctx where
  here : Extend Γ h h
  old : ∀ {a} → Γ a → Extend Γ h a

data Der (Γ : Ctx) : F → Set where
  hyp : ∀ {a} → Γ a → Der Γ a
  ax : ∀ {a} → Axiom a → Der Γ a
  _·_ : ∀ {a b} → Der Γ (a ⇒ b) → Der Γ a → Der Γ b
  name : ∀ {a b} → Der Γ a → Der (Extend Γ a) b → Der Γ b

infixl 25 _·_

Incl : Ctx → Ctx → Set
Incl Γ Δ = ∀ {a} → Γ a → Δ a

lift : ∀ {Γ Δ h} → Incl Γ Δ → Incl (Extend Γ h) (Extend Δ h)
lift f here = here
lift f (old g) = old (f g)

rename : ∀ {Γ Δ a} → Incl Γ Δ → Der Γ a → Der Δ a
rename f (hyp g) = hyp (f g)
rename f (ax k) = ax k
rename f (p · q) = rename f p · rename f q
rename f (name p q) = name (rename f p) (rename (lift f) q)

wk : ∀ {Γ a h} → Der Γ a → Der (Extend Γ h) a
wk = rename old

ident : ∀ {Γ a} → Der Γ (a ⇒ a)
ident {a = a} = ax S · ax (K {b = a ⇒ a}) · ax K

under : ∀ {Γ a h} → Der Γ a → Der Γ (h ⇒ a)
under p = ax K · p

-- The deduction theorem traverses each named subderivation once. A named
-- line of type a becomes a named line of type h ⇒ a.
extendDed : ∀ {Γ Δ h a} → (∀ {b} → Γ b → Der Δ (h ⇒ b)) →
            (∀ {b} → Extend Γ a b → Der (Extend Δ (h ⇒ a)) (h ⇒ b))
extendDed f here = hyp here
extendDed f (old g) = wk (f g)

dedMap : ∀ {Γ Δ h b} → (∀ {a} → Γ a → Der Δ (h ⇒ a)) →
         Der Γ b → Der Δ (h ⇒ b)
dedMap f (hyp g) = f g
dedMap f (ax k) = under (ax k)
dedMap f (p · q) = ax S · dedMap f p · dedMap f q
dedMap f (name p q) = name (dedMap f p) (dedMap (extendDed f) q)

dischargeVar : ∀ {Γ h a} → Extend Γ h a → Der Γ (h ⇒ a)
dischargeVar here = ident
dischargeVar (old g) = under (hyp g)

ded : ∀ {Γ h a} → Der (Extend Γ h) a → Der Γ (h ⇒ a)
ded = dedMap dischargeVar

compose : ∀ {Γ a b c} → Der Γ (a ⇒ b) → Der Γ (b ⇒ c) → Der Γ (a ⇒ c)
-- S (K q) p uses each input proof once, independently of its size.
compose p q = ax S · under q · p

record Equiv (Γ : Ctx) (a b : F) : Set where
  constructor iff
  field
    forth : Der Γ (a ⇒ b)
    back : Der Γ (b ⇒ a)
open Equiv

through : ∀ {Γ n u v} (r : Matrix n) →
          ((i : Fin n) → Equiv Γ (bit u i) (bit v i)) →
          Equiv Γ (at r u) (at r v)
through (fixed a) e = iff ident ident
through (arg i) e = e i
through (l ⇛ r) e with through l e | through r e
... | iff lf lb | iff rf rb = iff (ax zipImp · lb · rf) (ax zipImp · lf · rb)

yesBits : ∀ {Γ n h} (u v : Word n) (i : Fin n) → Der Γ h →
          Equiv Γ (bit u i) (bit (choose h u v) i)
yesBits (a ▸ u) (b ▸ v) first p = iff (ax yes₂ · p) (ax yes₁ · p)
yesBits (a ▸ u) (b ▸ v) (next i) p = yesBits u v i p

noBits : ∀ {Γ n h} (u v : Word n) (i : Fin n) → Der Γ (neg h) →
         Equiv Γ (bit v i) (bit (choose h u v) i)
noBits (a ▸ u) (b ▸ v) first p = iff (ax no₂ · p) (ax no₁ · p)
noBits (a ▸ u) (b ▸ v) (next i) p = noBits u v i p

leftOK : ∀ {Γ n} (r : Matrix n) (u v : Word n) →
         Der Γ (at r u ⇒ at r (choose (at r u) u v))
leftOK r u v = ded (forth (through r (λ i → yesBits u v i (hyp here))) · hyp here)

tailOK : ∀ {Γ n} (r : Matrix n) (u v : Word n) →
         Der Γ (at r v ⇒ at r (choose (at r u) u v))
tailOK r u v = ded (ax cases · leftOK r u v ·
  ded (forth (through r (λ i → noBits u v i (hyp here))) · hyp (old here)))

select : ∀ {n} → Matrix n → List (Word n) → Word n
select {n} r [] = zeros n
select r (u ∷ us) = choose (at r u) u (select r us)

data _∈_ {A : Set} (a : A) : List A → Set where
  head : ∀ {as} → a ∈ (a ∷ as)
  later : ∀ {b as} → a ∈ as → a ∈ (b ∷ as)
infix 20 _∈_

cover : ∀ {Γ n u} (r : Matrix n) (us : List (Word n)) →
        u ∈ us → Der Γ (at r u ⇒ at r (select r us))
cover r (u ∷ us) head = leftOK r u (select r us)
cover r (u ∷ us) (later i) = compose (cover r us i) (tailOK r u (select r us))

-- Tagged lines carry their witness payload. The 'letLine' rule allows a
-- dependency to be cited arbitrarily often while recording its tags once.
data Tagged {n} (r : Matrix n) (Γ : Ctx) : F → Set where
  ordinary : ∀ {a} → Γ a → Tagged r Γ a
  schema : ∀ {a} → Axiom a → Tagged r Γ a
  apply : ∀ {a b} → Tagged r Γ (a ⇒ b) → Tagged r Γ a → Tagged r Γ b
  letLine : ∀ {a b} → Tagged r Γ a → Tagged r (Extend Γ a) b → Tagged r Γ b
  tag : (u : Word n) → Tagged r Γ (neg (at r u))

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

inL : ∀ {A : Set} {x : A} {xs} (ys : List A) → x ∈ xs → x ∈ (xs ++ ys)
inL ys head = head
inL ys (later i) = later (inL ys i)

inR : ∀ {A : Set} {x : A} (xs : List A) {ys} → x ∈ ys → x ∈ (xs ++ ys)
inR [] i = i
inR (x ∷ xs) i = later (inR xs i)

uses : ∀ {n Γ r a} → Tagged {n} r Γ a → List (Word n)
uses (ordinary h) = []
uses (schema s) = []
uses (apply p q) = uses p ++ uses q
uses (letLine p q) = uses p ++ uses q
uses (tag u) = u ∷ []

replay : ∀ {n Γ Δ r a} (p : Tagged {n} r Γ a) → Incl Γ Δ →
         ((v : Word n) → v ∈ uses p → Der Δ (neg (at r v))) → Der Δ a
replay (ordinary h) f g = hyp (f h)
replay (schema s) f g = ax s
replay (apply p q) f g =
  replay p f (λ v i → g v (inL (uses q) i)) ·
  replay q f (λ v i → g v (inR (uses p) i))
replay (letLine p q) f g =
  name (replay p f (λ v i → g v (inL (uses q) i)))
       (replay q (lift f) (λ v i → wk (g v (inR (uses p) i))))
replay (tag u) f g = g u head

-- Given the explicit refutation, produce a circuit word AND a Hilbert proof
-- of the substituted matrix. All classical reasoning is target proof syntax.
refuteCandidate : ∀ {n Γ} (r : Matrix n) (vs : List (Word n)) → ∀ v → v ∈ vs →
  Der (Extend Γ (neg (at r (select r vs)))) (neg (at r v))
refuteCandidate r vs v i = compose (cover r vs i) (hyp here)

extract : ∀ {n Γ} (r : Matrix n) → Tagged r Γ bot →
          Σ (Word n) (λ w → Der Γ (at r w))
extract r p = select r (uses p) , (ax DN · ded (replay p old (refuteCandidate r (uses p))))

-- A prefix is stored least-significant bit first. Its tail is exactly its
-- padded binary predecessor. Each extension calls 'step' once. The matrix
-- can depend on the whole prefix and the surrounding context is preserved.
runRegister : ∀ {n} {Γ : Ctx} (r : List F → Matrix n) →
  Tagged (r []) Γ bot →
  ((d : F) (xs : List F) (u : Word n) →
    Tagged (r (d ∷ xs)) (Extend Γ (at (r xs) u)) bot) →
  (xs : List F) → Σ (Word n) (λ w → Der Γ (at (r xs) w))
runRegister r base step [] = extract (r []) base
runRegister r base step (d ∷ xs) with runRegister r base step xs
... | u , p with extract (r (d ∷ xs)) (step d xs u)
...   | v , q = v , name p q

-- Boolean semantics for the target. In particular DN is the code of a
-- sound two-valued Frege axiom. It does not assume DN in Agda's logic.
data Holds : Bool → Set where
  tt : Holds true

infixr 23 _→ᵇ_
_→ᵇ_ : Bool → Bool → Bool
false →ᵇ b = true
true  →ᵇ b = b

ifᵇ : Bool → Bool → Bool → Bool
ifᵇ true a b = a
ifᵇ false a b = b

eval : (Nat → Bool) → F → Bool
eval ρ bot = false
eval ρ (letter x) = ρ x
eval ρ (a ⇒ b) = eval ρ a →ᵇ eval ρ b
eval ρ (mux h a b) = ifᵇ (eval ρ h) (eval ρ a) (eval ρ b)

intro : ∀ {a b} → (Holds a → Holds b) → Holds (a →ᵇ b)
intro {false} f = tt
intro {true} f = f tt

elim : ∀ {a b} → Holds (a →ᵇ b) → Holds a → Holds b
elim p tt = p

absurd : ∀ {A : Set} → Holds false → A
absurd ()

stableBool : ∀ {a} → Holds (((a →ᵇ false) →ᵇ false) →ᵇ a)
stableBool {false} = tt
stableBool {true} = tt

caseBool : ∀ h a → Holds ((h →ᵇ a) →ᵇ ((h →ᵇ false) →ᵇ a) →ᵇ a)
caseBool true a = intro {a} (λ p → intro {true} (λ _ → p))
caseBool false a = intro {true} (λ _ → intro {a} (λ p → p))

valid : ∀ {a} → Axiom a → (ρ : Nat → Bool) → Holds (eval ρ a)
valid (K {a} {b}) ρ = intro {eval ρ a} (λ p → intro {eval ρ b} (λ _ → p))
valid (S {a} {b} {c}) ρ = intro {eval ρ (a ⇒ b ⇒ c)} (λ f →
  intro {eval ρ (a ⇒ b)} (λ g → intro {eval ρ a} (λ x →
    elim {eval ρ b} (elim {eval ρ a} f x) (elim {eval ρ a} g x))))
valid (DN {a}) ρ = stableBool {eval ρ a}
valid (cases {h} {a}) ρ = caseBool (eval ρ h) (eval ρ a)
valid (zipImp {a} {b} {c} {d}) ρ =
  intro {eval ρ (c ⇒ a)} (λ f → intro {eval ρ (b ⇒ d)} (λ g →
  intro {eval ρ (a ⇒ b)} (λ h → intro {eval ρ c} (λ x →
    elim {eval ρ b} g (elim {eval ρ a} h (elim {eval ρ c} f x))))))
valid (yes₁ {h} {a} {b}) ρ with eval ρ h
... | true = intro {eval ρ a} (λ x → x)
... | false = tt
valid (yes₂ {h} {a} {b}) ρ with eval ρ h
... | true = intro {eval ρ a} (λ x → x)
... | false = tt
valid (no₁ {h} {a} {b}) ρ with eval ρ h
... | true = tt
... | false = intro {eval ρ b} (λ x → x)
valid (no₂ {h} {a} {b}) ρ with eval ρ h
... | true = tt
... | false = intro {eval ρ b} (λ x → x)

sound : ∀ {Γ a} → Der Γ a → (ρ : Nat → Bool) →
        (∀ {b} → Γ b → Holds (eval ρ b)) → Holds (eval ρ a)
sound (hyp g) ρ h = h g
sound (ax k) ρ h = valid k ρ
sound (_·_ {a} p q) ρ h = elim {eval ρ a} (sound p ρ h) (sound q ρ h)
sound {Γ} (name {a} p q) ρ h = sound q ρ ext
  where
  ext : ∀ {b} → Extend Γ a b → Holds (eval ρ b)
  ext here = sound p ρ h
  ext (old g) = h g

-- A closed open-input example. The tagged instances are ¬¬p and ¬p;
-- their modus ponens refutes the fresh tag. The extractor selects one of
-- the two witness words [¬p] and [p] for the one-bit identity matrix.
data Empty : Ctx where

one : Nat
one = suc zero

oneBit : Matrix one
oneBit = arg first

complements : (x : Nat) → Tagged oneBit Empty bot
complements x = apply (tag (neg (letter x) ▸ ε)) (tag (letter x ▸ ε))

exampleWord : Nat → Word one
exampleWord x = fst (extract oneBit (complements x))

exampleProof : ∀ x → Der Empty (at oneBit (exampleWord x))
exampleProof x = snd (extract oneBit (complements x))

exampleCorrect : ∀ x ρ → Holds (eval ρ (bit (exampleWord x) first))
exampleCorrect x ρ = sound (exampleProof x) ρ (λ ())

-- If the tag was never used the default word still satisfies the matrix
-- under an inconsistent ordinary context.
unusedTag : ∀ {n} (r : Matrix n) → Der (Extend Empty bot) (at r (zeros n))
unusedTag r = snd (extract r (ordinary here))

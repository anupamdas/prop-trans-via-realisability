{-# OPTIONS --safe --without-K #-}
module Hilbert where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
import PW
open PW using (Prop; Props; noP; yesP; impP; negP; andP; orP; allP; anyP;
               nilP; consP; build; Formula; Env; extend; translate)

infixr 15 _⇒_
_⇒_ = impP
notP : Prop → Prop
notP p = p ⇒ noP

-- Classical principles are constructors of *object-language* proofs.
-- Only hypotheses, listed axioms, and MP generate target derivations.
data Ax : Prop → Set where
  K : ∀ {p q} → Ax (p ⇒ q ⇒ p)
  S : ∀ {p q r} → Ax ((p ⇒ q ⇒ r) ⇒ (p ⇒ q) ⇒ p ⇒ r)
  DNE : ∀ {p} → Ax (notP (notP p) ⇒ p)
  truth : Ax yesP
  nil-and : Ax (allP nilP)
  cons-and : ∀ {p ps} → Ax (p ⇒ allP ps ⇒ allP (consP p ps))
  head-and : ∀ {p ps} → Ax (allP (consP p ps) ⇒ p)
  tail-and : ∀ {p ps} → Ax (allP (consP p ps) ⇒ allP ps)
  -- Definitional equivalences for the negative presentations of the
  -- other Boolean connectives. Both directions have bounded depth overhead.
  ni : ∀ {p} → Ax (notP p ⇒ negP p)
  ne : ∀ {p} → Ax (negP p ⇒ notP p)
  ci : ∀ {p q} → Ax (notP (p ⇒ notP q) ⇒ andP p q)
  ce : ∀ {p q} → Ax (andP p q ⇒ notP (p ⇒ notP q))
  oi : ∀ {p q} → Ax ((notP p ⇒ q) ⇒ orP p q)
  oe : ∀ {p q} → Ax (orP p q ⇒ notP p ⇒ q)
  ei : ∀ n j p → Ax (notP (allP (build n j (λ i → notP (p i)))) ⇒ anyP (build n j p))
  ee : ∀ n j p → Ax (anyP (build n j p) ⇒ notP (allP (build n j (λ i → notP (p i)))))

infix 3 _∈_ _⊢_ _⊆_
data _∈_ {A : Set} (a : A) : List A → Set where
  here : ∀ {Γ} → a ∈ (a ∷ Γ)
  there : ∀ {b Γ} → a ∈ Γ → a ∈ (b ∷ Γ)

data _⊢_ (Γ : List Prop) : Prop → Set where
  hyp : ∀ {p} → p ∈ Γ → Γ ⊢ p
  ax : ∀ {p} → Ax p → Γ ⊢ p
  mp : ∀ {p q} → Γ ⊢ (p ⇒ q) → Γ ⊢ p → Γ ⊢ q

_⊆_ : {A : Set} → List A → List A → Set
Γ ⊆ Δ = ∀ {p} → p ∈ Γ → p ∈ Δ

same : ∀ {A} {Γ : List A} → Γ ⊆ Γ
same h = h

infixl 25 _then_
_then_ : ∀ {A} {Γ Δ Θ : List A} → Γ ⊆ Δ → Δ ⊆ Θ → Γ ⊆ Θ
(i then j) h = j (i h)

weaken : ∀ {Γ Δ p} → Γ ⊆ Δ → Γ ⊢ p → Δ ⊢ p
weaken i (hyp h) = hyp (i h)
weaken i (ax a) = ax a
weaken i (mp f a) = mp (weaken i f) (weaken i a)

identity : ∀ {Γ p} → Γ ⊢ (p ⇒ p)
identity {p = p} = mp (mp (ax S) (ax (K {q = p ⇒ p}))) (ax K)

deduct : ∀ {Γ p q} → (p ∷ Γ) ⊢ q → Γ ⊢ (p ⇒ q)
deduct (hyp here) = identity
deduct (hyp (there h)) = mp (ax K) (hyp h)
deduct (ax a) = mp (ax K) (ax a)
deduct (mp f a) = mp (mp (ax S) (deduct f)) (deduct a)

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

index : ∀ {n} → Nat → Fin n → Nat
index j fz = j
index j (fs i) = index (suc j) i

collect : ∀ {Γ} (n j : Nat) (p : Nat → Prop)
  → ((i : Fin n) → Γ ⊢ p (index j i)) → Γ ⊢ allP (build n j p)
collect zero j p parts = ax nil-and
collect (suc n) j p parts =
  mp (mp (ax cons-and) (parts fz)) (collect n (suc j) p (λ i → parts (fs i)))

project : ∀ {Γ} n j p (i : Fin n) → Γ ⊢ allP (build n j p) → Γ ⊢ p (index j i)
project (suc n) j p fz d = mp (ax head-and) d
project (suc n) j p (fs i) d = project n (suc j) p i (mp (ax tail-and) d)

-- Formulas after interpreting the arithmetic terms in an environment.
-- 'every' permits arbitrary unbounded quantifiers in middle formulas.
-- A bounded binder ranges over Fin n; index j enumerates it from j.
infixr 10 _⊃_
data F : Set where
  ground : Prop → F
  _⊃_ : F → F → F
  every : (Nat → F) → F
  words : (List Prop → F) → F
  finite : Nat → Nat → (Nat → F) → F

neg : F → F
neg A = A ⊃ ground noP

Real : F → List Prop → Set
Real (ground p) Γ = Γ ⊢ p
Real (A ⊃ B) Γ = ∀ {Δ} → Γ ⊆ Δ → Real A Δ → Real B Δ
Real (every B) Γ = ∀ {Δ} → Γ ⊆ Δ → (i : Nat) → Real (B i) Δ
Real (words B) Γ = ∀ {Δ} → Γ ⊆ Δ → (w : List Prop) → Real (B w) Δ
Real (finite n j B) Γ = ∀ {Δ} → Γ ⊆ Δ → (i : Fin n) → Real (B (index j i)) Δ

future : ∀ A {Γ Δ} → Γ ⊆ Δ → Real A Γ → Real A Δ
future (ground p) i a = weaken i a
future (A ⊃ B) i f = λ k → f (i then k)
future (every B) i f = λ k → f (i then k)
future (words B) i f = λ k → f (i then k)
future (finite n j B) i f = λ k → f (i then k)

stable : ∀ A {Γ} → Real (neg (neg A)) Γ → Real A Γ
stable (ground p) nn =
  mp (ax DNE) (deduct (nn there (λ k d → mp (hyp (k here)) d)))
stable (A ⊃ B) nn i a = stable B (λ j h →
  nn (i then j) (λ k f → h k (f same (future A (j then k) a))))
stable (every B) nn i x = stable (B x) (λ j h →
  nn (i then j) (λ k g → h k (g same x)))
stable (words B) nn i x = stable (B x) (λ j h →
  nn (i then j) (λ k g → h k (g same x)))
stable (finite n start B) nn i x = stable (B (index start x)) (λ j h →
  nn (i then j) (λ k g → h k (g same x)))

-- A structural certificate links a negative-basis formula to its
-- positive, unbounded-fan-in propositional translation.
data Bounded : F → Prop → Set where
  bAtom : ∀ {p} → Bounded (ground p) p
  bArr : ∀ {A B p q} → Bounded A p → Bounded B q → Bounded (A ⊃ B) (p ⇒ q)
  bFinite : ∀ {A p} n j → ((i : Nat) → Bounded (A i) (p i)) →
    Bounded (finite n j A) (allP (build n j p))
  bEquiv : ∀ {A p q} → Bounded A p → Ax (p ⇒ q) → Ax (q ⇒ p) → Bounded A q

mutual
  readback : ∀ {A p Γ} → Bounded A p → Real A Γ → Γ ⊢ p
  readback bAtom r = r
  readback (bArr a b) r = deduct (readback b (r there (reflect a (hyp here))))
  readback (bFinite {p = p} n j b) r =
    collect n j p (λ i → readback (b (index j i)) (r same i))
  readback (bEquiv b fw bw) r = mp (ax fw) (readback b r)

  reflect : ∀ {A p Γ} → Bounded A p → Γ ⊢ p → Real A Γ
  reflect bAtom d = d
  reflect (bArr a b) d i u = reflect b (mp (weaken i d) (readback a u))
  reflect (bFinite {p = p} n j b) d k i =
    reflect (b (index j i)) (project n j p i (weaken k d))
  reflect (bEquiv b fw bw) d = reflect b (mp (ax bw) d)

-- Negative-basis encoding of precisely the bounded grammar used by PW.run.
embed : Formula → Env → F
embed PW.top ρ = ground yesP
embed PW.bot ρ = ground noP
embed (PW.eq t u) ρ = ground (translate (PW.eq t u) ρ)
embed (PW.lt t u) ρ = ground (translate (PW.lt t u) ρ)
embed (PW.rel t) ρ = ground (translate (PW.rel t) ρ)
embed (PW.neg a) ρ = neg (embed a ρ)
embed (PW.conj a b) ρ = neg (embed a ρ ⊃ neg (embed b ρ))
embed (PW.disj a b) ρ = neg (embed a ρ) ⊃ embed b ρ
embed (PW.imp a b) ρ = embed a ρ ⊃ embed b ρ
embed (PW.allB t a) ρ = finite (PW.evalT t ρ) zero (λ i → embed a (extend i ρ))
embed (PW.exB t a) ρ = neg (finite (PW.evalT t ρ) zero (λ i → neg (embed a (extend i ρ))))

bounded : ∀ a ρ → Bounded (embed a ρ) (translate a ρ)
bounded PW.top ρ = bAtom
bounded PW.bot ρ = bAtom
bounded (PW.eq t u) ρ = bAtom
bounded (PW.lt t u) ρ = bAtom
bounded (PW.rel t) ρ = bAtom
bounded (PW.neg a) ρ = bEquiv (bArr (bounded a ρ) bAtom) ni ne
bounded (PW.conj a b) ρ =
  bEquiv (bArr (bArr (bounded a ρ) (bArr (bounded b ρ) bAtom)) bAtom) ci ce
bounded (PW.disj a b) ρ = bEquiv (bArr (bArr (bounded a ρ) bAtom) (bounded b ρ)) oi oe
bounded (PW.imp a b) ρ = bArr (bounded a ρ) (bounded b ρ)
bounded (PW.allB t a) ρ = bFinite _ _ (λ i → bounded a (extend i ρ))
bounded (PW.exB t a) ρ = bEquiv
  (bArr (bFinite _ _ (λ i → bArr (bounded a (extend i ρ)) bAtom)) bAtom)
  (ei _ _ _) (ee _ _ _)

-- Crucially the step is probed using a fresh assumption; the accumulated
-- base proof is passed only to MP, never to the supplied step transformer.
chain : ∀ {Γ} (P : Nat → Prop) → Γ ⊢ P zero →
  ((i : Nat) → Γ ⊢ (P i ⇒ P (suc i))) → (n : Nat) → Γ ⊢ P n
chain P base steps zero = base
chain P base steps (suc n) = mp (steps n) (chain P base steps n)

induct : ∀ {Γ} (A : Nat → F) (P : Nat → Prop) (b : ∀ i → Bounded (A i) (P i)) →
  Real (A zero) Γ → Real (every (λ i → A i ⊃ A (suc i))) Γ →
  Real (every A) Γ
induct A P b base step k n = reflect (b n)
  (chain P (weaken k (readback (b zero) base))
    (λ i → deduct (readback (b (suc i))
       (step (k then there) i same (reflect (b i) (hyp here)))) ) n)

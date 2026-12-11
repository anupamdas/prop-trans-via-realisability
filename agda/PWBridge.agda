{-# OPTIONS --safe --without-K #-}
module PWBridge where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
import PW as P
import Hilbert as H
import HilbertSource as S
open H using (_⊢_; _⊃_; _⇒_; Real; same; weaken; ax; mp)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Explicit de Bruijn substitutions. Only the body of a quantifier sees its new variable.
Sub = Nat → P.Term

renameT : (Nat → Nat) → P.Term → P.Term
renameT r (P.var x) = P.var (r x)
renameT r (P.lit n) = P.lit n
renameT r (P.add s t) = P.add (renameT r s) (renameT r t)
renameT r (P.mul s t) = P.mul (renameT r s) (renameT r t)

subT : Sub → P.Term → P.Term
subT σ (P.var x) = σ x
subT σ (P.lit n) = P.lit n
subT σ (P.add s t) = P.add (subT σ s) (subT σ t)
subT σ (P.mul s t) = P.mul (subT σ s) (subT σ t)

lift : Sub → Sub
lift σ zero = P.var zero
lift σ (suc x) = renameT suc (σ x)

plug : P.Term → Sub
plug t zero = t
plug t (suc i) = P.var i

subB : Sub → P.Formula → P.Formula
subB σ P.top = P.top
subB σ P.bot = P.bot
subB σ (P.eq s t) = P.eq (subT σ s) (subT σ t)
subB σ (P.lt s t) = P.lt (subT σ s) (subT σ t)
subB σ (P.rel t) = P.rel (subT σ t)
subB σ (P.neg a) = P.neg (subB σ a)
subB σ (P.conj a b) = P.conj (subB σ a) (subB σ b)
subB σ (P.disj a b) = P.disj (subB σ a) (subB σ b)
subB σ (P.imp a b) = P.imp (subB σ a) (subB σ b)
subB σ (P.allB t a) = P.allB (subT σ t) (subB (lift σ) a)
subB σ (P.exB t a) = P.exB (subT σ t) (subB (lift σ) a)

data First : Set where
  bounded : P.Formula → First
  arr : First → First → First
  all : First → First

meaning : First → S.Judgement
meaning (bounded a) = H.embed a
meaning (arr a b) = meaning a S.implies meaning b
meaning (all a) = S.forallJ (meaning a)

sub : Sub → First → First
sub σ (bounded a) = bounded (subB σ a)
sub σ (arr a b) = arr (sub σ a) (sub σ b)
sub σ (all a) = all (sub (lift σ) a)

Cor : Sub → P.Env → P.Env → Set
Cor σ ρ ξ = ∀ i → P.evalT (σ i) ρ ≡ ξ i

shift-law : ∀ t n ρ → P.evalT (renameT suc t) (P.extend n ρ) ≡ P.evalT t ρ
shift-law (P.var i) n ρ = refl
shift-law (P.lit i) n ρ = refl
shift-law (P.add s t) n ρ rewrite shift-law s n ρ | shift-law t n ρ = refl
shift-law (P.mul s t) n ρ rewrite shift-law s n ρ | shift-law t n ρ = refl

lift-law : ∀ σ ρ ξ → Cor σ ρ ξ → ∀ i → Cor (lift σ) (P.extend i ρ) (P.extend i ξ)
lift-law σ ρ ξ h i zero = refl
lift-law σ ρ ξ h i (suc j) rewrite shift-law (σ j) i ρ = h j

plug-law : ∀ t ρ → Cor (plug t) ρ (P.extend (P.evalT t ρ) ρ)
plug-law t ρ zero = refl
plug-law t ρ (suc i) = refl

sub-term : ∀ t σ ρ ξ → Cor σ ρ ξ → P.evalT (subT σ t) ρ ≡ P.evalT t ξ
sub-term (P.var i) σ ρ ξ h = h i
sub-term (P.lit n) σ ρ ξ h = refl
sub-term (P.add s t) σ ρ ξ h rewrite sub-term s σ ρ ξ h | sub-term t σ ρ ξ h = refl
sub-term (P.mul s t) σ ρ ξ h rewrite sub-term s σ ρ ξ h | sub-term t σ ρ ξ h = refl

build-cong : ∀ n j f g → (∀ i → f i ≡ g i) → P.build n j f ≡ P.build n j g
build-cong zero j f g e = refl
build-cong (suc n) j f g e rewrite e j | build-cong n (suc j) f g e = refl

bounded-sub : ∀ a σ ρ ξ → Cor σ ρ ξ → P.translate (subB σ a) ρ ≡ P.translate a ξ
bounded-sub P.top σ ρ ξ h = refl
bounded-sub P.bot σ ρ ξ h = refl
bounded-sub (P.eq s t) σ ρ ξ h rewrite sub-term s σ ρ ξ h | sub-term t σ ρ ξ h = refl
bounded-sub (P.lt s t) σ ρ ξ h rewrite sub-term s σ ρ ξ h | sub-term t σ ρ ξ h = refl
bounded-sub (P.rel t) σ ρ ξ h rewrite sub-term t σ ρ ξ h = refl
bounded-sub (P.neg a) σ ρ ξ h rewrite bounded-sub a σ ρ ξ h = refl
bounded-sub (P.imp a b) σ ρ ξ h rewrite bounded-sub a σ ρ ξ h | bounded-sub b σ ρ ξ h = refl
bounded-sub (P.disj a b) σ ρ ξ h rewrite bounded-sub a σ ρ ξ h | bounded-sub b σ ρ ξ h = refl
bounded-sub (P.conj a b) σ ρ ξ h rewrite bounded-sub a σ ρ ξ h | bounded-sub b σ ρ ξ h = refl
bounded-sub (P.allB t a) σ ρ ξ h rewrite sub-term t σ ρ ξ h =
  cong P.allP (build-cong (P.evalT t ξ) zero _ _ (λ i → bounded-sub a (lift σ) _ _ (lift-law σ ρ ξ h i)))
bounded-sub (P.exB t a) σ ρ ξ h rewrite sub-term t σ ρ ξ h =
  cong P.anyP (build-cong (P.evalT t ξ) zero _ _ (λ i → bounded-sub a (lift σ) _ _ (lift-law σ ρ ξ h i)))

record Both (A B : Set) : Set where
  constructor both
  field forward : A → B
        backward : B → A
open Both

transport : ∀ {p q Γ} → p ≡ q → Γ ⊢ p → Γ ⊢ q
transport refl d = d

sym : ∀ {A : Set} {p q : A} → p ≡ q → q ≡ p
sym refl = refl

substitution : ∀ a σ ρ ξ → Cor σ ρ ξ → ∀ {Γ} →
  Both (Real (meaning (sub σ a) ρ) Γ) (Real (meaning a ξ) Γ)
substitution (bounded a) σ ρ ξ h =
  let left = H.bounded (subB σ a) ρ
      right = H.bounded a ξ
      e = bounded-sub a σ ρ ξ h
  in both (λ r → H.reflect right (transport e (H.readback left r)))
          (λ r → H.reflect left (transport (sym e) (H.readback right r)))
substitution (arr a b) σ ρ ξ h =
  both (λ f j r → forward (substitution b σ ρ ξ h) (f j (backward (substitution a σ ρ ξ h) r)))
       (λ f j r → backward (substitution b σ ρ ξ h) (f j (forward (substitution a σ ρ ξ h) r)))
substitution (all a) σ ρ ξ h =
  both (λ f j i → forward (substitution a (lift σ) _ _ (lift-law σ ρ ξ h i)) (f j i))
       (λ f j i → backward (substitution a (lift σ) _ _ (lift-law σ ρ ξ h i)) (f j i))

-- Realisers of a guard are derivations, including in inconsistent worlds.
-- Hence a false guard gives an object-language explosion, not an impossible Agda pattern.
explode : ∀ A {Γ} → Γ ⊢ P.noP → Real A Γ
explode A p = H.stable A (λ i _ → weaken i p)

data Match (x y : Nat) : Set where
  equal : x ≡ y → Match x y
  unequal : (x == y) ≡ false → Match x y

compare : ∀ x y → Match x y
compare zero zero = equal refl
compare zero (suc y) = unequal refl
compare (suc x) zero = unequal refl
compare (suc x) (suc y) with compare x y
... | equal p = equal (cong suc p)
... | unequal p = unequal p

equals : P.Term → P.Term → S.Judgement
equals s t = H.embed (P.eq s t)

inst : First → P.Term → First
inst a t = sub (plug t) a

-- Equality substitutivity applies to arbitrary first-order formulas, including
-- those with unbounded quantifiers, and R can occur under any binder.
substitutive : ∀ A s t ρ {Γ} →
  Real (equals s t ρ ⊃ meaning (inst A s) ρ ⊃ meaning (inst A t) ρ) Γ
substitutive A s t ρ i eq-proof j proof with compare (P.evalT s ρ) (P.evalT t ρ)
... | unequal no = explode (meaning (inst A t) ρ) (weaken j (transport (cong P.constant no) eq-proof))
... | equal yes =
  backward (substitution A (plug t) ρ _ (plug-law t ρ))
    (coerce A ρ yes (forward (substitution A (plug s) ρ _ (plug-law s ρ)) proof))
  where
  coerce : ∀ A ρ {s t Γ} → s ≡ t → Real (meaning A (P.extend s ρ)) Γ → Real (meaning A (P.extend t ρ)) Γ
  coerce A ρ refl x = x

index-suc : ∀ {n} j (i : H.Fin n) → H.index (suc j) i ≡ suc (H.index j i)
index-suc j H.fz = refl
index-suc j (H.fs i) = index-suc (suc j) i

index-small : ∀ n (i : H.Fin n) → (H.index 0 i < n) ≡ true
index-small (suc n) H.fz = refl
index-small (suc n) (H.fs i) rewrite index-suc 0 i = index-small n i

asFin : ∀ n i → (i < n) ≡ true → H.Fin n
asFin (suc n) zero p = H.fz
asFin (suc n) (suc i) p = H.fs (asFin n i p)

asFin-index : ∀ n i (p : (i < n) ≡ true) → H.index 0 (asFin n i p) ≡ i
asFin-index (suc n) zero p = refl
asFin-index (suc n) (suc i) p rewrite index-suc 0 (asFin n i p) | asFin-index n i p = refl

At : Nat → (Nat → H.F) → H.F
At n A = H.every (λ i → H.ground (P.constant (i < n)) ⊃ A i)

boolCase : (b : Bool) → ∀ {C : Set} → (b ≡ true → C) → (b ≡ false → C) → C
boolCase true yes no = yes refl
boolCase false yes no = no refl

castAt : (A : Nat → H.F) → ∀ {i j Γ} → i ≡ j → Real (A i) Γ → Real (A j) Γ
castAt A refl a = a

guard-to-finite : ∀ n A {Γ} → Real (At n A) Γ → Real (H.finite n 0 A) Γ
guard-to-finite n A f k i =
  f k (H.index 0 i) same (transport (sym (cong P.constant (index-small n i))) (ax H.truth))

finite-to-guard : ∀ n A {Γ} → Real (H.finite n 0 A) Γ → Real (At n A) Γ
finite-to-guard n A f k i j d =
  boolCase (i < n)
    (λ h → castAt A (asFin-index n i h) (f (k H.then j) (asFin n i h)))
    (λ h → explode (A i) (transport (cong P.constant h) d))

-- Reconstruct the usual unbounded-quantifier-plus-guard spelling.
asGuard : P.Term → P.Formula → First
asGuard t a = all (arr (bounded (P.lt (P.var 0) (renameT suc t))) (bounded a))

guard-meaning : ∀ t a ρ {Γ} →
  Both (Real (meaning (asGuard t a) ρ) Γ)
       (Real (At (P.evalT t ρ) (λ i → H.embed a (P.extend i ρ))) Γ)
guard-meaning t a ρ = both
  (λ f j i k d → f j i k (transport (sym (cong (λ b → P.constant (i < b)) (shift-law t i ρ))) d))
  (λ f j i k d → f j i k (transport (cong (λ b → P.constant (i < b)) (shift-law t i ρ)) d))

guarded-binder : ∀ t a ρ {Γ} →
  Both (Real (meaning (asGuard t a) ρ) Γ) (Real (H.embed (P.allB t a) ρ) Γ)
guarded-binder t a ρ = both
  (λ f → guard-to-finite (P.evalT t ρ) _ (forward (guard-meaning t a ρ) f))
  (λ f → backward (guard-meaning t a ρ) (finite-to-guard (P.evalT t ρ) _ f))

successor : P.Term → P.Term
successor t = P.add (P.lit 1) t

advanceSub : Sub
advanceSub zero = successor (P.var 0)
advanceSub (suc i) = P.var (suc i)

advance-law : ∀ i ρ → Cor advanceSub (P.extend i ρ) (P.extend (suc i) ρ)
advance-law i ρ zero = refl
advance-law i ρ (suc j) = refl

inductionFormula : P.Formula → First
inductionFormula b = arr (inst (bounded b) (P.lit 0))
  (arr (all (arr (bounded b) (bounded (subB advanceSub b)))) (all (bounded b)))

induct-concrete : ∀ b ρ {Γ} → Real (meaning (inductionFormula b) ρ) Γ
induct-concrete b ρ k base j step = H.induct A p c
  (H.future (A 0) j (forward (substitution (bounded b) (plug (P.lit 0)) ρ _ (plug-law (P.lit 0) ρ)) base))
  (λ h i q previous → forward (substitution (bounded b) advanceSub _ _ (advance-law i ρ)) (step h i q previous))
  where
  A = λ i → H.embed b (P.extend i ρ)
  p = λ i → P.translate b (P.extend i ρ)
  c = λ i → H.bounded b (P.extend i ρ)

notF : First → First
notF a = arr a (bounded P.bot)

shiftSub : Sub
shiftSub i = P.var (suc i)

shift-lawF : ∀ i ρ → Cor shiftSub (P.extend i ρ) ρ
shift-lawF i ρ j = refl

-- Primitive bounded Booleans and their equivalent negative Hilbert syntax.
-- Each conversion is a finite syntax constructor, without semantic callbacks.
data Spelling : First → First → Set where
  implies-form : ∀ p q → Spelling (bounded (P.imp p q)) (arr (bounded p) (bounded q))
  not-form : ∀ p → Spelling (bounded (P.neg p)) (notF (bounded p))
  and-form : ∀ p q → Spelling (bounded (P.conj p q)) (notF (arr (bounded p) (notF (bounded q))))
  or-form : ∀ p q → Spelling (bounded (P.disj p q)) (arr (notF (bounded p)) (bounded q))
  all-form : ∀ t p → Spelling (bounded (P.allB t p)) (asGuard t p)
  ex-form : ∀ t p → Spelling (bounded (P.exB t p)) (notF (asGuard t (P.neg p)))

spelling : ∀ {A B} → Spelling A B → ∀ ρ {Γ} →
  Both (Real (meaning A ρ) Γ) (Real (meaning B ρ) Γ)
spelling (implies-form p q) ρ = both (λ x → x) (λ x → x)
spelling (not-form p) ρ = both (λ x → x) (λ x → x)
spelling (and-form p q) ρ = both (λ x → x) (λ x → x)
spelling (or-form p q) ρ = both (λ x → x) (λ x → x)
spelling (all-form t p) ρ = both (backward (guarded-binder t p ρ)) (forward (guarded-binder t p ρ))
spelling (ex-form t p) ρ = both
  (λ f j a → f j (forward (guarded-binder t (P.neg p) ρ) a))
  (λ f j a → f j (backward (guarded-binder t (P.neg p) ρ) a))

-- Number variables and source formulas are now entirely first-order data.
-- The only parameter below chooses a concrete list of numerical axioms.
reflexive-eq : ∀ n → (n == n) ≡ true
reflexive-eq zero = refl
reflexive-eq (suc n) = reflexive-eq n

NumericalSound : (First → Set) → Set
NumericalSound N = ∀ {a} → N a → ∀ ρ {Γ} → Real (meaning a ρ) Γ

data Derivation (Numerical : First → Set) : First → Set where
  kS : ∀ a b → Derivation Numerical (arr a (arr b a))
  sS : ∀ a b c → Derivation Numerical (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))
  dneS : ∀ a → Derivation Numerical (arr (notF (notF a)) a)
  instS : ∀ a t → Derivation Numerical (arr (all a) (inst a t))
  distS : ∀ a b → Derivation Numerical
    (arr (all (arr (sub shiftSub a) b)) (arr a (all b)))
  mpS : ∀ {a b} → Derivation Numerical (arr a b) → Derivation Numerical a → Derivation Numerical b
  genS : ∀ {a} → Derivation Numerical a → Derivation Numerical (all a)
  indS : ∀ b → Derivation Numerical (inductionFormula b)
  reflS : ∀ t → Derivation Numerical (bounded (P.eq t t))
  numeralS : ∀ n → Derivation Numerical (bounded (P.eq (P.lit (suc n)) (successor (P.lit n))))
  equalityS : ∀ a s t → Derivation Numerical
    (arr (bounded (P.eq s t)) (arr (inst a s) (inst a t)))
  numericalS : ∀ a → Numerical a → Derivation Numerical a
  unfoldS : ∀ {a b} → Spelling a b → Derivation Numerical a → Derivation Numerical b
  foldS : ∀ {a b} → Spelling a b → Derivation Numerical b → Derivation Numerical a

interpret : ∀ {N a} → NumericalSound N → Derivation N a → ∀ ρ {Γ} → Real (meaning a ρ) Γ
interpret N (kS a b) ρ j x k _ = H.future (meaning a ρ) k x
interpret N (sS a b c) ρ j f k g l x = f (k H.then l) x same (g l x)
interpret N (dneS a) ρ j x = H.stable (meaning a ρ) x
interpret N (instS a t) ρ j f =
  backward (substitution a (plug t) ρ _ (plug-law t ρ)) (f same (P.evalT t ρ))
interpret N (distS a b) ρ j f k x l n =
  f (k H.then l) n same
    (backward (substitution a shiftSub (P.extend n ρ) ρ (shift-lawF n ρ)) (H.future (meaning a ρ) l x))
interpret N (mpS f x) ρ = interpret N f ρ same (interpret N x ρ)
interpret N (genS x) ρ j i = interpret N x (P.extend i ρ)
interpret N (indS b) ρ = induct-concrete b ρ
interpret N (reflS t) ρ = transport (sym (cong P.constant (reflexive-eq (P.evalT t ρ)))) (ax H.truth)
interpret N (numeralS n) ρ = transport (sym (cong P.constant (reflexive-eq (suc n)))) (ax H.truth)
interpret N (equalityS a s t) ρ = substitutive a s t ρ
interpret N (numericalS a axiom) ρ = N axiom ρ
interpret N (unfoldS c d) ρ = forward (spelling c ρ) (interpret N d ρ)
interpret N (foldS c d) ρ = backward (spelling c ρ) (interpret N d ρ)

translate-derivation : ∀ {N} → NumericalSound N → ∀ b →
  Derivation N (all (bounded b)) → (n : Nat) → [] ⊢ P.run b n
translate-derivation numeric b d n =
  H.readback (H.bounded b (P.input n)) (interpret numeric d (λ _ → 0) same n)

-- This source proof uses induction with an arbitrary oracle R. Its
-- translated proof actually generates the base and n separate MP steps.
identity : ∀ {N} a → Derivation N (arr a a)
identity a = mpS (mpS (sS a (arr a a) a) (kS a (arr a a))) (kS a a)

reflexive : P.Term → P.Formula
reflexive t = P.imp (P.rel t) (P.rel t)

reflexivity : ∀ {N} t → Derivation N (bounded (reflexive t))
reflexivity t = foldS (implies-form (P.rel t) (P.rel t)) (identity (bounded (P.rel t)))

induction-example : ∀ {N} → Derivation N (all (bounded (reflexive (P.var 0))))
induction-example =
  mpS (mpS (indS (reflexive (P.var 0))) (reflexivity (P.lit 0)))
    (genS (mpS (kS (bounded (reflexive (successor (P.var 0)))) (bounded (reflexive (P.var 0))))
               (reflexivity (successor (P.var 0)))))

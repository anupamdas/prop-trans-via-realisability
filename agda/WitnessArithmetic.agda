{-# OPTIONS --safe --without-K #-}
module WitnessArithmetic where

-- A concrete finite-signature theory for the witness compiler. Its
-- equality rules and defining equations are interpreted below. The
-- construction uses a finite truth-table Hilbert proof for each axiom;
-- this file establishes qualitative soundness, with no feasibility claim.
import Cook as C
import CookCorrect as CC
import CookNat as CN
import CookArithmetic as A
import Witness as W
import WitnessCook as B
import WitnessSource as H
import WitnessTruth as T
import WitnessFinite as J
import WitnessIndexed as I
import WitnessIdentity as Identity
import WitnessNet as N
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ)
open W using (F; bot; _⇒_; Der; Empty; Ctx; Holds; tt; _·_; eval; at)

symHom : ∀ σ → CC.Hom J.symOps C.boolean (eval σ)
symHom σ = record
  { zz = refl; oo = refl
  ; ii = λ x → CC.Hom.ii k (W.fixed x)
  ; aa = λ x y → CC.Hom.aa k (W.fixed x) (W.fixed y)
  ; vv = λ x y → CC.Hom.vv k (W.fixed x) (W.fixed y)
  ; xx' = λ x y → CC.Hom.xx' k (W.fixed x) (W.fixed y) }
  where k = B.kit-correct σ W.ε

test-correct : ∀ σ (f : C.Formula) (e : J.Params) →
  eval σ (J.Sym.form f e) ≡ CN.formNat f (B.paramValues σ e)
test-correct σ f e = N.trans (CC.Lift.forms J.symOps C.boolean (eval σ) (symHom σ) f e)
                               (CN.form-correct f _)

eqTrue : ∀ a → Holds (a == a)
eqTrue zero = tt
eqTrue (suc a) = eqTrue a

eqFrom : ∀ {a b} → Holds (a == b) → a ≡ b
eqFrom {zero} {zero} h = refl
eqFrom {suc a} {suc b} h = N.cong suc (eqFrom {a} {b} h)

trueFrom : ∀ {a b : Nat} → a ≡ b → Holds (a == b)
trueFrom {a} refl = eqTrue a

-- Axiom shapes allow any finite number of equality premises.
data Law : Set where
  equals less : C.Term → C.Term → Law
  absurd : Law
  whenEqual whenLess : C.Term → C.Term → Law → Law

shape : Law → J.Form
shape (equals t u) = J.closedTest (C.eq t u)
shape (less t u) = J.closedTest (C.lt t u)
shape (whenLess t u l) = J.closedTest (C.lt t u) J.⊃ shape l
shape absurd = J.falsum
shape (whenEqual t u l) = J.closedTest (C.eq t u) J.⊃ shape l

test : Law → J.Params → F
test (equals t u) e = J.Sym.form (C.eq t u) e
test (less t u) e = J.Sym.form (C.lt t u) e
test (whenLess t u l) e = J.Sym.form (C.lt t u) e ⇒ test l e
test absurd e = bot
test (whenEqual t u l) e = J.Sym.form (C.eq t u) e ⇒ test l e

data Void : Set where

Meaning : Law → List Nat → Set
Meaning (equals t u) e = A.termNat t e ≡ A.termNat u e
Meaning (less t u) e = Holds (A.termNat t e < A.termNat u e)
Meaning (whenLess t u l) e = Holds (A.termNat t e < A.termNat u e) → Meaning l e
Meaning absurd e = Void
Meaning (whenEqual t u l) e = A.termNat t e ≡ A.termNat u e → Meaning l e

toTruth : ∀ l σ e → Meaning l (B.paramValues σ e) → Holds (eval σ (test l e))
toTruth (equals t u) σ e h rewrite test-correct σ (C.eq t u) e = trueFrom h
toTruth (less t u) σ e p rewrite test-correct σ (C.lt t u) e = p
toTruth (whenLess t u l) σ e h rewrite test-correct σ (C.lt t u) e =
  W.intro {A.termNat t es < A.termNat u es} (λ p → toTruth l σ e (h p))
  where es = B.paramValues σ e
toTruth absurd σ e ()
toTruth (whenEqual t u l) σ e h rewrite test-correct σ (C.eq t u) e =
  W.intro {A.termNat t es == A.termNat u es} (λ p → toTruth l σ e (h (eqFrom p)))
  where es = B.paramValues σ e

fromGround : ∀ {Γ} l e → Der Γ (test l e) → H.Real (I.meaning (shape l) e) Γ
fromGround (equals t u) e d = H.up d
fromGround (less t u) e d = H.up d
fromGround (whenLess t u l) e d j (H.up p) = fromGround l e (W.rename j d · p)
fromGround absurd e d = H.up d
fromGround (whenEqual t u l) e d j (H.up p) = fromGround l e (W.rename j d · p)

replace : C.Term → C.Term → C.Term
replace (C.var zero) t = t
replace (C.var (suc i)) t = C.var i
replace (C.lit i) t = C.lit i
replace (C.succ u) t = C.succ (replace u t)
replace (C.half u) t = C.half (replace u t)
replace (C.dbl u) t = C.dbl (replace u t)
replace (C.plus u v) t = C.plus (replace u t) (replace v t)
replace (C.times u v) t = C.times (replace u t) (replace v t)

replace-ok : ∀ u t e → A.termNat (replace u t) e ≡ A.termNat u (A.termNat t e ∷ e)
replace-ok (C.var zero) t e = refl
replace-ok (C.var (suc i)) t e = refl
replace-ok (C.lit i) t e = refl
replace-ok (C.succ u) t e rewrite replace-ok u t e = refl
replace-ok (C.half u) t e rewrite replace-ok u t e = refl
replace-ok (C.dbl u) t e rewrite replace-ok u t e = refl
replace-ok (C.plus u v) t e rewrite replace-ok u t e | replace-ok v t e = refl
replace-ok (C.times u v) t e rewrite replace-ok u t e | replace-ok v t e = refl

-- Binary word operations and addition/multiplication are actual Cook
-- operators. Values are untruncated naturals with zero-padding.
data Scheme : Law → Set where
  equality : ∀ t → Scheme (equals t t)
  symmetry : ∀ s t → Scheme (whenEqual s t (equals t s))
  transitivity : ∀ s t u → Scheme (whenEqual s t (whenEqual t u (equals s u)))
  congruence : ∀ u s t → Scheme (whenEqual s t (equals (replace u s) (replace u t)))
  noSuccessorZero : ∀ t → Scheme (whenEqual (C.succ t) (C.lit 0) absurd)
  successorInjective : ∀ t u → Scheme (whenEqual (C.succ t) (C.succ u) (equals t u))
  noLessZero : ∀ t → Scheme (whenLess t (C.lit 0) absurd)
  zeroLessSuc : ∀ t → Scheme (less (C.lit 0) (C.succ t))
  lessSuc : ∀ t u → Scheme (whenLess t u (less (C.succ t) (C.succ u)))
  lessPred : ∀ t u → Scheme (whenLess (C.succ t) (C.succ u) (less t u))
  addZero : ∀ t → Scheme (equals (C.plus (C.lit 0) t) t)
  addSuc : ∀ t u → Scheme (equals (C.plus (C.succ t) u) (C.succ (C.plus t u)))
  mulZero : ∀ t → Scheme (equals (C.times (C.lit 0) t) (C.lit 0))
  mulSuc : ∀ t u → Scheme (equals (C.times (C.succ t) u) (C.plus u (C.times t u)))
  dblAdd : ∀ t → Scheme (equals (C.dbl t) (C.plus t t))
  halfZero : Scheme (equals (C.half (C.lit 0)) (C.lit 0))
  halfOne : Scheme (equals (C.half (C.lit 1)) (C.lit 0))
  halfSucSuc : ∀ t → Scheme (equals (C.half (C.succ (C.succ t))) (C.succ (C.half t)))
  halfEven : ∀ t → Scheme (equals (C.half (C.dbl t)) t)
  halfOdd : ∀ t → Scheme (equals (C.half (C.succ (C.dbl t))) t)

valid : ∀ {l} → Scheme l → ∀ e → Meaning l e
valid (equality t) e = refl
valid (symmetry s t) e = N.sym
valid (transitivity s t u) e = N.trans
valid (congruence u s t) e p = N.trans (replace-ok u s e)
  (N.trans (N.cong (λ x → A.termNat u (x ∷ e)) p) (N.sym (replace-ok u t e)))
valid (noSuccessorZero t) e ()
valid (successorInjective t u) e p = N.cong pred p
  where
  pred : Nat → Nat
  pred zero = zero
  pred (suc n) = n
valid (noLessZero t) e h = low (A.termNat t e) h
  where
  low : ∀ n → Holds (n < 0) → Void
  low zero ()
  low (suc n) ()
valid (zeroLessSuc t) e = tt
valid (lessSuc t u) e h = h
valid (lessPred t u) e h = h
valid (addZero t) e = refl
valid (addSuc t u) e = refl
valid (mulZero t) e = refl
valid (mulSuc t u) e = refl
valid (dblAdd t) e = N.sym (A.twice (A.termNat t e))
valid halfZero e = refl
valid halfOne e = refl
valid (halfSucSuc t) e = refl
valid (halfEven t) e = A.half-double false (A.termNat t e)
valid (halfOdd t) e = A.half-double true (A.termNat t e)

weakenTerm : ∀ t w e → J.Sym.term (B.liftTerm t) (w ∷ e) ≡ J.Sym.term t e
weakenTerm (C.var i) w e = refl
weakenTerm (C.lit i) w e = refl
weakenTerm (C.succ t) w e rewrite weakenTerm t w e = refl
weakenTerm (C.half t) w e rewrite weakenTerm t w e = refl
weakenTerm (C.dbl t) w e rewrite weakenTerm t w e = refl
weakenTerm (C.plus t u) w e rewrite weakenTerm t w e | weakenTerm u w e = refl
weakenTerm (C.times t u) w e rewrite weakenTerm t w e | weakenTerm u w e = refl

bodyFor : C.Term → C.Formula
bodyFor t = C.eq (C.var 0) (B.liftTerm t)

-- Taking a term as its own bounded witness works at EVERY symbolic
-- width. This axiom uses direct bitwise Hilbert proofs instead of a
-- truth-table proof, and supplies an unconditional existential example.
selfMatrix : ∀ {Γ} t e →
  Der Γ (at (B.compileMatrix (I.width t e) (B.boundedBody t (bodyFor t)) e)
            (J.padded (I.width t e) (J.Sym.term t e)))
selfMatrix t e
  rewrite Identity.instantiateMatrix (B.boundedBody t (bodyFor t)) e
               (J.padded (I.width t e) (J.Sym.term t e))
        | Identity.exactWidth (J.Sym.term t e)
        | weakenTerm t (J.Sym.term t e) e =
  Identity.bothI (Identity.borrowSelf (J.Sym.term t e) W.ident) (Identity.eqSelf (J.Sym.term t e))

data Axiom : J.Form → Set where
  arithmetic : ∀ {l} → Scheme l → Axiom (shape l)
  matrixReflexivity : ∀ t → Axiom (J.matrixAt t (bodyFor t) t)

realise : I.AxiomsRealised Axiom
realise (matrixReflexivity t) e = H.up (selfMatrix t e)
realise (arithmetic {l} s) e = fromGround l e (T.complete (test l e)
  (λ σ → toTruth l σ e (valid s (B.paramValues σ e))))

-- Unconditional over this fixed arithmetic axiom basis. A finite source
-- proof may use arbitrary unbounded middle formulas and NP-induction.
compile : ∀ t c → J.Proof Axiom (J.all (J.exists≤ t c)) → (xs : List F) →
  let e = xs ∷ []; b = I.width t e; m = B.compileMatrix b (B.boundedBody t c) e
  in Σ (N.Net 0 b) (λ net → Der Empty (at m (N.toWord (N.run net J.emptyWires))))
compile t c = I.compile t c realise


-- A family of source derivations of ∀x ∃y≤t(x). y=t(x).
termWitness : ∀ t → J.Proof Axiom (J.all (J.exists≤ t (bodyFor t)))
termWitness t = J.gen (J.MP (J.witnessIntro t (bodyFor t) t) (J.extra (matrixReflexivity t)))

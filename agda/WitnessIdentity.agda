{-# OPTIONS --safe --without-K #-}
module WitnessIdentity where

import Witness as W
import WitnessSource as H
import WitnessCook as B
import WitnessFinite as J
import WitnessIndexed as I
import WitnessNet as N
import Cook as C
import CookCorrect as CC
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open W using (F; at; _⇒_; bot; Der; _·_; hyp; here; old; neg; ident; ded; wk; ax; Extend; Ctx; Word; Matrix; _▸_; ε)

module G = C.BitOps J.symOps
module Bits = C.Word J.symOps

nn : ∀ {Γ a} → Der Γ a → Der Γ (neg (neg a))
nn p = ded (hyp here · wk p)

bothI : ∀ {Γ a b} → Der Γ a → Der Γ b → Der Γ (G.both a b)
bothI p q = ded ((hyp here · wk p) · wk q)

bothFalseR : ∀ {Γ a b} → Der Γ (neg b) → Der Γ (neg (G.both a b))
bothFalseR p = ded (hyp here · W.under (wk p))

bothFalseL : ∀ {Γ a b} → Der Γ (neg a) → Der Γ (neg (G.both a b))
bothFalseL p = ded (hyp here · ded (W.under (wk (wk p) · hyp here)))

orFalse : ∀ {Γ a b} → Der Γ (neg a) → Der Γ (neg b) → Der Γ (neg (G.either a b))
orFalse n m = ded (wk m · (hyp here · wk n))

xorSelf : ∀ {Γ} (a : F) → Der Γ (neg (G.parity a a))
xorSelf {Γ} a = ax W.cases · ded positive · ded negative
  where
  positive : Der (Extend Γ a) (neg (G.parity a a))
  positive = bothFalseR (nn (bothI (hyp here) (hyp here)))
  negative : Der (Extend Γ (neg a)) (neg (G.parity a a))
  negative = bothFalseL (orFalse (hyp here) (hyp here))

eqSelf : ∀ {Γ} v → Der Γ (Bits.eqW v v)
eqSelf [] = ident
eqSelf (x ∷ xs) = bothI (xorSelf x) (eqSelf xs)

borrowSelf : ∀ {Γ h} v → Der Γ (neg h) → Der Γ (neg (Bits.borrow h v v))
borrowSelf [] nh = nh
borrowSelf (x ∷ xs) nh =
  borrowSelf xs (orFalse (nn ident) (bothFalseR nh))

-- Witness substitution commutes with the bit-level Cook compiler, also
-- under sharply bounded quantifiers. All six Boolean gate equalities hold
-- intensionally for the implicational presentation.
at-hom : ∀ {n} (w : Word n) → CC.Hom B.ops J.symOps (λ m → at m w)
at-hom w = record { zz = refl; oo = refl; ii = λ x → refl;
                    aa = λ x y → refl; vv = λ x y → refl; xx' = λ x y → refl }

envWord : ∀ {b} → Word b → List F
envWord {b} w = B.tab b (W.bit w)

mapFixed : ∀ {b} (w : Word b) → ∀ xs → C.map (λ m → at m w) (C.map W.fixed xs) ≡ xs
mapFixed w [] = refl
mapFixed w (x ∷ xs) rewrite mapFixed w xs = refl

mapAllFixed : ∀ {b} (w : Word b) → ∀ e → C.map (C.map (λ m → at m w)) (C.map (C.map W.fixed) e) ≡ e
mapAllFixed w [] = refl
mapAllFixed w (x ∷ xs) rewrite mapFixed w x | mapAllFixed w xs = refl

instantiateMatrix : ∀ {b} c e (w : Word b) →
  at (B.compileMatrix b c e) w ≡ J.Sym.form c (envWord w ∷ e)
instantiateMatrix {b} c e w = N.trans (CC.Lift.forms B.ops J.symOps (λ m → at m w) (at-hom w) c _)
  (N.cong (J.Sym.form c) env)
  where
  env : C.map (C.map (λ m → at m w)) (B.tab b W.arg ∷ C.map (C.map W.fixed) e) ≡ envWord w ∷ e
  env rewrite B.map-tab (λ m → at m w) b W.arg | mapAllFixed w e = refl

exactWidth : ∀ xs → envWord (J.padded (C.len xs) xs) ≡ xs
exactWidth [] = refl
exactWidth (x ∷ xs) = N.cong (λ v → x ∷ v) (exactWidth xs)

t = C.var 0
c = C.eq (C.var 0) (C.var 1)
v = C.var 0

-- y=x, with bound x. This ordinary arithmetic axiom is verified at
-- every symbolic assignment by actual Hilbert proofs of the ripple-borrow
-- comparison and bitwise equality, including the empty and padded words.
data EqualityAxiom : J.Form → Set where
  copy : EqualityAxiom (J.matrixAt t c v)

arith : ∀ {Γ} (e : J.Params) → Der Γ
  (at (B.compileMatrix (I.width t e) (B.boundedBody t c) e)
     (J.padded (I.width t e) (J.Sym.term v e)))
arith [] rewrite instantiateMatrix (B.boundedBody t c) [] ε = bothI ident ident
arith (x ∷ xs)
  rewrite instantiateMatrix (B.boundedBody t c) (x ∷ xs) (J.padded (C.len x) x)
        | exactWidth x = bothI (borrowSelf x ident) (eqSelf x)

realised : I.AxiomsRealised EqualityAxiom
realised copy e = H.up (arith e)

-- The source proof has three rules and gives an input-dependent witness
-- of the arithmetic formula ∀x ∃y≤x. y=x.
source : J.Proof EqualityAxiom (J.all (J.exists≤ t c))
source = J.gen (J.MP (J.witnessIntro t c v) (J.extra copy))

compileCopy = I.compile t c realised source

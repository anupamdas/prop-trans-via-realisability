{-# OPTIONS --safe --without-K #-}
module WitnessIndexed where

import WitnessFinite as J
import WitnessSource as H
import WitnessReal as R
import WitnessCook as B
import WitnessNet as N
import WitnessCompile as L
import Witness as W
import Cook as C
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open W using (F; Word; Matrix; at; Empty; Der; Ctx; Incl; Extend; name; hyp; here; old)

-- The matrix at each prefix may have a different witness width. Only the
-- symbolic input word is fixed. Unbounded source quantifiers are genuine
-- quantifiers over symbolic words of ANY length.
induct : (width : List F → Nat) (m : (xs : List F) → Matrix (width xs)) →
  ∀ {Γ} → R.Negative (m []) Γ →
  ((d : F) (xs : List F) → ∀ {Δ} → Incl Γ Δ →
    R.Negative (m xs) Δ → R.Negative (m (d ∷ xs)) Δ) →
  ∀ xs → Σ (Word (width xs)) (λ v → Der Γ (at (m xs) v))
induct width m base step [] = R.readExists (m []) base
induct width m base step (d ∷ xs) with induct width m base step xs
... | u , p with R.readExists (m (d ∷ xs))
                      (step d xs old (R.reflectExists (m xs) (u , hyp here)))
...   | v , q = v , name p q

width : C.Term → J.Params → Nat
width t e = C.len (J.Sym.term t e)

meaning : J.Form → J.Params → H.Ty
meaning J.falsum e = H.ground W.bot
meaning (J.closedTest a) e = H.ground (J.Sym.form a e)
meaning (a J.⊃ b) e = meaning a e H.⊃ meaning b e
meaning (J.all a) e = H.every (List F) (λ w → meaning a (w ∷ e))
meaning (J.weak a) e = meaning a (C.tail e)
meaning (J.inst t a) e = meaning a (J.Sym.term t e ∷ e)
meaning (J.parent a) e = meaning a (J.prev e)
meaning (J.matrixAt t c v) e = H.ground
  (at (B.compileMatrix (width t e) (B.boundedBody t c) e) (J.padded (width t e) (J.Sym.term v e)))
meaning (J.exists≤ t c) e = H.NP (B.compileMatrix (width t e) (B.boundedBody t c) e)

pind : ∀ t c e Γ → H.Real (meaning (J.indAxiom t c) e) Γ
pind t c e Γ i base j step k xs =
  H.upNP (m xs) (R.reflectExists (m xs) (induct w m
    (H.downNP (m []) (H.weaken (H.NP (m [])) (λ {a} z → k {a} (j {a} z)) base))
    (λ d ys h ih → H.downNP (m (d ∷ ys))
      (step (λ {a} z → h {a} (k {a} z)) (d ∷ ys) (λ z → z) (H.upNP (m ys) ih))) xs))
  where
  w = λ ys → width t (ys ∷ e)
  m = λ ys → B.compileMatrix (w ys) (B.boundedBody t c) (ys ∷ e)

AxiomsRealised : (J.Form → Set) → Set₁
AxiomsRealised Ax = ∀ {a} → Ax a → ∀ e {Γ} → H.Real (meaning a e) Γ

interpret : ∀ {Ax a} → AxiomsRealised Ax → J.Proof Ax a →
            ∀ e → H.Proof (meaning a e)
interpret T J.K e = H.K'
interpret T J.S e = H.S'
interpret T J.DN e = H.DN'
interpret T (J.MP f p) e = H.MP (interpret T f e) (interpret T p e)
interpret T (J.gen t) e = H.generalise (λ w → interpret T t (w ∷ e))
interpret T (J.ui a t) e = H.instantiate (J.Sym.term t e)
interpret T (J.dist a c) e = H.dist
interpret T (J.pind t c) e = H.interpretedAxiom (pind t c e _)
interpret T J.truth e = H.interpretedAxiom (H.up W.ident)
interpret T J.zeroEq e = H.interpretedAxiom (H.up W.ident)
interpret T (J.witnessIntro t c v) e = H.interpretedAxiom
  (λ i p → H.upNP m (R.reflectExists m (J.padded (width t e) (J.Sym.term v e) , H.Up.down p)))
  where m = B.compileMatrix (width t e) (B.boundedBody t c) e
interpret T J.zeroMatrix e = H.interpretedAxiom (H.up (J.zeroPadded (width (C.lit 0) e) e))
interpret T (J.extra h) e = H.interpretedAxiom (T h e)

-- Single entry point: choose the witness width from the bound at the
-- actual input, and generate both the net and its Frege correctness proof.
compile : ∀ {Ax} t c → AxiomsRealised Ax → J.Proof Ax (J.all (J.exists≤ t c)) →
          (xs : List F) →
  let e = xs ∷ []; b = width t e; m = B.compileMatrix b (B.boundedBody t c) e
  in Σ (N.Net 0 b) (λ net → Der Empty (at m (N.toWord (N.run net J.emptyWires))))
compile t c T p xs with R.readExists m (H.downNP m (H.interpret (interpret T p []) {Empty} (λ h → h) xs))
  where m = B.compileMatrix (width t (xs ∷ [])) (B.boundedBody t c) (xs ∷ [])
... | w , d = L.wordNet J.external w , cast (N.sym (J.compiledWord w)) d
  where
  e = xs ∷ []
  m = B.compileMatrix (width t e) (B.boundedBody t c) e
  cast : ∀ {u v} → u ≡ v → Der Empty (at m u) → Der Empty (at m v)
  cast refl q = q

{-# OPTIONS --safe --without-K #-}
module WitnessFinite where

import Cook as C
import Witness as W
import WitnessReal as R
import WitnessSource as H
import WitnessCook as B
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open W using (F; bot; _⇒_; Word; Matrix; at; Empty; Der; Incl; _·_; Fin; first; next; _▸_; ε)

-- Finite first-order syntax. 'weak' and 'inst' are explicit substitutions:
-- weak moves under one binder; inst substitutes the displayed term for the
-- new binder. 'parent' replaces the current numeral by its binary parent.
-- Each proof constructor has finitely many immediate subproofs.
data Form : Set where
  falsum : Form
  closedTest : C.Formula → Form
  _⊃_ : Form → Form → Form
  all : Form → Form
  weak : Form → Form
  inst : C.Term → Form → Form
  parent : Form → Form
  exists≤ : C.Term → C.Formula → Form
  matrixAt : C.Term → C.Formula → C.Term → Form
infixr 11 _⊃_

neg : Form → Form
neg a = a ⊃ falsum

indAxiom : C.Term → C.Formula → Form
indAxiom t c = let e = exists≤ t c in
  inst (C.lit 0) e ⊃ all (parent e ⊃ e) ⊃ all e

data Proof (Ax : Form → Set) : Form → Set where
  K : ∀ {a b} → Proof Ax (a ⊃ b ⊃ a)
  S : ∀ {a b c} → Proof Ax ((a ⊃ b ⊃ c) ⊃ (a ⊃ b) ⊃ a ⊃ c)
  DN : ∀ {a} → Proof Ax (neg (neg a) ⊃ a)
  MP : ∀ {a b} → Proof Ax (a ⊃ b) → Proof Ax a → Proof Ax b
  gen : ∀ {a} → Proof Ax a → Proof Ax (all a)
  ui : ∀ a t → Proof Ax (all a ⊃ inst t a)
  dist : ∀ a b → Proof Ax (all (weak a ⊃ b) ⊃ a ⊃ all b)
  pind : ∀ t c → Proof Ax (indAxiom t c)
  truth : Proof Ax (closedTest C.top)
  zeroEq : Proof Ax (closedTest (C.eq (C.lit 0) (C.lit 0)))
  witnessIntro : ∀ t c v → Proof Ax (matrixAt t c v ⊃ exists≤ t c)
  zeroMatrix : Proof Ax (matrixAt (C.lit 0) C.top (C.lit 0))
  extra : ∀ {a} → Ax a → Proof Ax a

-- This interpretation is indexed by a common witness width b, chosen for
-- one translation. The domain of an unbounded universal is ALL finite
-- symbolic words; no enumeration of this domain takes place.
Params = List (List F)
symOps : C.BitOps F
symOps = C.kit bot (bot ⇒ bot) W.neg
  (λ x y → W.neg (x ⇒ W.neg y))
  (λ x y → W.neg x ⇒ y)
  (λ x y → W.neg ((W.neg x ⇒ y) ⇒ W.neg (W.neg (W.neg (x ⇒ W.neg y)))))
module Sym = C.Interpret symOps

prev : Params → Params
prev [] = [] ∷ []
prev (xs ∷ e) = C.tail xs ∷ e

padded : (b : Nat) → List F → Word b
padded zero xs = ε
padded (suc b) [] = bot ▸ W.zeros b
padded (suc b) (x ∷ xs) = x ▸ padded b xs

meaning : Nat → Form → Params → H.Ty
meaning b falsum e = H.ground bot
meaning b (closedTest a) e = H.ground (Sym.form a e)
meaning b (a ⊃ c) e = meaning b a e H.⊃ meaning b c e
meaning b (all a) e = H.every (List F) (λ w → meaning b a (w ∷ e))
meaning b (weak a) e = meaning b a (C.tail e)
meaning b (inst t a) e = meaning b a (Sym.term t e ∷ e)
meaning b (parent a) e = meaning b a (prev e)
meaning b (matrixAt t c v) e = H.ground
  (at (B.compileMatrix b (B.boundedBody t c) e) (padded b (Sym.term v e)))
meaning b (exists≤ t c) e = H.NP (B.compileMatrix b (B.boundedBody t c) e)

npInd : ∀ b t c e Γ → H.Real (meaning b (indAxiom t c) e) Γ
npInd b t c e Γ i base j step k xs =
  H.upNP (m xs) (R.inductionRealiser m
    (H.downNP (m []) (H.weaken (H.NP (m [])) (λ {a} z → k {a} (j {a} z)) base))
    (λ d ys h ih → H.downNP (m (d ∷ ys))
      (step (λ {a} z → h {a} (k {a} z)) (d ∷ ys) (λ z → z) (H.upNP (m ys) ih))) xs)
  where
  m = λ ys → B.compileMatrix b (B.boundedBody t c) (ys ∷ e)

-- In width b the introduction rule uses the low b bits of the supplied
-- term, zero-padding it where necessary.
zeroNegative : ∀ {Γ} b (i : Fin b) → Der Γ (W.neg (W.bit (W.zeros b) i))
zeroNegative (suc b) first = W.ident
zeroNegative (suc b) (next i) = zeroNegative b i

module Bits {n : Nat} where
  module Al = C.Word (B.ops {n})
  borrowNegative : ∀ {Γ} k (f : Fin k → Matrix n) (c : Matrix n) (w : Word n) →
    (∀ i → Der Γ (W.neg (at (f i) w))) → Der Γ (W.neg (at c w)) →
    Der Γ (W.neg (at (Al.borrow c [] (B.tab k f)) w))
  borrowNegative zero f c w bits p = p
  borrowNegative (suc k) f c w bits p =
    borrowNegative k (λ j → f (next j)) (B.either (f first) c) w (λ j → bits (next j))
      (W.ded (W.wk p · (W.hyp W.here · W.wk (bits first))))

zeroCase : ∀ {Γ} b e →
  Der Γ (at (B.compileMatrix b (B.boundedBody (C.lit 0) C.top) e) (W.zeros b))
zeroCase b e = W.ded (W.hyp W.here · W.wk guard · W.ident)
  where
  guard = Bits.borrowNegative b W.arg B.z (W.zeros b) (zeroNegative b) W.ident

zeroPadded : ∀ {Γ} b e →
  Der Γ (at (B.compileMatrix b (B.boundedBody (C.lit 0) C.top) e) (padded b []))
zeroPadded zero e = zeroCase 0 e
zeroPadded (suc b) e = zeroCase (suc b) e

AxiomsRealised : (Form → Set) → Nat → Set₁
AxiomsRealised Ax b = ∀ {a} → Ax a → ∀ e {Γ} → H.Real (meaning b a e) Γ

translate : ∀ {Ax a} b → AxiomsRealised Ax b → Proof Ax a →
            ∀ e → H.Proof (meaning b a e)
translate b T K e = H.K'
translate b T S e = H.S'
translate b T DN e = H.DN'
translate b T (MP f p) e = H.MP (translate b T f e) (translate b T p e)
translate b T (gen p) e = H.generalise (λ w → translate b T p (w ∷ e))
translate b T (ui a t) e = H.instantiate (Sym.term t e)
translate b T (dist a c) e = H.dist
translate b T (pind t c) e = H.interpretedAxiom (npInd b t c e _)
translate b T truth e = H.interpretedAxiom (H.up W.ident)
translate b T zeroEq e = H.interpretedAxiom (H.up W.ident)
translate b T (witnessIntro t c v) e = H.interpretedAxiom
  (λ i p → H.upNP m (R.reflectExists m (padded b (Sym.term v e) , H.Up.down p)))
  where m = B.compileMatrix b (B.boundedBody t c) e
translate b T zeroMatrix e = H.interpretedAxiom (H.up (zeroPadded b e))
translate b T (extra h) e = H.interpretedAxiom (T h e)

-- Takes an actual finite derivation, an arithmetic translation index b and
-- a symbolic input word. With no extra axioms the realisation condition
-- below is discharged by the empty eliminator.
witness : ∀ {Ax} b t c → AxiomsRealised Ax b →
  Proof Ax (all (exists≤ t c)) → (input : List F) →
  Σ (Word b) (λ w → Der Empty (at (B.compileMatrix b (B.boundedBody t c) (input ∷ [])) w))
witness b t c T p input = B.arithmeticWitness b t c (λ x → x ∷ [])
  (translate b T p []) input

data NoExtra : Form → Set where

pureWitness : ∀ b t c → Proof NoExtra (all (exists≤ t c)) → (input : List F) →
  Σ (Word b) (λ w → Der Empty (at (B.compileMatrix b (B.boundedBody t c) (input ∷ [])) w))
pureWitness b t c = witness b t c (λ ())

-- A completely closed arithmetic proof family exercises generalisation,
-- modus ponens and bounded-witness introduction at every index b.
closedExample : Proof NoExtra (all (exists≤ (C.lit 0) C.top))
closedExample = gen (MP (witnessIntro (C.lit 0) C.top (C.lit 0)) zeroMatrix)

exampleAt : ∀ b input → Σ (Word b) (λ w → Der Empty
  (at (B.compileMatrix b (B.boundedBody (C.lit 0) C.top) (input ∷ [])) w))
exampleAt b = pureWitness b (C.lit 0) C.top closedExample

import WitnessCompile as WC
import WitnessNet as Net
import WitnessTemplate as Tm
open import Agda.Builtin.Equality using (_≡_; refl)

external : Nat → WC.Port 0
external i = WC.external (Net.pin i)

emptyWires : Net.Env 0
emptyWires ()

subId : ∀ a → Tm.sub W.letter a ≡ a
subId W.bot = refl
subId (W.letter k) = refl
subId (a W.⇒ c) rewrite subId a | subId c = refl
subId (W.mux h a c) rewrite subId h | subId a | subId c = refl

wordId : ∀ {b} (w : Word b) → Tm.subWord W.letter w ≡ w
wordId ε = refl
wordId (x ▸ xs) rewrite subId x | wordId xs = refl

tabWord : ∀ {b} (w : Word b) → Net.toWord (W.bit w) ≡ w
tabWord ε = refl
tabWord (x ▸ xs) rewrite tabWord xs = refl

compiledWord : ∀ {b} (w : Word b) →
  Net.toWord (Net.run (WC.wordNet external w) emptyWires) ≡ w
compiledWord w =
  Net.trans (Net.toWord-cong (WC.wordNet-ok external w emptyWires))
    (Net.trans (tabWord (Tm.subWord W.letter w)) (wordId w))

-- End-to-end certificate for the actual acyclic Boolean network, whose
-- outputs have width b and whose primitive external pins name input bits.
dagWitness : ∀ {Ax} b t c → AxiomsRealised Ax b →
  Proof Ax (all (exists≤ t c)) → (input : List F) →
  Σ (Net.Net 0 b) (λ net → Der Empty
    (at (B.compileMatrix b (B.boundedBody t c) (input ∷ []))
        (Net.toWord (Net.run net emptyWires))))
dagWitness b t c T p xs with witness b t c T p xs
... | w , d = WC.wordNet external w , cast (B.compileMatrix b (B.boundedBody t c) (xs ∷ [])) (Net.sym (compiledWord w)) d
  where
  cast : ∀ (r : Matrix b) {u v : Word b} → u ≡ v → Der Empty (at r u) → Der Empty (at r v)
  cast r refl proof = proof

-- Choose the end-witness width from the static length of the bound's
-- symbolic word. Axioms for the particular source theory must be realised
-- at the chosen index, including all intermediate bounded existentials.
boundWidth : C.Term → List F → Nat
boundWidth t input = C.len (Sym.term t (input ∷ []))

compileWitness : ∀ {Ax} t c → (∀ b → AxiomsRealised Ax b) →
  Proof Ax (all (exists≤ t c)) → (input : List F) →
  let b = boundWidth t input
  in Σ (Net.Net 0 b) (λ net → Der Empty
       (at (B.compileMatrix b (B.boundedBody t c) (input ∷ []))
           (Net.toWord (Net.run net emptyWires))))
compileWitness t c T p input = dagWitness (boundWidth t input) t c (T _) p input

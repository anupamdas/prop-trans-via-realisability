{-# OPTIONS --safe --erasure --without-K #-}
module PVWidthTheory where

open import PVLibrary
import PVLibraryCorrect as PC
import PVLibraryNat as PN
import Cook as C
import CookArithmetic as A
import CookCorrect as CC
import CookDAG as D
import CookInduction as I
import CookHilbertTaut as HT
import PW as P
import PWSize as Q
import Hilbert as H
import Witness as W
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open A using (cong; sym; _∙_)

-- Circuit representation accepted by the constructive Hilbert decision
-- procedure. The homomorphism is independent of each finite PV code.
T = W.bot W.⇒ W.bot
ops : C.BitOps W.F
ops = C.kit W.bot T W.neg (λ x y → W.mux x y W.bot)
  (λ x y → W.mux x T y) (λ x y → W.mux x (W.neg y) y)
module B = Build ops

hom : ∀ σ → CC.Hom ops C.boolean (W.eval σ)
hom σ = record { zz = refl; oo = refl; ii = n; aa = a; vv = v; xx' = x }
  where
  n : ∀ f → W.eval σ (W.neg f) ≡ C.notB (W.eval σ f)
  n f with W.eval σ f
  ... | true = refl
  ... | false = refl
  a : ∀ f g → W.eval σ (W.mux f g W.bot) ≡ C.andB (W.eval σ f) (W.eval σ g)
  a f g with W.eval σ f
  ... | true = refl
  ... | false = refl
  v : ∀ f g → W.eval σ (W.mux f T g) ≡ C.orB (W.eval σ f) (W.eval σ g)
  v f g with W.eval σ f
  ... | true = refl
  ... | false = refl
  x : ∀ f g → W.eval σ (W.mux f (W.neg g) g) ≡ C.xorB (W.eval σ f) (W.eval σ g)
  x f g with W.eval σ f | W.eval σ g
  ... | true | true = refl
  ... | true | false = refl
  ... | false | true = refl
  ... | false | false = refl

Word = List W.F
num : (Nat → Bool) → Word → Nat
num σ w = A.value (C.map (W.eval σ) w)

vals : ∀ {k} → (Nat → Bool) → Vec Word k → Vec Nat k
vals σ = mapV (num σ)

private
  vals-law : ∀ {k} σ (xs : Vec Word k) → mapV A.value (mapV (C.map (W.eval σ)) xs) ≡ vals σ xs
  vals-law σ nil = refl
  vals-law σ (x ∷ᵥ xs) rewrite vals-law σ xs = refl

word-law : ∀ {k c f} → PN.Defines {k} c f → ∀ σ xs → num σ (B.compile c xs) ≡ f (vals σ xs)
word-law {c = c} {f} def σ xs =
  ((cong A.value (PC.Lift.code-law ops C.boolean (W.eval σ) (hom σ) c xs)) ∙ PN.represents def _) ∙ cong f (vals-law σ xs)

Eq : Word → Word → W.F
Eq = C.Word.eqW ops

eq-law : ∀ σ u v → W.eval σ (Eq u v) ≡ (num σ u == num σ v)
eq-law σ u v = CC.Lift.equal ops C.boolean (W.eval σ) (hom σ) u v ∙ A.eq-value (C.map (W.eval σ) u) (C.map (W.eval σ) v)

private
  eq-id : ∀ n → (n == n) ≡ true
  eq-id zero = refl
  eq-id (suc n) = eq-id n
  holds : ∀ {b} → b ≡ true → W.Holds b
  holds refl = W.tt
  eq-holds : ∀ σ u v → num σ u ≡ num σ v → W.Holds (W.eval σ (Eq u v))
  eq-holds σ u v h rewrite eq-law σ u v | h = holds (eq-id (num σ v))

-- Extensionality on zero-padded word representations, under arbitrary
-- substitutions for the input pins. Both circles of computation can use
-- different clocks and different physical widths for recursive calls.
coherence : ∀ {k c f Γ} → PN.Defines {k} c f → ∀ τ xs ys →
  (∀ σ → vals σ xs ≡ vals σ ys) → Γ H.⊢ HT.lower τ (Eq (B.compile c xs) (B.compile c ys))
coherence {c = c} {f} d τ xs ys same = HT.complete τ (Eq (B.compile c xs) (B.compile c ys)) (λ σ → eq-holds σ (B.compile c xs) (B.compile c ys)
  ((word-law d σ xs ∙ cong f (same σ)) ∙ sym (word-law d σ ys)))

pad : Nat → Word → Word
pad zero xs = xs
pad (suc k) [] = W.bot ∷ pad k []
pad (suc k) (x ∷ xs) = x ∷ pad (suc k) xs

pad-law : ∀ σ k xs → num σ (pad k xs) ≡ num σ xs
pad-law σ zero xs = refl
pad-law σ (suc k) [] rewrite pad-law σ k [] = refl
pad-law σ (suc k) (x ∷ xs) rewrite pad-law σ (suc k) xs = refl

pads-law : ∀ {j} σ k (xs : Vec Word j) → vals σ (mapV (pad k) xs) ≡ vals σ xs
pads-law σ k nil = refl
pads-law σ k (x ∷ᵥ xs) rewrite pad-law σ k x | pads-law σ k xs = refl

padding : ∀ {k c f Γ} → PN.Defines {k} c f → ∀ τ extra xs →
  Γ H.⊢ HT.lower τ (Eq (B.compile c (mapV (pad extra) xs)) (B.compile c xs))
padding d τ k xs = coherence d τ (mapV (pad k) xs) xs (λ σ → pads-law σ k xs)

-- Allocate one proposition letter per incoming wire. The same letter may
-- then be specialised to any target formula by the Hilbert translation.
private
  labels : ∀ k → Nat → I.Parameters → Vec Word k
  labels zero offset e = nil
  labels (suc k) offset [] = [] ∷ᵥ labels k offset []
  labels (suc k) offset (u ∷ us) = C.map W.letter (C.indices offset (C.len u)) ∷ᵥ labels k (offset + C.len u) us
  flatten : I.Parameters → List P.Prop
  flatten [] = []
  flatten (u ∷ us) = D.append u (flatten us)
  wiring : I.Parameters → Nat → P.Prop
  wiring e = C.get P.noP (flatten e)

equationJ : ∀ {k} → (Vec Word k → W.F) → I.J
equationJ {k} eq env = H.ground (HT.lower (wiring env) (eq (labels k 0 env)))

-- For arbitrary codes for the base and branches and a proved Cobham
-- length bound, the source calculus may use the untruncated numerical
-- defining equations. The parent is compiled afresh with its own width.
module Recursion {k p g l r G E O F}
    (baseDef : PN.Defines {k} g G) (leftDef : PN.Defines l E) (rightDef : PN.Defines r O)
    (eq : PN.Equations p G E O F) where
  c = recN p g l r
  d : PN.Defines c F
  d = PN.Brn baseDef leftDef rightDef eq
  baseF : Vec Word k → W.F
  baseF xs = Eq (B.compile c ([] ∷ᵥ xs)) (B.compile g xs)
  oddF : Vec Word (suc k) → W.F
  oddF (u ∷ᵥ xs) = Eq (B.compile c ((T ∷ u) ∷ᵥ xs)) (B.compile r (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs))
  evenF : Vec Word (suc k) → W.F
  evenF (u ∷ᵥ xs) = C.Word.any ops u W.⇒ Eq (B.compile c ((W.bot ∷ u) ∷ᵥ xs)) (B.compile l (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs))

  base-valid : ∀ xs σ → W.Holds (W.eval σ (baseF xs))
  base-valid xs σ = eq-holds σ (B.compile c ([] ∷ᵥ xs)) (B.compile g xs) ((word-law d σ ([] ∷ᵥ xs) ∙ PN.Equations.base eq (vals σ xs)) ∙ sym (word-law baseDef σ xs))

  odd-valid : ∀ xs σ → W.Holds (W.eval σ (oddF xs))
  odd-valid (u ∷ᵥ xs) σ = eq-holds σ (B.compile c ((T ∷ u) ∷ᵥ xs)) (B.compile r (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs)) (((word-law d σ ((T ∷ u) ∷ᵥ xs) ∙ PN.Equations.odd eq (num σ u) (vals σ xs))
    ∙ cong (λ n → O (num σ u ∷ᵥ n ∷ᵥ vals σ xs)) (sym (word-law d σ (u ∷ᵥ xs))))
    ∙ sym (word-law rightDef σ (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs)))

  even-valid : ∀ xs σ → W.Holds (W.eval σ (evenF xs))
  even-valid (u ∷ᵥ xs) σ rewrite CC.Lift.any' ops C.boolean (W.eval σ) (hom σ) u | A.any-value (C.map (W.eval σ) u) = go (num σ u) refl
    where
    go : ∀ j → num σ u ≡ j → W.Holds (A.nonzero j W.→ᵇ W.eval σ (Eq (B.compile c ((W.bot ∷ u) ∷ᵥ xs)) (B.compile l (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs))))
    go zero en = W.tt
    go (suc j) en = eq-holds σ (B.compile c ((W.bot ∷ u) ∷ᵥ xs)) (B.compile l (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs)) (((((word-law d σ ((W.bot ∷ u) ∷ᵥ xs)
      ∙ cong (λ n → F (A.double n ∷ᵥ vals σ xs)) en) ∙ PN.Equations.even eq j (vals σ xs))
      ∙ cong (λ n → E (n ∷ᵥ F (n ∷ᵥ vals σ xs) ∷ᵥ vals σ xs)) (sym en))
      ∙ cong (λ n → E (num σ u ∷ᵥ n ∷ᵥ vals σ xs)) (sym (word-law d σ (u ∷ᵥ xs))))
      ∙ sym (word-law leftDef σ (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs)))

  data Theory : I.J → Set where
    basic : ∀ {a} → I.Basic a → Theory a
    base-rule : Theory (equationJ baseF)
    even-rule : Theory (equationJ evenF)
    odd-rule : Theory (equationJ oddF)

  interprets : I.Interprets Theory
  interprets (basic b) = I.basic b
  interprets base-rule env = HT.complete (wiring env) (baseF (labels k 0 env)) (base-valid (labels k 0 env))
  interprets even-rule env = HT.complete (wiring env) (evenF (labels (suc k) 0 env)) (even-valid (labels (suc k) 0 env))
  interprets odd-rule env = HT.complete (wiring env) (oddF (labels (suc k) 0 env)) (odd-valid (labels (suc k) 0 env))

  compile-proof : ∀ a → I.Der Theory (I.univ (I.source a)) → ∀ n → Agda.Builtin.List.[] H.⊢ I.matrix a (I.input n ∷ [])
  compile-proof = I.compileProof interprets

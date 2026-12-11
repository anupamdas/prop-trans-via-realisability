{-# OPTIONS --safe --without-K #-}
module PWScript where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primShowNat; primStringAppend)
open import Agda.Builtin.Sigma using (Σ; _,_)
import PW as P
import PWBridge as B
import PWTheory as T
import PWUniformProofs as Resource
import NumericSyntax as N
import Hilbert as H
import HilbertTrace as Trace
open import ProofInput using (Result; good; bad; position)

private
  infixr 5 _++_
  _++_ = primStringAppend

eqN : (x y : Nat) → Maybe (x ≡ y)
eqN zero zero = just refl
eqN (suc x) (suc y) with eqN x y
... | just refl = just refl
... | nothing = nothing
eqN _ _ = nothing

one : ∀ {A B : Set} (f : A → B) {x y} → Maybe (x ≡ y) → Maybe (f x ≡ f y)
one f (just refl) = just refl
one f nothing = nothing

two : ∀ {A B C : Set} (f : A → B → C) {x y s t} →
  Maybe (x ≡ y) → Maybe (s ≡ t) → Maybe (f x s ≡ f y t)
two f (just refl) (just refl) = just refl
two _ _ _ = nothing

eqT : (s t : P.Term) → Maybe (s ≡ t)
eqT (P.var x) (P.var y) = one P.var (eqN x y)
eqT (P.lit x) (P.lit y) = one P.lit (eqN x y)
eqT (P.add a b) (P.add c d) = two P.add (eqT a c) (eqT b d)
eqT (P.mul a b) (P.mul c d) = two P.mul (eqT a c) (eqT b d)
eqT _ _ = nothing

eqB : (a b : P.Formula) → Maybe (a ≡ b)
eqB P.top P.top = just refl
eqB P.bot P.bot = just refl
eqB (P.rel s) (P.rel t) = one P.rel (eqT s t)
eqB (P.eq s t) (P.eq u v) = two P.eq (eqT s u) (eqT t v)
eqB (P.lt s t) (P.lt u v) = two P.lt (eqT s u) (eqT t v)
eqB (P.neg a) (P.neg b) = one P.neg (eqB a b)
eqB (P.conj a b) (P.conj c d) = two P.conj (eqB a c) (eqB b d)
eqB (P.disj a b) (P.disj c d) = two P.disj (eqB a c) (eqB b d)
eqB (P.imp a b) (P.imp c d) = two P.imp (eqB a c) (eqB b d)
eqB (P.allB t a) (P.allB u b) = two P.allB (eqT t u) (eqB a b)
eqB (P.exB t a) (P.exB u b) = two P.exB (eqT t u) (eqB a b)
eqB _ _ = nothing

eqF : (a b : B.First) → Maybe (a ≡ b)
eqF (B.bounded a) (B.bounded b) = one B.bounded (eqB a b)
eqF (B.arr a b) (B.arr c d) = two B.arr (eqF a c) (eqF b d)
eqF (B.all a) (B.all b) = one B.all (eqF a b)
eqF _ _ = nothing

data Command : Set where
  idL dneL : B.First → Command
  kL : B.First → B.First → Command
  sL : B.First → B.First → B.First → Command
  mpL : Nat → Nat → Command
  genL foldImpL unfoldImpL : Nat → Command
  specL : Nat → P.Term → Command
  indL : P.Formula → Command
  reflL plusZeroL timesZeroL : P.Term → Command
  eqSubL : B.First → P.Term → P.Term → Command
  predL : Command
  distL : B.First → B.First → Command
  instAxL : B.First → P.Term → Command
  unfoldL numeralL : Nat → Command
  foldL : P.Formula → Nat → Command
  succNonzeroL belowZeroL zeroBelowSuccL : P.Term → Command
  succInjectiveL plusSuccL timesSuccL ltSuccElimL ltSuccIntroL : P.Term → P.Term → Command

record Entry : Set where
  constructor proved
  field conclusion : B.First
        evidence : T.Proof conclusion

at : List Entry → Nat → Maybe Entry
at [] i = nothing
at (a ∷ rest) zero = just a
at (a ∷ rest) (suc i) = at rest i

refer : List Entry → Nat → Nat → Result Entry
refer entries count i with position count i
... | nothing = bad ("no earlier line " ++ primShowNat i)
... | just offset with at entries offset
...   | nothing = bad ("no earlier line " ++ primShowNat i)
...   | just row = good row

apply : Entry → Entry → Result Entry
apply (proved (B.arr a b) f) (proved c x) with eqF a c
... | just refl = good (proved b (B.mpS f x))
... | nothing = bad "the second line does not match the implication antecedent"
apply _ _ = bad "the first MP line must be an implication (use unfoldImp for a bounded implication)"

unpack : (a : P.Formula) → Maybe (Σ B.First (B.Spelling (B.bounded a)))
unpack (P.imp a b) = just (_ , B.implies-form a b)
unpack (P.neg a) = just (_ , B.not-form a)
unpack (P.conj a b) = just (_ , B.and-form a b)
unpack (P.disj a b) = just (_ , B.or-form a b)
unpack (P.allB t a) = just (_ , B.all-form t a)
unpack (P.exB t a) = just (_ , B.ex-form t a)
unpack _ = nothing

foldInto : (a : P.Formula) → Entry → Result Entry
foldInto a (proved given d) with unpack a
... | nothing = bad "FOLD needs a connective or a bounded quantifier"
... | just (needed , s) with eqF needed given
...   | nothing = bad "the premise differs from the expanded formula"
...   | just refl = good (proved _ (B.foldS s d))

expand : (a : P.Formula) → T.Proof (B.bounded a) → Result Entry
expand a d with unpack a
... | nothing = bad "an atomic formula has no connective to unfold"
... | just (_ , s) = good (proved _ (B.unfoldS s d))

command : List Entry → Nat → Command → Result Entry
command rows n (idL a) = good (proved _ (B.identity a))
command rows n (kL a b) = good (proved _ (B.kS a b))
command rows n (sL a b c) = good (proved _ (B.sS a b c))
command rows n (dneL a) = good (proved _ (B.dneS a))
command rows n (reflL t) = good (proved _ (B.reflS t))
command rows n (eqSubL a s t) = good (proved _ (B.equalityS a s t))
command rows n (indL b) = good (proved _ (B.indS b))
command rows n predL = good (proved _ (B.numericalS (B.bounded N.predecessor) N.pred))
command rows n (plusZeroL t) = good (proved _ (B.numericalS (B.bounded (P.eq (P.add t (P.lit 0)) t)) (N.add-zero t)))
command rows n (timesZeroL t) = good (proved _ (B.numericalS (B.bounded (P.eq (P.mul t (P.lit 0)) (P.lit 0))) (N.mul-zero t)))
command rows n (distL a b) = good (proved _ (B.distS a b))
command rows n (instAxL a t) = good (proved _ (B.instS a t))
command rows n (numeralL n′) = good (proved _ (B.numeralS n′))
command rows n (succNonzeroL t) = good (proved _ (B.numericalS
  (B.bounded (P.neg (P.eq (B.successor t) (P.lit 0)))) (N.nonzero t)))
command rows n (belowZeroL t) = good (proved _ (B.numericalS
  (B.bounded (P.neg (P.lt t (P.lit 0)))) (N.below-zero t)))
command rows n (zeroBelowSuccL t) = good (proved _ (B.numericalS
  (B.bounded (P.lt (P.lit 0) (B.successor t))) (N.zero-below-succ t)))
command rows n (succInjectiveL s t) = good (proved _ (B.numericalS
  (B.bounded (P.imp (P.eq (B.successor s) (B.successor t)) (P.eq s t))) (N.injective s t)))
command rows n (plusSuccL s t) = good (proved _ (B.numericalS
  (B.bounded (P.eq (P.add s (B.successor t)) (B.successor (P.add s t)))) (N.add-succ s t)))
command rows n (timesSuccL s t) = good (proved _ (B.numericalS
  (B.bounded (P.eq (P.mul s (B.successor t)) (P.add (P.mul s t) s))) (N.mul-succ s t)))
command rows n (ltSuccElimL s t) = good (proved _ (B.numericalS
  (B.bounded (P.imp (P.lt (B.successor s) (B.successor t)) (P.lt s t))) (N.lt-succ-elim s t)))
command rows n (ltSuccIntroL s t) = good (proved _ (B.numericalS
  (B.bounded (P.imp (P.lt s t) (P.lt (B.successor s) (B.successor t)))) (N.lt-succ-intro s t)))
command rows n (unfoldL i) with refer rows n i
... | bad why = bad why
... | good (proved (B.bounded a) d) = expand a d
... | good _ = bad "UNFOLD needs a bounded formula"
command rows n (foldL a i) with refer rows n i
... | bad why = bad why
... | good e = foldInto a e
command rows n (mpL i j) with refer rows n i | refer rows n j
... | bad why | _ = bad why
... | good _ | bad why = bad why
... | good f | good x = apply f x
command rows n (genL i) with refer rows n i
... | bad why = bad why
... | good (proved a d) = good (proved (B.all a) (B.genS d))
command rows n (specL i t) with refer rows n i
... | bad why = bad why
... | good (proved (B.all a) d) = good (proved _ (B.mpS (B.instS a t) d))
... | good _ = bad "SPEC requires a universally quantified line"
command rows n (foldImpL i) with refer rows n i
... | bad why = bad why
... | good (proved (B.arr (B.bounded a) (B.bounded b)) d) = good (proved _ (B.foldS (B.implies-form a b) d))
... | good _ = bad "foldImp needs an implication between two bounded formulas"
command rows n (unfoldImpL i) with refer rows n i
... | bad why = bad why
... | good (proved (B.bounded (P.imp a b)) d) = good (proved _ (B.unfoldS (B.implies-form a b) d))
... | good _ = bad "unfoldImp needs a bounded implication"

-- A computed entry always carries its source proof, by construction.
from : List Entry → Nat → List Command → Result Entry
from [] _ [] = bad "Enter at least one source proof line."
from (last ∷ rest) _ [] = good last
from rows n (c ∷ cs) with command rows n c
... | bad message = bad ("Line " ++ primShowNat (suc n) ++ ": " ++ message)
... | good row = from (row ∷ rows) (suc n) cs

certifiedProof : ∀ b → T.Proof (B.all (B.bounded b)) → ∀ n → [] H.⊢ P.run b n
certifiedProof b d = Resource.Translation.proof (Resource.paris-wilkie b d)

emit : Nat → Entry → Result String
emit n (proved (B.all (B.bounded b)) d) = good (Trace.renderProof (certifiedProof b d n))
emit n (proved (B.bounded b) d) = good (Trace.renderProof (certifiedProof b (B.genS d) n))
emit n _ = bad "End with a bounded formula or its universal closure. Use foldImp when needed."

run : Nat → List Command → Result String
run n cs with from [] 0 cs
... | bad message = bad message
... | good row = emit n row

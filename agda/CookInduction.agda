{-# OPTIONS --safe --without-K #-}
module CookInduction where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
import PW as P
import Cook as C
import CookCorrect as CC
import PWSize
import Hilbert as H
import HilbertBounds as HB
open P using (Prop; Props; yesP; noP; negP; andP; orP; impP; allP; anyP; atomP; nilP; consP; _≤_; ≤trans; ≤refl)
open H using (_⊢_; _∈_; _⊆_; _⇒_; _⊃_; same; _then_; Real)

Word = List Prop
Parameters = List Word

-- An ordinary Frege presentation of Boolean gates. The symbolic Cook
-- compiler evaluates the same word operations over this algebra.
xorP : Prop → Prop → Prop
xorP p q = andP (orP p q) (negP (andP p q))

gates : C.BitOps Prop
gates = C.kit noP yesP negP andP orP xorP
module I = C.Interpret gates

-- Keep implication as a Hilbert implication. Sharply bounded tests also
-- have a ground decision circuit; readback below treats each such test at
-- ground type. A proof of its equivalence with a *quantified symbolic*
-- guard additionally requires a circuit-Frege case split on the index.
matrix : C.Formula → Parameters → Prop
matrix C.bot e = noP
matrix C.top e = yesP
matrix (C.eq s t) e = I.form (C.eq s t) e
matrix (C.lt s t) e = I.form (C.lt s t) e
matrix (C.neg a) e = negP (matrix a e)
matrix (C.conj a b) e = andP (matrix a e) (matrix b e)
matrix (C.disj a b) e = orP (matrix a e) (matrix b e)
matrix (C.imp a b) e = impP (matrix a e) (matrix b e)
matrix (C.allLen t a) e = I.form (C.allLen t a) e
matrix (C.exLen t a) e = I.form (C.exLen t a) e

source : C.Formula → Parameters → H.F
source C.bot e = H.ground noP
source C.top e = H.ground yesP
source (C.eq s t) e = H.ground (matrix (C.eq s t) e)
source (C.lt s t) e = H.ground (matrix (C.lt s t) e)
source (C.neg a) e = H.neg (source a e)
source (C.conj a b) e = H.neg (source a e ⊃ H.neg (source b e))
source (C.disj a b) e = H.neg (source a e) ⊃ source b e
source (C.imp a b) e = source a e ⊃ source b e
source (C.allLen t a) e = H.ground (matrix (C.allLen t a) e)
source (C.exLen t a) e = H.ground (matrix (C.exLen t a) e)

certificate : ∀ a e → H.Bounded (source a e) (matrix a e)
certificate C.bot e = H.bAtom
certificate C.top e = H.bAtom
certificate (C.eq s t) e = H.bAtom
certificate (C.lt s t) e = H.bAtom
certificate (C.neg a) e = H.bEquiv (H.bArr (certificate a e) H.bAtom) H.ni H.ne
certificate (C.conj a b) e =
  H.bEquiv (H.bArr (H.bArr (certificate a e) (H.bArr (certificate b e) H.bAtom)) H.bAtom) H.ci H.ce
certificate (C.disj a b) e = H.bEquiv (H.bArr (H.bArr (certificate a e) H.bAtom) (certificate b e)) H.oi H.oe
certificate (C.imp a b) e = H.bArr (certificate a e) (certificate b e)
certificate (C.allLen t a) e = H.bAtom
certificate (C.exLen t a) e = H.bAtom

mutual
  subP : (Nat → Prop) → Prop → Prop
  subP σ yesP = yesP
  subP σ noP = noP
  subP σ (atomP i) = σ i
  subP σ (negP p) = negP (subP σ p)
  subP σ (andP p q) = andP (subP σ p) (subP σ q)
  subP σ (orP p q) = orP (subP σ p) (subP σ q)
  subP σ (impP p q) = impP (subP σ p) (subP σ q)
  subP σ (allP ps) = allP (subPs σ ps)
  subP σ (anyP ps) = anyP (subPs σ ps)

  subPs : (Nat → Prop) → Props → Props
  subPs σ nilP = nilP
  subPs σ (consP p ps) = consP (subP σ p) (subPs σ ps)

sub-range : ∀ σ n j p → subPs σ (P.build n j p) ≡ P.build n j (λ k → subP σ (p k))
sub-range σ zero j p = refl
sub-range σ (suc n) j p rewrite sub-range σ n (suc j) p = refl

subAx : ∀ σ {p} → H.Ax p → H.Ax (subP σ p)
subAx σ H.K = H.K
subAx σ H.S = H.S
subAx σ H.DNE = H.DNE
subAx σ H.truth = H.truth
subAx σ H.nil-and = H.nil-and
subAx σ H.cons-and = H.cons-and
subAx σ H.head-and = H.head-and
subAx σ H.tail-and = H.tail-and
subAx σ H.ni = H.ni
subAx σ H.ne = H.ne
subAx σ H.ci = H.ci
subAx σ H.ce = H.ce
subAx σ H.oi = H.oi
subAx σ H.oe = H.oe
subAx σ (H.ei n j p) rewrite sub-range σ n j p | sub-range σ n j (λ i → H.notP (p i)) =
  H.ei n j (λ i → subP σ (p i))
subAx σ (H.ee n j p) rewrite sub-range σ n j p | sub-range σ n j (λ i → H.notP (p i)) =
  H.ee n j (λ i → subP σ (p i))

subProof : ∀ σ {Γ Δ p} → (∀ {q} → q ∈ Γ → subP σ q ∈ Δ) → Γ ⊢ p → Δ ⊢ subP σ p
subProof σ h (H.hyp i) = H.hyp (h i)
subProof σ h (H.ax a) = H.ax (subAx σ a)
subProof σ h (H.mp f a) = H.mp (subProof σ h f) (subProof σ h a)

subProof-lines : ∀ σ {Γ Δ p} (h : ∀ {q} → q ∈ Γ → subP σ q ∈ Δ) (t : Γ ⊢ p) →
  HB.lines (subProof σ h t) ≡ HB.lines t
subProof-lines σ h (H.hyp i) = refl
subProof-lines σ h (H.ax a) = refl
subProof-lines σ h (H.mp f a) rewrite subProof-lines σ h f | subProof-lines σ h a = refl

subHom : ∀ σ → CC.Hom gates gates (subP σ)
subHom σ = record { zz = refl; oo = refl; ii = λ _ → refl; aa = λ _ _ → refl;
                    vv = λ _ _ → refl; xx' = λ _ _ → refl }

module Inst (σ : Nat → Prop) where
  module L = CC.Lift gates gates (subP σ) (subHom σ)
  w = C.map (subP σ)
  env = C.map w

  natural : ∀ a e → subP σ (matrix a e) ≡ matrix a (env e)
  natural C.top e = refl
  natural C.bot e = refl
  natural (C.eq s t) e = L.forms (C.eq s t) e
  natural (C.lt s t) e = L.forms (C.lt s t) e
  natural (C.neg a) e rewrite natural a e = refl
  natural (C.conj a b) e rewrite natural a e | natural b e = refl
  natural (C.disj a b) e rewrite natural a e | natural b e = refl
  natural (C.imp a b) e rewrite natural a e | natural b e = refl
  natural (C.allLen t a) e = L.forms (C.allLen t a) e
  natural (C.exLen t a) e = L.forms (C.exLen t a) e

-- Fresh indices start above the support of the ordinary hypotheses and
-- parameter words. No freshness or renaming oracle is an argument.
mutual
  cap : Prop → Nat
  cap yesP = 0
  cap noP = 0
  cap (atomP i) = suc i
  cap (negP p) = cap p
  cap (andP p q) = P.max (cap p) (cap q)
  cap (orP p q) = P.max (cap p) (cap q)
  cap (impP p q) = P.max (cap p) (cap q)
  cap (allP ps) = caps ps
  cap (anyP ps) = caps ps

  caps : Props → Nat
  caps nilP = 0
  caps (consP p ps) = P.max (cap p) (caps ps)

capList : ∀ {A : Set} → (A → Nat) → List A → Nat
capList f [] = 0
capList f (x ∷ xs) = P.max (f x) (capList f xs)

data Position : Set where old : Position; slot : Nat → Position

position : Nat → Nat → Position
position zero k = slot k
position (suc c) zero = old
position (suc c) (suc k) = position c k

before : ∀ c k → suc k ≤ c → position c k ≡ old
before (suc c) zero h = refl
before (suc c) (suc k) (P.s≤ h) = before c k h

after : ∀ c k → position c (c + k) ≡ slot k
after zero k = refl
after (suc c) k = after c k

assign : Nat → Word → Nat → Prop
assign c xs k with position c k
... | old = atomP k
... | slot j = C.get noP xs j

before-value : ∀ c xs k → suc k ≤ c → assign c xs k ≡ atomP k
before-value c xs k h rewrite before c k h = refl

after-value : ∀ c xs k → assign c xs (c + k) ≡ C.get noP xs k
after-value c xs k rewrite after c k = refl

left : ∀ a b {c} → P.max a b ≤ c → a ≤ c
left a b h = ≤trans (P.max-left a b) h
right : ∀ a b {c} → P.max a b ≤ c → b ≤ c
right a b h = ≤trans (P.max-right a b) h

mutual
  fixes : ∀ c xs p → cap p ≤ c → subP (assign c xs) p ≡ p
  fixes c xs yesP h = refl
  fixes c xs noP h = refl
  fixes c xs (atomP k) h = before-value c xs k h
  fixes c xs (negP p) h rewrite fixes c xs p h = refl
  fixes c xs (andP p q) h rewrite fixes c xs p (left (cap p) (cap q) h) | fixes c xs q (right (cap p) (cap q) h) = refl
  fixes c xs (orP p q) h rewrite fixes c xs p (left (cap p) (cap q) h) | fixes c xs q (right (cap p) (cap q) h) = refl
  fixes c xs (impP p q) h rewrite fixes c xs p (left (cap p) (cap q) h) | fixes c xs q (right (cap p) (cap q) h) = refl
  fixes c xs (allP ps) h rewrite fixesPs c xs ps h = refl
  fixes c xs (anyP ps) h rewrite fixesPs c xs ps h = refl

  fixesPs : ∀ c xs ps → caps ps ≤ c → subPs (assign c xs) ps ≡ ps
  fixesPs c xs nilP h = refl
  fixesPs c xs (consP p ps) h rewrite fixes c xs p (left (cap p) (caps ps) h) | fixesPs c xs ps (right (cap p) (caps ps) h) = refl

fixList : ∀ {A : Set} {f : A → A} (k : A → Nat) c →
          (∀ x → k x ≤ c → f x ≡ x) → ∀ xs → capList k xs ≤ c → C.map f xs ≡ xs
fixList k c h [] b = refl
fixList k c h (x ∷ xs) b rewrite h x (left (k x) (capList k xs) b)
                                | fixList k c h xs (right (k x) (capList k xs) b) = refl

member-bound : ∀ {A : Set} (k : A → Nat) {x xs} → x ∈ xs → k x ≤ capList k xs
member-bound k {xs = x ∷ xs} H.here = P.max-left (k x) (capList k xs)
member-bound k {xs = y ∷ xs} (H.there i) = ≤trans (member-bound k i) (P.max-right (k y) (capList k xs))

fresh : Nat → Nat → Nat → Word
fresh c j zero = []
fresh c j (suc n) = atomP (c + j) ∷ fresh c (suc j) n

zeroRight : ∀ j → j ≡ j + 0
zeroRight zero = refl
zeroRight (suc j) = C.cong suc (zeroRight j)

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p

firstBit : ∀ xs j y ys → (∀ k → C.get noP xs (j + k) ≡ C.get noP (y ∷ ys) k) →
  C.get noP xs j ≡ y
firstBit xs j y ys h = trans
  (C.cong (C.get noP xs) (zeroRight j)) (h zero)

nextBit : ∀ xs j y ys → (∀ k → C.get noP xs (j + k) ≡ C.get noP (y ∷ ys) k) →
  ∀ k → C.get noP xs (suc j + k) ≡ C.get noP ys k
nextBit xs j y ys h k with h (suc k)
... | q rewrite PWSize.plus-suc j k = q

recoverAt : ∀ c xs j ys →
  (∀ k → C.get noP xs (j + k) ≡ C.get noP ys k) →
  C.map (subP (assign c xs)) (fresh c j (C.len ys)) ≡ ys
recoverAt c xs j [] h = refl
recoverAt c xs j (y ∷ ys) h rewrite after-value c xs j | firstBit xs j y ys h
  | recoverAt c xs (suc j) ys (nextBit xs j y ys h) = refl

fresh-recovers : ∀ c xs → C.map (subP (assign c xs)) (fresh c 0 (C.len xs)) ≡ xs
fresh-recovers c xs = recoverAt c xs 0 xs (λ k → refl)

cast : ∀ {p q Γ} → p ≡ q → Γ ⊢ p → Γ ⊢ q
cast refl x = x

-- A realiser of the universally quantified induction step is called on
-- distinct generic propositional letters, with ONE temporary assumption.
-- Each specialised proof then differs solely by simultaneous substitution.
Step : C.Formula → Parameters → H.F
Step a e = H.words (λ w → source a (C.tail w ∷ e) ⊃ source a (w ∷ e))

specialise : ∀ {Γ} a e → Real (Step a e) Γ → ∀ w → Γ ⊢ (matrix a (C.tail w ∷ e) ⇒ matrix a (w ∷ e))
specialise {Γ} a e s w = cast goal (subProof σ keep genericProof)
  where
  c = P.max (capList cap Γ) (capList (capList cap) e)
  σ = assign c w
  z = fresh c 0 (C.len w)
  genericProof : Γ ⊢ (matrix a (C.tail z ∷ e) ⇒ matrix a (z ∷ e))
  genericProof = H.deduct (H.readback (certificate a (z ∷ e))
                    (s H.there z same (H.reflect (certificate a (C.tail z ∷ e)) (H.hyp H.here))))
  keep : ∀ {q} → q ∈ Γ → subP σ q ∈ Γ
  keep {q} i rewrite fixes c w q (≤trans (member-bound cap i) (P.max-left _ _)) = i
  env-fixed : Inst.env σ e ≡ e
  env-fixed = fixList (capList cap) c (fixList cap c (fixes c w)) e (P.max-right _ _)
  parent-fixed : Inst.w σ (C.tail z) ≡ C.tail w
  parent-fixed with CC.Lift.tail' gates gates (subP σ) (subHom σ) z
  ... | p rewrite fresh-recovers c w = p
  goal : subP σ (matrix a (C.tail z ∷ e) ⇒ matrix a (z ∷ e))
       ≡ (matrix a (C.tail w ∷ e) ⇒ matrix a (w ∷ e))
  goal rewrite Inst.natural σ a (C.tail z ∷ e) | Inst.natural σ a (z ∷ e)
             | env-fixed | parent-fixed | fresh-recovers c w = refl

-- Little-endian words make the parent of a nonempty prefix its tail.
-- One syntactic proof is generated at each required width, avoiding a
-- zero-padding conversion between distinct representations of the parent.
prefixes : ∀ {Γ} (Q : Word → Prop) → Γ ⊢ Q [] →
    (∀ w → Γ ⊢ (Q (C.tail w) ⇒ Q w)) → ∀ w → Γ ⊢ Q w
prefixes Q base step [] = base
prefixes Q base step (d ∷ w) = H.mp (step (d ∷ w)) (prefixes Q base step w)

pind : ∀ {Γ} a e → Real (source a ([] ∷ e) ⊃ Step a e ⊃ H.words (λ w → source a (w ∷ e))) Γ
pind a e i base j step k w = H.reflect (certificate a (w ∷ e))
  (prefixes (λ u → matrix a (u ∷ e))
            (H.weaken (j then k) (H.readback (certificate a ([] ∷ e)) base))
            (specialise a e (H.future (Step a e) k step)) w)

-- Finite Hilbert proof trees over symbolic numerical assignments. A
-- generalisation has one subderivation at a variable input word.
J = Parameters → H.F
impl : J → J → J
impl A B e = A e ⊃ B e
univ : J → J
univ A e = H.words (λ w → A (w ∷ e))
ind : C.Formula → J
ind a e = source a ([] ∷ e) ⊃ Step a e ⊃ H.words (λ w → source a (w ∷ e))

data Der (Theory : J → Set) : J → Set₁ where
  k : ∀ A B → Der Theory (impl A (impl B A))
  s : ∀ A B D → Der Theory (impl (impl A (impl B D)) (impl (impl A B) (impl A D)))
  classical : (A : J) → Der Theory (λ e → H.neg (H.neg (A e)) ⊃ A e)
  instanceAt : ∀ A t → Der Theory (impl (univ A) (λ e → A (I.term t e ∷ e)))
  distribution : ∀ A B → Der Theory (impl (univ (λ e → A (C.tail e) ⊃ B e)) (impl A (univ B)))
  apply : ∀ {A B} → Der Theory (impl A B) → Der Theory A → Der Theory B
  generalise : ∀ {A} → Der Theory A → Der Theory (univ A)
  induction : ∀ a → Der Theory (ind a)
  arithmetic : ∀ {A} → Theory A → Der Theory A

Interprets : (J → Set) → Set
Interprets T = ∀ {A} → T A → ∀ e {Γ} → Real (A e) Γ

interpret : ∀ {T A} → Interprets T → Der T A → ∀ e {Γ} → Real (A e) Γ
interpret t (k A B) e i a j b = H.future (A e) j a
interpret t (s A B C) e i f j g l a = f (j then l) a same (g l a)
interpret t (classical A) e i nn = H.stable (A e) nn
interpret t (instanceAt A u) e i f = f same (I.term u e)
interpret t (distribution A B) e i f j a l w = f (j then l) w same (H.future (A e) l a)
interpret t (apply f a) e = interpret t f e same (interpret t a e)
interpret t (generalise p) e i w = interpret t p (w ∷ e)
interpret t (induction a) e = pind a e
interpret t (arithmetic a) e = t a e

input : Nat → Word
input n = C.map atomP (C.indices zero n)

compileProof : ∀ {T} → Interprets T → ∀ a → Der T (univ (source a)) →
    ∀ n → [] ⊢ matrix a (input n ∷ [])
compileProof t a p n = H.readback (certificate a _) (interpret t p [] same (input n))

-- Two concrete arithmetic axiom schemas, with ordinary Frege proofs.
andLemma : ∀ {Γ p q} → Γ ⊢ (p ⇒ q ⇒ andP p q)
andLemma = H.deduct (H.deduct (H.mp (H.ax H.ci) (H.deduct
  (H.mp (H.mp (H.hyp H.here) (H.hyp (H.there (H.there H.here)))) (H.hyp (H.there H.here))))))

andI : ∀ {Γ p q} → Γ ⊢ p → Γ ⊢ q → Γ ⊢ andP p q
andI p q = H.mp (H.mp andLemma p) q

andL : ∀ {Γ p q} → Γ ⊢ andP p q → Γ ⊢ p
andL p = H.mp (H.ax H.DNE) (H.deduct (H.mp (H.mp (H.ax H.ce) (H.weaken H.there p))
  (H.deduct (H.deduct (H.mp (H.hyp (H.there (H.there H.here))) (H.hyp (H.there H.here)))))))

andR : ∀ {Γ p q} → Γ ⊢ andP p q → Γ ⊢ q
andR p = H.mp (H.ax H.DNE) (H.deduct (H.mp (H.mp (H.ax H.ce) (H.weaken H.there p))
  (H.deduct (H.deduct (H.mp (H.hyp (H.there (H.there H.here))) (H.hyp H.here))))))

orSame : ∀ {Γ p} → Γ ⊢ orP p p → Γ ⊢ p
orSame u = H.mp (H.ax H.DNE) (H.deduct (H.mp (H.hyp H.here)
            (H.mp (H.mp (H.ax H.oe) (H.weaken H.there u)) (H.hyp H.here))))

xorSelfFalse : ∀ {Γ} p → Γ ⊢ negP (xorP p p)
xorSelfFalse p = H.mp (H.ax H.ni) (H.deduct (H.mp (H.mp (H.ax H.ne) (andR (H.hyp H.here)))
   (andI (orSame (andL (H.hyp H.here))) (orSame (andL (H.hyp H.here))))))

wordReflexive : ∀ {Γ} xs → Γ ⊢ C.Word.eqW gates xs xs
wordReflexive [] = H.mp (H.ax H.ni) H.identity
wordReflexive (x ∷ xs) = andI (xorSelfFalse x) (wordReflexive xs)

data Basic : J → Set where
  reflexivity : ∀ t → Basic (source (C.eq t t))
  half-double : ∀ t → Basic (source (C.eq (C.half (C.dbl t)) t))

basic : Interprets Basic
basic (reflexivity t) e = wordReflexive (I.term t e)
basic (half-double t) e = wordReflexive (I.term t e)

-- A bit-level arithmetic theorem, discharged using the defining equations
-- of the concrete word algebra. This produces a Frege certificate for
-- every width, with no arithmetic axiom interpretation left to supply.
halfDoubleProof : ∀ n → [] ⊢ matrix (C.eq (C.half (C.dbl (C.var 0))) (C.var 0)) (input n ∷ [])
halfDoubleProof = compileProof basic (C.eq (C.half (C.dbl (C.var 0))) (C.var 0)) (generalise (arithmetic (half-double (C.var 0))))

-- The formula at the end of the proof and the compiled circuit compute
-- the same Boolean at every valuation, including formulas with sharp tests.
evalHom : ∀ σ → CC.Hom gates C.boolean (λ p → P.evalP p σ)
evalHom σ = record { zz = refl; oo = refl; ii = negEq; aa = andEq; vv = orEq; xx' = xorEq }
  where
  negEq : ∀ p → P.evalP (negP p) σ ≡ C.notB (P.evalP p σ)
  negEq p with P.evalP p σ
  ... | true = refl
  ... | false = refl
  andEq : ∀ p q → P.evalP (andP p q) σ ≡ C.andB (P.evalP p σ) (P.evalP q σ)
  andEq p q with P.evalP p σ
  ... | true = refl
  ... | false = refl
  orEq : ∀ p q → P.evalP (orP p q) σ ≡ C.orB (P.evalP p σ) (P.evalP q σ)
  orEq p q with P.evalP p σ
  ... | true = refl
  ... | false = refl
  xorEq : ∀ p q → P.evalP (xorP p q) σ ≡ C.xorB (P.evalP p σ) (P.evalP q σ)
  xorEq p q with P.evalP p σ | P.evalP q σ
  ... | true | true = refl
  ... | true | false = refl
  ... | false | true = refl
  ... | false | false = refl

module Compare (σ : Nat → Bool) where
  h = λ p → P.evalP p σ
  val = C.map (C.map h)
  module U = CC.Lift gates C.boolean h (evalHom σ)

  impEq : ∀ a b → P.impliesᵇ a b ≡ C.orB (C.notB a) b
  impEq true b = refl
  impEq false b = refl

  eqAnd : ∀ a b → P.andᵇ a b ≡ C.andB a b
  eqAnd true b = refl
  eqAnd false b = refl

  eqOr : ∀ a b → P.orᵇ a b ≡ C.orB a b
  eqOr true b = refl
  eqOr false b = refl

  eqNeg : ∀ a → P.notᵇ a ≡ C.notB a
  eqNeg true = refl
  eqNeg false = refl

  truth : ∀ a e → h (matrix a e) ≡ C.Interpret.form C.boolean a (val e)
  truth C.bot e = refl
  truth C.top e = refl
  truth (C.eq t u) e = U.forms (C.eq t u) e
  truth (C.lt t u) e = U.forms (C.lt t u) e
  truth (C.neg a) e rewrite truth a e = eqNeg _
  truth (C.conj a b) e rewrite truth a e | truth b e = eqAnd (C.Interpret.form C.boolean a (val e)) (C.Interpret.form C.boolean b (val e))
  truth (C.disj a b) e rewrite truth a e | truth b e = eqOr (C.Interpret.form C.boolean a (val e)) (C.Interpret.form C.boolean b (val e))
  truth (C.imp a b) e rewrite truth a e | truth b e = impEq (C.Interpret.form C.boolean a (val e)) (C.Interpret.form C.boolean b (val e))
  truth (C.allLen t a) e = U.forms (C.allLen t a) e
  truth (C.exLen t a) e = U.forms (C.exLen t a) e

  inputs-agree : ∀ is → C.map h (C.map atomP is) ≡ C.map (C.truth σ) (C.map C.inp is)
  inputs-agree [] = refl
  inputs-agree (i ∷ is) rewrite inputs-agree is = refl

  instance-agrees : ∀ a n → h (matrix a (input n ∷ [])) ≡
              C.Interpret.form C.boolean a (C.map (C.truth σ) (C.map C.inp (C.indices 0 n)) ∷ [])
  instance-agrees a n rewrite truth a (input n ∷ []) | inputs-agree (C.indices 0 n) = refl

open import CookDAG using (evaluate; compile-correct)
sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

agrees-with-DAG : ∀ σ n a → P.evalP (matrix a (input n ∷ [])) σ ≡ evaluate σ (C.compile n a)
agrees-with-DAG σ n a = trans (Compare.instance-agrees σ a n) (sym (compile-correct σ n a))

-- A polynomial bound for the specialised steps therefore suffices for
-- polynomially many total proof lines, with every prefix covered once.
prefix-lines : ∀ {Γ} (Q : Word → Prop) (base : Γ ⊢ Q []) steps w budget →
  (∀ u → C.len u ≤ C.len w → HB.lines (steps u) ≤ budget) →
  HB.lines (prefixes Q base steps w) ≤ C.len w * suc budget + HB.lines base
prefix-lines Q base steps [] budget bound = ≤refl
prefix-lines Q base steps (d ∷ w) budget bound
  rewrite HB.assoc budget (C.len w * suc budget) (HB.lines base) =
  P.s≤ (PWSize.sum-mono (bound (d ∷ w) ≤refl)
       (prefix-lines Q base steps w budget (λ u h → bound u (P.≤step h))))

-- Fixed-width induction. The matrix, its parameters and the target proof
-- calculus are the concrete ones above. Both generic predecessor and generic
-- result inhabit the same register width throughout the scan.
pad : Nat → Word → Word
pad zero xs = []
pad (suc n) [] = noP ∷ pad n []
pad (suc n) (b ∷ xs) = b ∷ pad n xs

length-pad : ∀ n w → C.len (pad n w) ≡ n
length-pad zero w = refl
length-pad (suc n) [] = C.cong suc (length-pad n [])
length-pad (suc n) (b ∷ w) = C.cong suc (length-pad n w)

length-fresh : ∀ c j n → C.len (fresh c j n) ≡ n
length-fresh c j zero = refl
length-fresh c j (suc n) = C.cong suc (length-fresh c (suc j) n)

pad-exact : ∀ n w → C.len w ≡ n → pad n w ≡ w
pad-exact zero [] eq = refl
pad-exact (suc n) (b ∷ w) eq = C.cong (b ∷_) (pad-exact n w (C.cong pred eq))
  where
  pred : Nat → Nat
  pred zero = zero
  pred (suc i) = i

sub-pad : ∀ σ n w → Inst.w σ (pad n w) ≡ pad n (Inst.w σ w)
sub-pad σ zero w = refl
sub-pad σ (suc n) [] = C.cong (noP ∷_) (sub-pad σ n [])
sub-pad σ (suc n) (b ∷ w) = C.cong (subP σ b ∷_) (sub-pad σ n w)

repad : ∀ m n w → C.len w ≤ n → pad m (pad n w) ≡ pad m w
repad zero n w h = refl
repad (suc m) zero [] h = refl
repad (suc m) (suc n) [] h = C.cong (noP ∷_) (repad m n [] P.z≤)
repad (suc m) (suc n) (b ∷ w) (P.s≤ h) = C.cong (b ∷_) (repad m n w h)

parent-pad : ∀ n w → C.len w ≤ n → pad n (C.tail (pad n w)) ≡ pad n (C.tail w)
parent-pad zero [] h = refl
parent-pad (suc n) [] h = repad (suc n) n [] P.z≤
parent-pad (suc n) (b ∷ w) (P.s≤ h) = repad (suc n) n w h

atWidth : ∀ c n w → Inst.w (assign c (pad n w)) (fresh c 0 n) ≡ pad n w
atWidth c n w with fresh-recovers c (pad n w)
... | eq rewrite length-pad n w = eq

StepAt : Nat → C.Formula → Parameters → List Prop → Set
StepAt n a e Γ = ∀ {Δ} → Γ ⊆ Δ → (z : Word) → C.len z ≡ n →
  Real (source a (pad n (C.tail z) ∷ e)) Δ → Real (source a (z ∷ e)) Δ

cast-lines : ∀ {p q Γ} (e : p ≡ q) (d : Γ ⊢ p) → HB.lines (cast e d) ≡ HB.lines d
cast-lines refl d = refl

record Specialisation (Γ : List Prop) (p : Prop) (k : Nat) : Set where
  constructor specialised
  field result : Γ ⊢ p
        sameCost : HB.lines result ≡ k

module Fixed {Γ : List Prop} (a : C.Formula) (e : Parameters) (n : Nat) where
  m = λ w → matrix a (w ∷ e)
  c = P.max (capList cap Γ) (capList (capList cap) e)
  z = fresh c 0 n

  Generic = Γ ⊢ (m (pad n (C.tail z)) ⇒ m z)

  probe : StepAt n a e Γ → Generic
  probe step = H.deduct (H.readback (certificate a (z ∷ e))
    (step H.there z (length-fresh c 0 n) (H.reflect (certificate a _) (H.hyp H.here))))

  specialiseOnce : (g : Generic) (w : Word) → C.len w ≤ n →
    Specialisation Γ (m (pad n (C.tail w)) ⇒ m (pad n w)) (HB.lines g)
  specialiseOnce g w short = specialised (cast goal (subProof σ keep g))
    (trans (cast-lines goal (subProof σ keep g)) (subProof-lines σ keep g))
    where
    σ = assign c (pad n w)
    keep : ∀ {q} → q ∈ Γ → subP σ q ∈ Γ
    keep {q} i rewrite fixes c (pad n w) q (≤trans (member-bound cap i) (P.max-left _ _)) = i
    env-fixed : Inst.env σ e ≡ e
    env-fixed = fixList (capList cap) c (fixList cap c (fixes c (pad n w))) e (P.max-right _ _)
    head-law : Inst.w σ z ≡ pad n w
    head-law = atWidth c n w
    tail-law : Inst.w σ (C.tail z) ≡ C.tail (pad n w)
    tail-law = trans (CC.Lift.tail' gates gates (subP σ) (subHom σ) z) (C.cong C.tail head-law)
    previous : Inst.w σ (pad n (C.tail z)) ≡ pad n (C.tail w)
    previous = trans (sub-pad σ n (C.tail z)) (trans (C.cong (pad n) tail-law) (parent-pad n w short))
    goal : subP σ (m (pad n (C.tail z)) ⇒ m z) ≡ (m (pad n (C.tail w)) ⇒ m (pad n w))
    goal rewrite Inst.natural σ a (pad n (C.tail z) ∷ e) | Inst.natural σ a (z ∷ e)
               | env-fixed | head-law | previous = refl

  plug : Generic → (w : Word) → C.len w ≤ n → Γ ⊢ (m (pad n (C.tail w)) ⇒ m (pad n w))
  plug g w short = Specialisation.result (specialiseOnce g w short)

  scan : Γ ⊢ m (pad n []) → Generic → ∀ w → C.len w ≤ n → Γ ⊢ m (pad n w)
  scan base g [] short = base
  scan base g (b ∷ w) short = H.mp (plug g (b ∷ w) short) (scan base g w (≤trans (P.≤step ≤refl) short))

  -- One probe, n specialisations, n MP links. The register values stay
  -- as wires in each substitution instead of duplicating the accumulating proof.
  run : Γ ⊢ m (pad n []) → StepAt n a e Γ → ∀ w → C.len w ≡ n → Γ ⊢ m w
  run base step w eq = go (scan base (probe step) w short)
    where
    short : C.len w ≤ n
    short rewrite sym eq = ≤refl
    go : Γ ⊢ m (pad n w) → Γ ⊢ m w
    go = cast (C.cong m (pad-exact n w eq))

  scan-lines : ∀ base g w short →
    HB.lines (scan base g w short) ≡ C.len w * suc (HB.lines g) + HB.lines base
  scan-lines base g [] short = refl
  scan-lines base g (b ∷ w) short
    rewrite Specialisation.sameCost (specialiseOnce g (b ∷ w) short)
          | scan-lines base g w (≤trans (P.≤step ≤refl) short)
          | HB.assoc (HB.lines g) (C.len w * suc (HB.lines g)) (HB.lines base) = refl

-- The conjunction lemma is discharged once, before receiving the proof of
-- the next bit. Consequently ordinary word-equality reflexivity adds the
-- same fixed number of Hilbert lines for every additional bit.
reflexiveBase = HB.lines (wordReflexive {[]} [])
reflexiveBit = suc (HB.lines (H.mp (andLemma {[]} {negP (xorP noP noP)} {noP})
                                      (xorSelfFalse noP)))

reflexivity-lines : ∀ {Γ} w →
  HB.lines (wordReflexive {Γ} w) ≡ C.len w * reflexiveBit + reflexiveBase
reflexivity-lines [] = refl
reflexivity-lines {Γ} (x ∷ xs) =
  trans (C.cong (reflexiveBit +_) (reflexivity-lines {Γ} xs))
        (sym (HB.assoc reflexiveBit (C.len xs * reflexiveBit) reflexiveBase))

-- A closed use of the one-probe construction, with an actual arithmetic
-- step and a symbolic word of arbitrary width.
module FixedExample (n : Nat) where
  theorem = C.eq (C.half (C.dbl (C.var 0))) (C.var 0)
  module F = Fixed {[]} theorem [] n

  base : [] ⊢ F.m (pad n [])
  base = wordReflexive (pad n [])
  step : StepAt n theorem [] []
  step future z width previous = wordReflexive z
  input-width : C.len (input n) ≡ n
  input-width = trans (C.len-map atomP (C.indices 0 n)) (lengthIndices 0 n)
    where
    lengthIndices : ∀ j m → C.len (C.indices j m) ≡ m
    lengthIndices j zero = refl
    lengthIndices j (suc m) = C.cong suc (lengthIndices (suc j) m)

  proof : [] ⊢ matrix theorem (input n ∷ [])
  proof = F.run base step (input n) input-width

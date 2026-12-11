{-# OPTIONS --safe --without-K #-}
module CookCaseSharp where

import CookCaseReadback as K
import CookReadback as R
import CookTautology as T
import Cook as C
import CookCorrect as CC
import CookArithmetic as A
import CookNat as N
import CookSharp as S
import Witness as W
import WitnessCook as WC
import PW as P
open W using (F; Word; Matrix; Ctx; Der; Holds; tt; bit; at; eval; _▸_; ε; bot; _⇒_; _→ᵇ_)
open K using (Entry; entry; _∧_; _∨_)
open P using (_≤_; z≤; s≤; ≤refl; ≤trans; ≤step)
open A using (_∙_; cong; sym)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

pad : ∀ b → List Bool → Word b
pad zero w = ε
pad (suc b) [] = bot ▸ pad b []
pad (suc b) (x ∷ w) = R.bitConstant x ▸ pad b w

zeros-correct : ∀ σ b → WC.wordValue σ (pad b []) ≡ 0
zeros-correct σ zero = refl
zeros-correct σ (suc b) rewrite zeros-correct σ b = refl

pad-correct : ∀ σ b w → C.len w ≤ b → WC.wordValue σ (pad b w) ≡ A.value w
pad-correct σ b [] le = zeros-correct σ b
pad-correct σ (suc b) (true ∷ w) (s≤ le) rewrite pad-correct σ b w le = refl
pad-correct σ (suc b) (false ∷ w) (s≤ le) rewrite pad-correct σ b w le = refl

len-bump : ∀ w → C.len (C.bump w) ≤ suc (C.len w)
len-bump [] = ≤refl
len-bump (false ∷ w) = ≤step ≤refl
len-bump (true ∷ w) = s≤ (len-bump w)

len-bits : ∀ i → C.len (C.bits i) ≤ i
len-bits zero = z≤
len-bits (suc i) = ≤trans (len-bump (C.bits i)) (s≤ (len-bits i))

num : ∀ b → Nat → Word b
num b i = pad b (C.bits i)

num-value : ∀ σ b i → i ≤ b → WC.wordValue σ (num b i) ≡ i
num-value σ b i le = pad-correct σ b (C.bits i) (≤trans (len-bits i) le) ∙ A.bits-value i

-- These flags are the compiler's actual guard gates, including the constant
-- true guard for i=0. They are shared between a numerical row and its case.
flag : C.Term → R.Params → Nat → F
flag t e i = at (C.Word.guard (WC.ops {0}) i (R.Sym.term t (R.enc e))) W.ε

bit-word : ∀ t e σ → List Bool
bit-word t e σ = R.B.term t (C.map (C.map (eval σ)) e)

flag-eval : ∀ t e i σ → eval σ (flag t e i) ≡ C.Word.guard C.boolean i (bit-word t e σ)
flag-eval t e i σ = L.guard' i w ∙ cong (C.Word.guard C.boolean i)
  (L.terms t (R.enc e) ∙ cong (R.B.term t) (WC.map-env σ W.ε e))
  where
  val = λ m → eval σ (at m W.ε)
  module L = CC.Lift (WC.ops {0}) C.boolean val (WC.kit-correct σ W.ε)
  w = R.Sym.term t (R.enc e)

actual-eq : ∀ t e σ → S.actual (bit-word t e σ) ≡ R.actual t e σ
actual-eq t e σ = S.actual-value (bit-word t e σ) ∙ cong S.bitLength (A.term-value t _)

rows : ∀ b → (Nat → F) → Nat → List (Entry b)
rows b flagAt zero = entry (num b 0) (flagAt 0) ∷ []
rows b flagAt (suc k) = entry (num b (suc k)) (flagAt (suc k)) ∷ rows b flagAt k

cases : ∀ b t e → List (Entry b)
cases b t e = rows b (flag t e) (R.bound t e)

ground : ∀ b → C.Term → C.Formula → R.Params → F
ground b t f e = K.universal (cases b t e) (WC.compileMatrix b f e)

reflect : ∀ {Γ} b t f e → Der Γ (ground b t f e) →
  K.RealAll (cases b t e) (WC.compileMatrix b f e) Γ
reflect b t f e = K.reflect (cases b t e) (WC.compileMatrix b f e)

readback : ∀ {Γ} b t f e → K.RealAll (cases b t e) (WC.compileMatrix b f e) Γ →
  Der Γ (ground b t f e)
readback b t f e = K.readback (cases b t e) (WC.compileMatrix b f e)

cast≤ : ∀ {a b b'} → b ≡ b' → a ≤ b → a ≤ b'
cast≤ refl h = h

held : ∀ {b} → b ≡ true → Holds b
held refl = tt

isTrue : ∀ {b} → Holds b → b ≡ true
isTrue tt = refl

active-in : ∀ t e i σ → i ≤ R.actual t e σ → Holds (eval σ (flag t e i))
active-in t e i σ le = held (flag-eval t e i σ ∙ S.guard-active i _ (cast≤ (sym (actual-eq t e σ)) le))

active-out : ∀ t e i σ → Holds (eval σ (flag t e i)) → i ≤ R.actual t e σ
active-out t e i σ h = cast≤ (actual-eq t e σ) (S.guard-only i _ (sym (flag-eval t e i σ) ∙ isTrue h))

member : ∀ b h q i → i ≤ q → entry (num b i) (h i) W.∈ rows b h q
member b h zero .zero z≤ = W.head
member b h (suc q) i le with T.equal i (suc q)
... | T.yes refl = W.head
... | T.no ne = W.later (member b h q i (R.less-equal le ne))

row-body : ∀ σ b f e i → i ≤ b → eval σ (at (WC.compileMatrix b f e) (num b i))
                             ≡ N.formNat f (i ∷ R.values σ e)
row-body σ b f e i le = WC.matrix-correct b f e σ (num b i)
  ∙ cong (λ j → N.formNat f (j ∷ R.values σ e)) (num-value σ b i le)

forall-elim : ∀ b t f e σ → R.bound t e ≤ b → Holds (eval σ (ground b t f e)) →
              Holds (N.formNat (C.allLen t f) (R.values σ e))
forall-elim b t f e σ enough qs = R.all-build (λ i → N.formNat f (i ∷ R.values σ e)) (R.actual t e σ) step
  where
  step : ∀ i → i ≤ R.actual t e σ → Holds (N.formNat f (i ∷ R.values σ e))
  step i le = R.transport (row-body σ b f e i (≤trans hi enough))
              (W.elim {eval σ (flag t e i)}
                (W.elim {eval σ (ground b t f e)} (W.sound {Γ = W.Empty} (K.project (cases b t e) (WC.compileMatrix b f e)
                  (member b (flag t e) (R.bound t e) i hi)) σ (λ ())) qs) (active-in t e i σ le))
    where hi = ≤trans le (R.bound-valid t e σ)

forall-build : ∀ b h r σ q → (∀ i → i ≤ q → Holds (eval σ (h i ⇒ at r (num b i)))) →
               Holds (eval σ (K.universal (rows b h q) r))
forall-build b h r σ zero ok = R.transport (sym (R.both-value (h 0 ⇒ at r (num b 0)) K.top σ))
  (R.bothI (ok 0 z≤) tt)
forall-build b h r σ (suc q) ok =
  R.transport (sym (R.both-value (h (suc q) ⇒ at r (num b (suc q))) (K.universal (rows b h q) r) σ))
    (R.bothI (ok _ ≤refl) (forall-build b h r σ q (λ i le → ok i (≤step le))))

forall-intro : ∀ b t f e σ → R.bound t e ≤ b → Holds (N.formNat (C.allLen t f) (R.values σ e)) →
              Holds (eval σ (ground b t f e))
forall-intro b t f e σ enough h = forall-build b (flag t e) (WC.compileMatrix b f e) σ (R.bound t e)
  (λ i le → W.intro {eval σ (flag t e i)} (λ ok → R.transport (sym (row-body σ b f e i (≤trans le enough)))
    (R.all-project (λ j → N.formNat f (j ∷ R.values σ e)) (R.actual t e σ) i (active-out t e i σ ok) h)))

equalB : ∀ a b → (Holds a → Holds b) → (Holds b → Holds a) → a ≡ b
equalB false false f g = refl
equalB false true f g with g tt
... | ()
equalB true false f g with f tt
... | ()
equalB true true f g = refl

forall-correct : ∀ b t f e σ → R.bound t e ≤ b →
    eval σ (ground b t f e) ≡ N.formNat (C.allLen t f) (R.values σ e)
forall-correct b t f e σ ok = equalB _ _ (forall-elim b t f e σ ok) (forall-intro b t f e σ ok)

wordBits : ∀ {b} → (Nat → Bool) → Word b → List Bool
wordBits {b} σ w = WC.tab b (λ i → eval σ (bit w i))

head-test : ∀ a c σ → eval σ ((a ⇒ c) ∧ (c ⇒ a)) ≡ C.notB (C.xorB (eval σ a) (eval σ c))
head-test a c σ with eval σ a | eval σ c
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl

word-test : ∀ {b} σ (u v : Word b) →
  eval σ (K.sameWord u v) ≡ C.Word.eqW C.boolean (wordBits σ u) (wordBits σ v)
word-test σ ε ε = refl
word-test σ (a ▸ us) (c ▸ vs) rewrite R.both-value ((a ⇒ c) ∧ (c ⇒ a)) (K.sameWord us vs) σ
                                     | head-test a c σ | word-test σ us vs = refl

num-test : ∀ σ b i (v : Word b) → i ≤ b →
  eval σ (K.sameWord (num b i) v) ≡ (i Agda.Builtin.Nat.== WC.wordValue σ v)
num-test σ b i v le = (word-test σ (num b i) v ∙ A.eq-value (wordBits σ (num b i)) (wordBits σ v))
                     ∙ cong (λ j → j Agda.Builtin.Nat.== WC.wordValue σ v) (num-value σ b i le)

or-eval : ∀ a c σ → eval σ (a ∨ c) ≡ C.orB (eval σ a) (eval σ c)
or-eval a c σ with eval σ a | eval σ c
... | false | _ = refl
... | true | _ = refl

data Choice (A B : Set) : Set where
  l : A → Choice A B
  r : B → Choice A B

split : ∀ x y → Holds (C.orB x y) → Choice (Holds x) (Holds y)
split true y h = l tt
split false y h = r h

openOr : ∀ x y σ → Holds (eval σ (x ∨ y)) → Choice (Holds (eval σ x)) (Holds (eval σ y))
openOr x y σ h = split (eval σ x) (eval σ y) (R.transport (or-eval x y σ) h)

guard-witness : ∀ b h q v σ → Holds (eval σ (K.guard (rows b h q) v)) →
  Σ Nat (λ i → Σ (i ≤ q) (λ _ → Holds (eval σ (K.hit v (entry (num b i) (h i))))))
guard-witness b h zero v σ proof with openOr (K.hit v (entry (num b 0) (h 0))) bot σ proof
... | l p = 0 , z≤ , p
... | r ()
guard-witness b h (suc q) v σ proof with openOr (K.hit v (entry (num b (suc q)) (h (suc q)))) (K.guard (rows b h q) v) σ proof
... | l p = suc q , ≤refl , p
... | r tail with guard-witness b h q v σ tail
...   | i , le , test = i , ≤step le , test

guard-out : ∀ b t e (v : Word b) σ → R.bound t e ≤ b →
  Holds (eval σ (K.guard (cases b t e) v)) → WC.wordValue σ v ≤ R.actual t e σ
guard-out b t e v σ ok g with guard-witness b (flag t e) (R.bound t e) v σ g
... | i , le , hit = after eq (active-out t e i σ (R.bothR {eval σ (K.sameWord (num b i) v)} joint))
  where
  joint = R.transport (R.both-value (K.sameWord (num b i) v) (flag t e i) σ) hit
  eq = R.eq-nat i (WC.wordValue σ v) (R.transport (num-test σ b i v (≤trans le ok)) (R.bothL {eval σ (K.sameWord (num b i) v)} joint))
  after : ∀ {i j k} → i ≡ j → i ≤ k → j ≤ k
  after refl p = p

guard-in : ∀ b t e (v : Word b) σ → R.bound t e ≤ b → WC.wordValue σ v ≤ R.actual t e σ →
  Holds (eval σ (K.guard (cases b t e) v))
guard-in b t e v σ ok le = W.elim {eval σ (K.hit v (entry (num b i) (flag t e i)))}
  (W.sound {Γ = W.Empty} (K.inject (cases b t e) v (member b (flag t e) (R.bound t e) i hi)) σ (λ ()))
  (R.transport (sym (R.both-value (K.sameWord (num b i) v) (flag t e i) σ))
    (R.bothI (R.transport (sym (num-test σ b i v (≤trans hi ok))) (R.eq-id i)) (active-in t e i σ le)))
  where i = WC.wordValue σ v
        hi = ≤trans le (R.bound-valid t e σ)

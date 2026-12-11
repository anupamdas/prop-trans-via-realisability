{-# OPTIONS --safe --without-K #-}
module CookReadback where

import Cook as C
import CookSharp as S
import CookCorrect as CC
import CookArithmetic as A
import CookNat as N
import Witness as W
import WitnessCook as WC
import PW as P
import CookTautology as T
open W using (F; bot; _⇒_; Der; Ctx; Incl; Holds; tt; _·_; ded; hyp; here; wk; neg; rename; eval; _→ᵇ_)
open P using (_≤_; z≤; s≤; ≤refl; ≤step; ≤trans)
open A using (cong; sym; _∙_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

Word = List F
Params = List Word
module B = C.Interpret C.boolean
module Sym = C.Interpret (WC.ops {0})
enc = C.map (C.map (W.fixed {0}))
value : (Nat → Bool) → Word → Nat
value σ v = A.value (C.map (eval σ) v)
values : (Nat → Bool) → Params → List Nat
values = WC.paramValues

ground : C.Formula → Params → F
ground a e = W.at (Sym.form a (enc e)) W.ε

point : ∀ a e σ → eval σ (ground a e) ≡ N.formNat a (values σ e)
point a e σ = (L.forms WC.ops C.boolean v (WC.kit-correct σ W.ε) a (enc e)
               ∙ cong (B.form a) (WC.map-env σ W.ε e)) ∙ N.form-correct a _
  where
  module L = CC.Lift
  v = λ m → eval σ (W.at m W.ε)

-- v <= |t| is presented by its feasible case split
--   exists i <= |t| (i=v).
-- Under a valuation this is equivalent to the usual numerical inequality.
guard : C.Term → Word → Params → F
guard t v e = ground (C.exLen (WC.liftTerm t) (C.eq (C.var 0) (C.var 1))) (v ∷ e)

lift-correct : ∀ t n e → A.termNat (WC.liftTerm t) (n ∷ e) ≡ A.termNat t e
lift-correct (C.var i) n e = refl
lift-correct (C.lit i) n e = refl
lift-correct (C.succ t) n e = cong suc (lift-correct t n e)
lift-correct (C.half t) n e = cong A.halfNat (lift-correct t n e)
lift-correct (C.dbl t) n e = cong A.double (lift-correct t n e)
lift-correct (C.plus t u) n e rewrite lift-correct t n e | lift-correct u n e = refl
lift-correct (C.times t u) n e rewrite lift-correct t n e | lift-correct u n e = refl

actual : C.Term → Params → (Nat → Bool) → Nat
actual t e σ = S.bitLength (A.termNat t (values σ e))

guard-correct : ∀ t v e σ → eval σ (guard t v e) ≡ S.upto C.existential (actual t e σ) (λ i → i == value σ v)
guard-correct t v e σ rewrite point (C.exLen (WC.liftTerm t) (C.eq (C.var 0) (C.var 1))) (v ∷ e) σ
                             | lift-correct t (value σ v) (values σ e) = refl

transport : ∀ {a b} → a ≡ b → Holds a → Holds b
transport refl h = h

bothL : ∀ {a b} → Holds (C.andB a b) → Holds a
bothL {false} ()
bothL {true} h = tt
bothR : ∀ {a b} → Holds (C.andB a b) → Holds b
bothR {false} ()
bothR {true} h = h
bothI : ∀ {a b} → Holds a → Holds b → Holds (C.andB a b)
bothI tt tt = tt

less-equal : ∀ {i n} → i ≤ suc n → (i ≡ suc n → T.Void) → i ≤ n
less-equal {zero} h neq = z≤
less-equal {suc zero} {zero} h neq = T.absurd (neq refl)
less-equal {suc (suc i)} {zero} (s≤ ()) neq
less-equal {suc i} {suc n} (s≤ h) neq = s≤ (less-equal h (λ eq → neq (cong suc eq)))

all-project : ∀ f k i → i ≤ k → Holds (S.upto C.universal k f) → Holds (f i)
all-project f zero .zero z≤ h = h
all-project f (suc k) i le h with T.equal i (suc k)
... | T.yes refl = bothL {f (suc k)} h
... | T.no ne = all-project f k i (less-equal le ne) (bothR {f (suc k)} h)

all-build : ∀ f k → (∀ i → i ≤ k → Holds (f i)) → Holds (S.upto C.universal k f)
all-build f zero f* = f* 0 z≤
all-build f (suc k) f* = bothI (f* (suc k) ≤refl) (all-build f k (λ i le → f* i (≤step le)))

any-pack : ∀ f k i → i ≤ k → Holds (f i) → Holds (S.upto C.existential k f)
any-pack f zero .zero z≤ h = h
any-pack f (suc k) i le h with T.equal i (suc k)
... | T.yes refl with f (suc k) | h
...   | true | tt = tt
any-pack f (suc k) i le h | T.no ne with f (suc k)
... | true = tt
... | false = any-pack f k i (less-equal le ne) h

Found : Nat → (Nat → Bool) → Set
Found k f = Σ Nat (λ i → Σ (i ≤ k) (λ _ → Holds (f i)))

any-open : ∀ f k → Holds (S.upto C.existential k f) → Found k f
any-open f zero h = 0 , z≤ , h
any-open f (suc k) h with f (suc k) in eq
... | true = suc k , ≤refl , transport (sym eq) tt
... | false with any-open f k h
...   | i , le , w = i , ≤step le , w

eq-nat : ∀ i j → Holds (i == j) → i ≡ j
eq-nat zero zero h = refl
eq-nat zero (suc j) ()
eq-nat (suc i) zero ()
eq-nat (suc i) (suc j) h = cong suc (eq-nat i j h)

eq-id : ∀ i → Holds (i == i)
eq-id zero = tt
eq-id (suc i) = eq-id i

guard-in : ∀ t e v σ → value σ v ≤ actual t e σ → Holds (eval σ (guard t v e))
guard-in t e v σ le = transport (sym (guard-correct t v e σ)) (any-pack _ _ _ le (eq-id (value σ v)))

guard-out : ∀ t e v σ → Holds (eval σ (guard t v e)) → value σ v ≤ actual t e σ
guard-out t e v σ h with any-open _ _ (transport (guard-correct t v e σ) h)
... | i , le , test rewrite eq-nat i (value σ v) test = le

bound : C.Term → Params → Nat
bound t e = C.len (Sym.term t (enc e))

bound-valid : ∀ t e σ → actual t e σ ≤ bound t e
bound-valid t e σ rewrite sym (A.term-value t (C.map (C.map (eval σ)) e))
                       | sym (S.actual-value (B.term t (C.map (C.map (eval σ)) e))) =
  cast (S.storage-bound _) width
  where
  v = λ m → eval σ (W.at m W.ε)
  w = Sym.term t (enc e)
  cast : ∀ {a b c} → a ≤ b → b ≡ c → a ≤ c
  cast le refl = le
  width : C.len (B.term t (C.map (C.map (eval σ)) e)) ≡ C.len w
  width = cong C.len (sym (cong (B.term t) (WC.map-env σ W.ε e))
                      ∙ sym (CC.Lift.terms WC.ops C.boolean v (WC.kit-correct σ W.ε) t (enc e)))
          ∙ C.len-map v w

-- The body is a sharp ground proof obligation at every supplied word.
-- A future world may enrich the context before or after choosing the word.
RealAll : C.Term → C.Formula → Params → Ctx → Set₁
RealAll t f e Γ = ∀ {Δ} → Incl Γ Δ → (v : Word) →
  Der Δ (guard t v e) → Der Δ (ground f (v ∷ e))

-- A symbolic index is evaluated only in the proof of this *uniform
-- tautology*. The resulting Hilbert derivation contains all input letters.
instance-taut : ∀ t f e v σ → Holds (eval σ (ground (C.allLen t f) e ⇒ guard t v e ⇒ ground f (v ∷ e)))
instance-taut t f e v σ = W.intro {eval σ (ground (C.allLen t f) e)} (λ all →
  W.intro {eval σ (guard t v e)} (λ inside →
    transport (sym (point f (v ∷ e) σ)) (all-project
      (λ i → N.formNat f (i ∷ values σ e)) (actual t e σ) (value σ v)
      (guard-out t e v σ inside) (transport (point (C.allLen t f) e σ) all))))

reflect : ∀ {Γ} t f e → Der Γ (ground (C.allLen t f) e) → RealAll t f e Γ
reflect t f e d inclusion v guardProof =
  T.complete _ (instance-taut t f e v) · rename inclusion d · guardProof

bitConstant : Bool → F
bitConstant false = bot
bitConstant true = bot ⇒ bot

numeral : Nat → Word
numeral i = C.map bitConstant (C.bits i)

numeral-correct : ∀ i σ → value σ (numeral i) ≡ i
numeral-correct i σ = cong A.value (bits-ok (C.bits i)) ∙ A.bits-value i
  where
  bits-ok : ∀ xs → C.map (eval σ) (C.map bitConstant xs) ≡ xs
  bits-ok [] = refl
  bits-ok (false ∷ xs) = cong (false ∷_) (bits-ok xs)
  bits-ok (true ∷ xs) = cong (true ∷_) (bits-ok xs)

both : F → F → F
both a b = neg (a ⇒ neg b)

pair : ∀ {Γ a b} → Der Γ a → Der Γ b → Der Γ (both a b)
pair p q = ded ((hyp here · wk p) · wk q)

both-value : ∀ a b σ → eval σ (both a b) ≡ C.andB (eval σ a) (eval σ b)
both-value a b σ with eval σ a | eval σ b
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl

bundle : (Nat → F) → Nat → F
bundle f zero = f 0
bundle f (suc i) = both (f (suc i)) (bundle f i)

bundle-value : ∀ f i σ → eval σ (bundle f i) ≡ S.upto C.universal i (λ j → eval σ (f j))
bundle-value f zero σ = refl
bundle-value f (suc i) σ rewrite both-value (f (suc i)) (bundle f i) σ | bundle-value f i σ = refl

pack : ∀ {Γ} f i → (∀ j → Der Γ (f j)) → Der Γ (bundle f i)
pack f zero proof = proof 0
pack f (suc i) proof = pair (proof (suc i)) (pack f i proof)

row : C.Term → C.Formula → Params → Nat → F
row t f e i = guard t (numeral i) e ⇒ ground f (numeral i ∷ e)

collect-taut : ∀ t f e σ → Holds (eval σ (bundle (row t f e) (bound t e) ⇒ ground (C.allLen t f) e))
collect-taut t f e σ = W.intro {eval σ (bundle (row t f e) (bound t e))} (λ all →
  transport (sym (point (C.allLen t f) e σ)) (all-build _ (actual t e σ) (one all)))
  where
  one : Holds (eval σ (bundle (row t f e) (bound t e))) → ∀ i → i ≤ actual t e σ → Holds (N.formNat f (i ∷ values σ e))
  one all i le = transport (point f (numeral i ∷ e) σ ∙ cong (λ x → N.formNat f (x ∷ values σ e)) (numeral-correct i σ))
    (W.elim {eval σ (guard t (numeral i) e)} (all-project (λ j → eval σ (row t f e j))
      (bound t e) i (≤trans le (bound-valid t e σ)) (transport (bundle-value (row t f e) (bound t e) σ) all))
      (guard-in t e (numeral i) σ (cast (numeral-correct i σ) le)))
    where
    cast : ∀ {m n k} → m ≡ n → n ≤ k → m ≤ k
    cast refl p = p

readback : ∀ {Γ} t f e → RealAll t f e Γ → Der Γ (ground (C.allLen t f) e)
readback t f e real = T.complete _ (collect-taut t f e) ·
  pack (row t f e) (bound t e) (λ i → ded (real W.old (numeral i) (hyp here)))

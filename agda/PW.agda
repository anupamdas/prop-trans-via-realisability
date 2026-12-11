{-# OPTIONS --safe --without-K #-}
module PW where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The indices in var count binders outward. In a quantifier allB t A
-- or exB t A, t belongs to the old scope and A to the extended scope.
data Term : Set where
  lit var : Nat → Term
  add mul : Term → Term → Term

data Formula : Set where
  top bot : Formula
  eq lt : Term → Term → Formula
  rel : Term → Formula
  neg : Formula → Formula
  conj disj imp : Formula → Formula → Formula
  allB exB : Term → Formula → Formula

Env = Nat → Nat

extend : Nat → Env → Env
extend x ρ zero    = x
extend x ρ (suc j) = ρ j

input : Nat → Env
input n = extend n (λ _ → zero)

evalT : Term → Env → Nat
evalT (lit n) ρ   = n
evalT (var i) ρ   = ρ i
evalT (add s t) ρ = evalT s ρ + evalT t ρ
evalT (mul s t) ρ = evalT s ρ * evalT t ρ

-- A separate spine retains an unbounded-fan-in gate as a single level.
mutual
  data Prop : Set where
    yesP noP : Prop
    atomP : Nat → Prop
    negP : Prop → Prop
    andP orP impP : Prop → Prop → Prop
    allP anyP : Props → Prop
  data Props : Set where
    nilP : Props
    consP : Prop → Props → Props

build : Nat → Nat → (Nat → Prop) → Props
build zero    i f = nilP
build (suc k) i f = consP (f i) (build k (suc i) f)

constant : Bool → Prop
constant true  = yesP
constant false = noP

translate : Formula → Env → Prop
translate top        ρ = yesP
translate bot        ρ = noP
translate (eq s t)   ρ = constant (evalT s ρ == evalT t ρ)
translate (lt s t)   ρ = constant (evalT s ρ < evalT t ρ)
translate (rel t)    ρ = atomP (evalT t ρ)
translate (neg a)    ρ = negP (translate a ρ)
translate (conj a b) ρ = andP (translate a ρ) (translate b ρ)
translate (disj a b) ρ = orP (translate a ρ) (translate b ρ)
translate (imp a b)  ρ = impP (translate a ρ) (translate b ρ)
translate (allB t a) ρ = allP (build (evalT t ρ) zero (λ i → translate a (extend i ρ)))
translate (exB t a)  ρ = anyP (build (evalT t ρ) zero (λ i → translate a (extend i ρ)))

run : Formula → Nat → Prop
run a n = translate a (input n)

notᵇ : Bool → Bool
notᵇ true  = false
notᵇ false = true

andᵇ orᵇ impliesᵇ : Bool → Bool → Bool
andᵇ true  b = b
andᵇ false b = false
orᵇ true  b = true
orᵇ false b = b
impliesᵇ true  b = b
impliesᵇ false b = true

Oracle = Nat → Bool

mutual
  evalP : Prop → Oracle → Bool
  evalP yesP        r = true
  evalP noP         r = false
  evalP (atomP i)   r = r i
  evalP (negP a)    r = notᵇ (evalP a r)
  evalP (andP a b)  r = andᵇ (evalP a r) (evalP b r)
  evalP (orP a b)   r = orᵇ (evalP a r) (evalP b r)
  evalP (impP a b)  r = impliesᵇ (evalP a r) (evalP b r)
  evalP (allP xs)   r = foldP andᵇ true xs r
  evalP (anyP xs)   r = foldP orᵇ false xs r

  foldP : (Bool → Bool → Bool) → Bool → Props → Oracle → Bool
  foldP op e nilP         r = e
  foldP op e (consP a as) r = op (evalP a r) (foldP op e as r)

range : (Bool → Bool → Bool) → Bool → Nat → Nat → (Nat → Bool) → Bool
range op e zero    j f = e
range op e (suc k) j f = op (f j) (range op e k (suc j) f)

-- Independent Tarski evaluation. The interpretation of R is arbitrary.
satisfies : Formula → Env → Oracle → Bool
satisfies top ρ r        = true
satisfies bot ρ r        = false
satisfies (eq s t) ρ r   = evalT s ρ == evalT t ρ
satisfies (lt s t) ρ r   = evalT s ρ < evalT t ρ
satisfies (rel t) ρ r    = r (evalT t ρ)
satisfies (neg a) ρ r    = notᵇ (satisfies a ρ r)
satisfies (conj a b) ρ r = andᵇ (satisfies a ρ r) (satisfies b ρ r)
satisfies (disj a b) ρ r = orᵇ (satisfies a ρ r) (satisfies b ρ r)
satisfies (imp a b) ρ r  = impliesᵇ (satisfies a ρ r) (satisfies b ρ r)
satisfies (allB t a) ρ r = range andᵇ true (evalT t ρ) zero (λ i → satisfies a (extend i ρ) r)
satisfies (exB t a) ρ r  = range orᵇ false (evalT t ρ) zero (λ i → satisfies a (extend i ρ) r)

eval-constant : ∀ b r → evalP (constant b) r ≡ b
eval-constant true  r = refl
eval-constant false r = refl

eval-range : ∀ op e k j f g r → (∀ i → evalP (f i) r ≡ g i) →
  foldP op e (build k j f) r ≡ range op e k j g
eval-range op e zero j f g r h = refl
eval-range op e (suc k) j f g r h rewrite h j | eval-range op e k (suc j) f g r h = refl

correct : ∀ a ρ r → evalP (translate a ρ) r ≡ satisfies a ρ r
correct top        ρ r = refl
correct bot        ρ r = refl
correct (eq s t)   ρ r = eval-constant _ r
correct (lt s t)   ρ r = eval-constant _ r
correct (rel t)    ρ r = refl
correct (neg a)    ρ r rewrite correct a ρ r = refl
correct (conj a b) ρ r rewrite correct a ρ r | correct b ρ r = refl
correct (disj a b) ρ r rewrite correct a ρ r | correct b ρ r = refl
correct (imp a b)  ρ r rewrite correct a ρ r | correct b ρ r = refl
correct (allB t a) ρ r = eval-range andᵇ true (evalT t ρ) zero (λ i → translate a (extend i ρ)) (λ i → satisfies a (extend i ρ) r) r (λ i → correct a (extend i ρ) r)
correct (exB t a)  ρ r = eval-range orᵇ false (evalT t ρ) zero (λ i → translate a (extend i ρ)) (λ i → satisfies a (extend i ρ) r) r (λ i → correct a (extend i ρ) r)

-- Every gate has depth bounded by the nesting of the fixed source formula.
max : Nat → Nat → Nat
max zero b          = b
max (suc a) zero    = suc a
max (suc a) (suc b) = suc (max a b)

rank : Formula → Nat
rank top = zero
rank bot = zero
rank (eq _ _) = zero
rank (lt _ _) = zero
rank (rel _) = zero
rank (neg a) = suc (rank a)
rank (conj a b) = suc (max (rank a) (rank b))
rank (disj a b) = suc (max (rank a) (rank b))
rank (imp a b) = suc (max (rank a) (rank b))
rank (allB t a) = suc (rank a)
rank (exB t a) = suc (rank a)

mutual
  depth : Prop → Nat
  depth yesP = zero
  depth noP = zero
  depth (atomP i) = zero
  depth (negP a) = suc (depth a)
  depth (andP a b) = suc (max (depth a) (depth b))
  depth (orP a b) = suc (max (depth a) (depth b))
  depth (impP a b) = suc (max (depth a) (depth b))
  depth (allP xs) = suc (depths xs)
  depth (anyP xs) = suc (depths xs)

  depths : Props → Nat
  depths nilP = zero
  depths (consP a as) = max (depth a) (depths as)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {b} → zero ≤ b
  s≤ : ∀ {a b} → a ≤ b → suc a ≤ suc b

≤refl : ∀ {a} → a ≤ a
≤refl {zero} = z≤
≤refl {suc a} = s≤ ≤refl

≤step : ∀ {a b} → a ≤ b → a ≤ suc b
≤step z≤ = z≤
≤step (s≤ h) = s≤ (≤step h)

≤trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤trans z≤ q = z≤
≤trans (s≤ p) (s≤ q) = s≤ (≤trans p q)

max-left : ∀ a b → a ≤ max a b
max-left zero b = z≤
max-left (suc a) zero = ≤refl
max-left (suc a) (suc b) = s≤ (max-left a b)

max-right : ∀ a b → b ≤ max a b
max-right zero b = ≤refl
max-right (suc a) zero = z≤
max-right (suc a) (suc b) = s≤ (max-right a b)

max-bound : ∀ {a b c} → a ≤ c → b ≤ c → max a b ≤ c
max-bound z≤ q = q
max-bound (s≤ p) z≤ = s≤ p
max-bound (s≤ p) (s≤ q) = s≤ (max-bound p q)

max-mono : ∀ {a b c d} → a ≤ c → b ≤ d → max a b ≤ max c d
max-mono {c = c} {d = d} p q =
  max-bound (≤trans p (max-left c d)) (≤trans q (max-right c d))

constant-depth : ∀ b → depth (constant b) ≤ zero
constant-depth true = z≤
constant-depth false = z≤

depth-range : ∀ k j f d → (∀ i → depth (f i) ≤ d) → depths (build k j f) ≤ d
depth-range zero j f d h = z≤
depth-range (suc k) j f d h = max-bound (h j) (depth-range k (suc j) f d h)

depth-bound : ∀ a ρ → depth (translate a ρ) ≤ rank a
depth-bound top ρ = z≤
depth-bound bot ρ = z≤
depth-bound (eq s t) ρ = constant-depth _
depth-bound (lt s t) ρ = constant-depth _
depth-bound (rel t) ρ = z≤
depth-bound (neg a) ρ = s≤ (depth-bound a ρ)
depth-bound (conj a b) ρ = s≤ (max-mono (depth-bound a ρ) (depth-bound b ρ))
depth-bound (disj a b) ρ = s≤ (max-mono (depth-bound a ρ) (depth-bound b ρ))
depth-bound (imp a b) ρ = s≤ (max-mono (depth-bound a ρ) (depth-bound b ρ))
depth-bound (allB t a) ρ = s≤ (depth-range (evalT t ρ) zero (λ i → translate a (extend i ρ)) (rank a) (λ i → depth-bound a (extend i ρ)))
depth-bound (exB t a) ρ = s≤ (depth-range (evalT t ρ) zero (λ i → translate a (extend i ρ)) (rank a) (λ i → depth-bound a (extend i ρ)))

open import Agda.Builtin.String using (String; primStringAppend; primShowNat)

infixr 5 _++_
_++_ = primStringAppend

mutual
  render : Prop → String
  render yesP = "⊤"
  render noP = "⊥"
  render (atomP i) = "p_" ++ primShowNat i
  render (negP a) = "¬" ++ render a
  render (andP a b) = "(" ++ render a ++ " ∧ " ++ render b ++ ")"
  render (orP a b) = "(" ++ render a ++ " ∨ " ++ render b ++ ")"
  render (impP a b) = "(" ++ render a ++ " → " ++ render b ++ ")"
  render (allP xs) = renderFlat "⊤" " ∧ " xs
  render (anyP xs) = renderFlat "⊥" " ∨ " xs

  renderFlat : String → String → Props → String
  renderFlat e separator nilP = e
  renderFlat e separator (consP a xs) = "(" ++ render a ++ tail separator xs ++ ")"

  tail : String → Props → String
  tail separator nilP = ""
  tail separator (consP a as) = separator ++ render a ++ tail separator as

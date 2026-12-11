{-# OPTIONS --safe --without-K #-}
module WitnessCollection where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
import Witness as W
import WitnessReal as R
import WitnessCook as M
import CookNat as N
import WitnessCost as Cost
import Cook as C
import CookReadback as Sharp
import PW as P
import PWSize as Poly
open W using (F; Word; Matrix; Fin; first; next; ε; _▸_; _⇒_; _⇛_; arg; fixed; at;
              bot; neg; bit; Ctx; Extend; Incl; Der; ax; hyp; _·_; ded; name; wk; old; here)

castD : ∀ {Γ a b} → a ≡ b → Der Γ a → Der Γ b
castD refl d = d

flip : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
flip refl = refl

both : F → F → F
both a b = neg (a ⇒ neg b)

-- These are fixed Frege derivations, independent of the formulas inserted
-- into them. Joining a family uses each incoming certificate once.
intro : ∀ {Γ a b} → Der Γ (a ⇒ b ⇒ both a b)
intro = ded (ded (ded ((hyp here · hyp (old (old here))) · hyp (old here))))

left : ∀ {Γ a b} → Der Γ (both a b ⇒ a)
left = ded (ax W.DN · ded (hyp (old here) · ded (W.under (hyp (old here) · hyp here))))

right : ∀ {Γ a b} → Der Γ (both a b ⇒ b)
right = ded (ax W.DN · ded (hyp (old here) · W.under (hyp here)))

-- Ragged slots allow the width of the bound on y to depend on its concrete
-- index i. 'width' is the exact number of bits in the one coded witness.
data Blocks : Set where
  end : Blocks
  slot : ∀ b → F → Matrix b → Blocks → Blocks

width count maxWidth : Blocks → Nat
width end = 0
width (slot b g r s) = b + width s
count end = 0
count (slot b g r s) = suc (count s)
maxWidth end = 0
maxWidth (slot b g r s) = P.max b (maxWidth s)

width-bound : ∀ s → width s P.≤ count s * maxWidth s
width-bound end = P.z≤
width-bound (slot b g r s) = Poly.sum-mono (P.max-left b _)
  (P.≤trans (width-bound s) (Poly.prod-mono {a = count s} P.≤refl (P.max-right b _)))

cat : ∀ {m n} → Word m → Word n → Word (m + n)
cat ε y = y
cat (x ▸ xs) y = x ▸ cat xs y

lo : ∀ {m} n → Fin m → Fin (m + n)
lo n first = first
lo n (next i) = next (lo n i)

hi : ∀ m {n} → Fin n → Fin (m + n)
hi zero i = i
hi (suc m) i = next (hi m i)

low-bit : ∀ {m n} (x : Word m) (y : Word n) (i : Fin m) → bit (cat x y) (lo n i) ≡ bit x i
low-bit (x ▸ xs) y first = refl
low-bit (x ▸ xs) y (next i) = low-bit xs y i

high-bit : ∀ {m n} (x : Word m) (y : Word n) (i : Fin n) → bit (cat x y) (hi m i) ≡ bit y i
high-bit ε y i = refl
high-bit (x ▸ xs) y i = high-bit xs y i

rewire : ∀ {m n} → (Fin m → Fin n) → Matrix m → Matrix n
rewire f (fixed a) = fixed a
rewire f (arg i) = arg (f i)
rewire f (a ⇛ b) = rewire f a ⇛ rewire f b

wiring : ∀ {m n} (f : Fin m → Fin n) (r : Matrix m) (a : Word n) (b : Word m) →
  (∀ i → bit a (f i) ≡ bit b i) → at (rewire f r) a ≡ at r b
wiring f (fixed a) _ _ h = refl
wiring f (arg i) _ _ h = h i
wiring f (a ⇛ b) u v h rewrite wiring f a u v h | wiring f b u v h = refl

combined : (s : Blocks) → Matrix (width s)
combined end = fixed (bot ⇒ bot)
combined (slot b g r s) = M.both (fixed g ⇛ rewire (lo (width s)) r)
                                  (rewire (hi b) (combined s))

row-law : ∀ b g r s (x : Word b) (y : Word (width s)) →
  at (combined (slot b g r s)) (cat x y) ≡ both (g ⇒ at r x) (at (combined s) y)
row-law b g r s x y rewrite wiring (lo (width s)) r (cat x y) x (low-bit x y)
                          | wiring (hi b) (combined s) (cat x y) y (high-bit x y) = refl

-- Row realisers are usable under their symbolic guards. No case analysis on
-- those guards takes place in Agda when the word is constructed.
Row : (Γ : Ctx) → ∀ {b} → F → Matrix b → Set₁
Row Γ guard r = ∀ {Δ} → Incl Γ Δ → Der Δ guard → R.Negative r Δ

data Rows (Γ : Ctx) : Blocks → Set₁ where
  done : Rows Γ end
  more : ∀ {b g r s} → Row Γ {b} g r → Rows Γ s → Rows Γ (slot b g r s)

Packed : Ctx → Blocks → Set
Packed Γ s = Σ (Word (width s)) (λ w → Der Γ (at (combined s) w))

packStep : ∀ {Γ} b g r s → Σ (Word b) (λ x → Der (Extend Γ g) (at r x)) →
  Packed Γ s → Packed Γ (slot b g r s)
packStep b g r s (x , pf) (y , ps) =
  cat x y , castD (flip (row-law b g r s x y)) (intro · ded pf · ps)

collect : ∀ {Γ s} → Rows Γ s → Packed Γ s
collect done = ε , W.ident
collect {Γ} (more {b} {g} {r} {s} h rest) = packStep b g r s
  (R.readExists r (h {Extend Γ g} old (hyp here))) (collect rest)

-- Hilbert constructor counts. The exposure of each row witness is charged
-- at its own proof size; the remaining factor 5 is the deduction theorem.
-- Concatenating already computed slots introduces no Boolean gates.
cast-cost : ∀ {Γ a b} (e : a ≡ b) (p : Der Γ a) →
  Cost.nodes (castD e p) ≡ Cost.nodes p
cast-cost refl p = refl

joinNodes : Nat
joinNodes = Cost.nodes (intro {W.Empty} {bot} {bot})

joinBudget : Nat → Nat → Nat
joinBudget a b = suc (suc (joinNodes + a * 5) + b)

joinBudget-mono : ∀ a {b c} → b Cost.≤ c → joinBudget a b Cost.≤ joinBudget a c
joinBudget-mono a le = Cost.s≤ (Cost.plus≤ (Cost.rr (suc (joinNodes + a * 5))) le)

packStep-bound : ∀ {Γ} b g r s (d : Σ (Word b) (λ x → Der (Extend Γ g) (at r x)))
  (p : Packed Γ s) → Cost.nodes (snd (packStep b g r s d p)) Cost.≤
                     joinBudget (Cost.nodes (snd d)) (Cost.nodes (snd p))
packStep-bound b g r s (x , pf) (y , ps)
  rewrite cast-cost (flip (row-law b g r s x y)) (intro · ded pf · ps) =
  Cost.s≤ (Cost.plus≤ (Cost.s≤ (Cost.plus≤ (Cost.rr joinNodes) (Cost.ded-bound pf))) (Cost.rr _))

assemblyBudget : ∀ {Γ s} → Rows Γ s → Nat
assemblyBudget done = Cost.nodes (W.ident {W.Empty} {bot})
assemblyBudget {Γ} (more {g = g} {r = r} h rest) =
  joinBudget (Cost.nodes (snd (R.readExists r (h {Extend Γ g} old (hyp here))))) (assemblyBudget rest)

collect-budget : ∀ {Γ s} (rows : Rows Γ s) →
  Cost.nodes (snd (collect rows)) Cost.≤ assemblyBudget rows
collect-budget done = Cost.rr _
collect-budget {Γ} (more {b} {g} {r} {s} h rest) =
  Cost.trans≤ (packStep-bound b g r s (R.readExists r (h {Extend Γ g} old (hyp here))) (collect rest))
    (joinBudget-mono (Cost.nodes (snd (R.readExists r (h {Extend Γ g} old (hyp here))))) (collect-budget rest))

-- Splitting an arbitrary coded word gives an actual tuple of slots and
-- an equality with its concatenation. This permits readback in both directions.
record Cut (b n : Nat) (w : Word (b + n)) : Set where
  constructor cut
  field headW : Word b
        tailW : Word n
        roundtrip : cat headW tailW ≡ w

split : ∀ b n (w : Word (b + n)) → Cut b n w
split zero n w = cut ε w refl
split (suc b) n (x ▸ w) with split b n w
... | cut firstW rest eq = cut (x ▸ firstW) rest (C.cong (x ▸_) eq)

-- Projections use the actual slice of the incoming word. The certificate
-- retained for the slice is conditional so it is valid at every valuation.
Head : Ctx → ∀ {b} → F → Matrix b → Set
Head Γ {b} g r = Σ (Word b) (λ x → Der Γ (g ⇒ at r x))

uncons : ∀ {Γ} b g r s → Packed Γ (slot b g r s) →
  Σ (Head Γ g r) (λ _ → Packed Γ s)
uncons {Γ} b g r s (w , cert) with split b (width s) w
... | cut x y eq = (x , left · pairPf) , (y , right · pairPf)
  where
  pairPf : Der Γ (both (g ⇒ at r x) (at (combined s) y))
  pairPf = castD (row-law b g r s x y)
    (castD (C.cong (at (combined (slot b g r s))) (flip eq)) cert)

uncollect : ∀ {Γ} (s : Blocks) → Packed Γ s → Rows Γ s
uncollect end _ = done
uncollect (slot b g r s) packed with uncons b g r s packed
... | (x , p) , rest = more (λ incl guard → R.reflectExists r (x , W.rename incl p · guard))
                           (uncollect s rest)

data Cursor (b : Nat) (g : F) (r : Matrix b) : Blocks → Set where
  head : ∀ {s} → Cursor b g r (slot b g r s)
  tail : ∀ {c h q s} → Cursor b g r s → Cursor b g r (slot c h q s)

decode : ∀ {Γ b g r s} → Cursor b g r s → Packed Γ s → Head Γ g r
decode {s = slot b g r s} head p = fst (uncons b g r s p)
decode {s = slot b g r s} (tail i) p = decode i (snd (uncons b g r s p))

-- At a bounded-universal occurrence this replaces all row existentials by
-- one negative existential over the coded tuple. Conversely the same tuple
-- supplies a guarded witness for every row.
collect-negative : ∀ {Γ s} → Rows Γ s → R.Negative (combined s) Γ
collect-negative {s = s} h = R.reflectExists (combined s) (collect h)

uncollect-negative : ∀ {Γ} s → R.Negative (combined s) Γ → Rows Γ s
uncollect-negative s h = uncollect s (R.readExists (combined s) h)

-- Concrete arithmetic instance: all i <= |t| have witnesses y <= u(i).
-- Include every index through the STORAGE bound on t but guard the row by
-- the ACTUAL binary length of t. The width of y is taken from u at each row.
blocksFrom : Nat → Nat → (w : Nat → Nat) → (Nat → F) → ((i : Nat) → Matrix (w i)) → Blocks
blocksFrom zero j w g r = end
blocksFrom (suc n) j w g r = slot (w j) (g j) (r j) (blocksFrom n (suc j) w g r)

rowsFrom : ∀ {Γ} n j w g r →
  (∀ i → Row Γ (g i) (r i)) → Rows Γ (blocksFrom n j w g r)
rowsFrom zero j w g r h = done
rowsFrom (suc n) j w g r h = more (h j) (rowsFrom n (suc j) w g r h)

number-of-rows : ∀ n j w g r → count (blocksFrom n j w g r) ≡ n
number-of-rows zero j w g r = refl
number-of-rows (suc n) j w g r = C.cong suc (number-of-rows n (suc j) w g r)

index : ∀ {n} → Nat → Fin n → Nat
index j first = j
index j (next i) = index (suc j) i

index-suc : ∀ {n} j (i : Fin n) → index (suc j) i ≡ suc (index j i)
index-suc j first = refl
index-suc j (next i) = index-suc (suc j) i

inside : ∀ {n i} → i P.≤ n → Fin (suc n)
inside P.z≤ = first
inside (P.s≤ p) = next (inside p)

inside-index : ∀ {n i} (p : i P.≤ n) → index 0 (inside p) ≡ i
inside-index P.z≤ = refl
inside-index (P.s≤ p) rewrite index-suc 0 (inside p) | inside-index p = refl

locate : ∀ n j w g r (i : Fin n) →
  Cursor (w (index j i)) (g (index j i)) (r (index j i)) (blocksFrom n j w g r)
locate (suc n) j w g r first = head
locate (suc n) j w g r (next i) = tail (locate n (suc j) w g r i)

subst : ∀ {A : Set} (B : A → Set) {a b} → a ≡ b → B a → B b
subst B refl d = d

module Arithmetic (t u : C.Term) (body : C.Formula) (e : Sharp.Params) where
  countRows = suc (Sharp.bound t e)
  indexEnv = λ i → Sharp.numeral i ∷ e
  w = λ i → Sharp.bound u (indexEnv i)
  g = λ i → Sharp.guard t (Sharp.numeral i) e
  r = λ i → M.compileMatrix (w i) (M.boundedBody u body) (indexEnv i)
  dataRows = blocksFrom countRows 0 w g r

  -- This is the bounded-universal reading before coding. Its argument may
  -- be any symbolic word. Collection instantiates it at the concrete rows.
  Given : Ctx → Set₁
  Given Γ = (v : Sharp.Word) → Row Γ (Sharp.guard t v e)
      (M.compileMatrix (Sharp.bound u (v ∷ e)) (M.boundedBody u body) (v ∷ e))

  code : ∀ {Γ} → Given Γ → Packed Γ dataRows
  code h = collect (rowsFrom countRows 0 w g r (λ i → h (Sharp.numeral i)))

  -- The conclusion is a single existential with a word of this many bits.
  size : width dataRows P.≤ countRows * maxWidth dataRows
  size = subst (λ k → width dataRows P.≤ k * maxWidth dataRows)
    (number-of-rows countRows 0 w g r) (width-bound dataRows)

  project : ∀ {Γ} i → i P.≤ Sharp.bound t e → Packed Γ dataRows → Head Γ (g i) (r i)
  project i le = decode (subst (λ j → Cursor (w j) (g j) (r j) dataRows)
    (inside-index le) (locate countRows 0 w g r (inside le)))

  -- For every assignment and every actually active index, decoding the
  -- same packed word yields y satisfying y <= u(i) and the arithmetic body.
  sequence-correct : (packed : Packed W.Empty dataRows) → ∀ σ i → i P.≤ Sharp.actual t e σ →
    Σ Nat (λ y → W.Holds (N.formNat (M.boundedBody u body) (y ∷ i ∷ M.paramValues σ e)))
  sequence-correct packed σ i active with project i (P.≤trans active (Sharp.bound-valid t e σ)) packed
  ... | x , pf = M.wordValue σ x , M.transport (C.cong (λ j →
          N.formNat (M.boundedBody u body) (M.wordValue σ x ∷ j ∷ M.paramValues σ e))
        (Sharp.numeral-correct i σ))
      (M.transport (M.matrix-correct (w i) (M.boundedBody u body) (indexEnv i) σ x)
        (W.elim {a = W.eval σ (g i)} {b = W.eval σ (at (r i) x)} (W.sound pf σ (λ ()))
          (Sharp.guard-in t e (Sharp.numeral i) σ
            (subst (λ j → j P.≤ Sharp.actual t e σ) (flip (Sharp.numeral-correct i σ)) active))))

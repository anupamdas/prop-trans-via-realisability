{-# OPTIONS --safe --erasure --without-K #-}
module PVLibraryEF where

open import PVLibrary
import Cook as C
import CookShared as Sh
import CookCorrect as CC
import CookArithmetic as A
import PWSize as Q
import PVLibraryCorrect as PC
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open C.BitOps

-- A finite set of Hilbert schemes. The schematic letters denote arbitrary
-- shared Boolean circuits. Every instance is built with the same gates as
-- the clocked PV compiler. M is exactly its four-gate multiplexer.
private
  infixr 12 _⇛_
  data Pat : Set where
    X Y Z T F : Pat
    N : Pat → Pat
    _⇛_ O A : Pat → Pat → Pat
    M : Pat → Pat → Pat → Pat

  sub : ∀ {A} → C.BitOps A → Pat → A → A → A → A
  sub op X x y z₁ = x
  sub op Y x y z₁ = y
  sub op Z x y z₁ = z₁
  sub op T x y z₁ = o op
  sub op F x y z₁ = z op
  sub op (N a) x y z₁ = invB op (sub op a x y z₁)
  sub op (a ⇛ b) x y z₁ = either op (invB op (sub op a x y z₁)) (sub op b x y z₁)
  sub op (O a b) x y z₁ = either op (sub op a x y z₁) (sub op b x y z₁)
  sub op (A a b) x y z₁ = both op (sub op a x y z₁) (sub op b x y z₁)
  sub op (M a b c) x y z₁ = Build.mux op (sub op a x y z₁) (sub op b x y z₁) (sub op c x y z₁)

data Schema : Set where
  id-rule compose-rule one-rule zero-rule : Schema
  or-left or-right neg-or : Schema
  yes→ yes← no→ no← : Schema
  low-out low-in mux-low contra and-left and-right orL orR : Schema

private
  pattern-of : Schema → Pat
  pattern-of id-rule = X ⇛ X
  pattern-of compose-rule = (X ⇛ Y) ⇛ (Y ⇛ Z) ⇛ X ⇛ Z
  pattern-of one-rule = T
  pattern-of zero-rule = N F
  pattern-of or-left = X ⇛ O X Y
  pattern-of or-right = Y ⇛ O X Y
  pattern-of neg-or = N X ⇛ N Y ⇛ N (O X Y)
  pattern-of yes→ = X ⇛ M X Y Z ⇛ Y
  pattern-of yes← = X ⇛ Y ⇛ M X Y Z
  pattern-of no→ = N X ⇛ M X Y Z ⇛ Z
  pattern-of no← = N X ⇛ Z ⇛ M X Y Z

  pattern-of low-out = F ⇛ X
  pattern-of low-in = N X ⇛ X ⇛ F
  pattern-of mux-low = M X F F ⇛ F
  pattern-of contra = (X ⇛ Y) ⇛ N Y ⇛ N X
  pattern-of and-left = (X ⇛ Y) ⇛ A X Z ⇛ A Y Z
  pattern-of and-right = (X ⇛ Y) ⇛ A Z X ⇛ A Z Y
  pattern-of orL = (X ⇛ Y) ⇛ O X Z ⇛ O Y Z
  pattern-of orR = (X ⇛ Y) ⇛ O Z X ⇛ O Z Y

  record All₃ (f : Bool → Bool → Bool → Bool) : Set where
    constructor table
    field ttt : f true true true ≡ true; ttf : f true true false ≡ true
          tft : f true false true ≡ true; tff : f true false false ≡ true
          ftt : f false true true ≡ true; ftf : f false true false ≡ true
          fft : f false false true ≡ true; fff : f false false false ≡ true
  row : ∀ {f} → All₃ f → ∀ x y z → f x y z ≡ true
  row t true true true = All₃.ttt t
  row t true true false = All₃.ttf t
  row t true false true = All₃.tft t
  row t true false false = All₃.tff t
  row t false true true = All₃.ftt t
  row t false true false = All₃.ftf t
  row t false false true = All₃.fft t
  row t false false false = All₃.fff t
  valid : ∀ s → All₃ (sub C.boolean (pattern-of s))
  valid id-rule = table refl refl refl refl refl refl refl refl
  valid compose-rule = table refl refl refl refl refl refl refl refl
  valid one-rule = table refl refl refl refl refl refl refl refl
  valid zero-rule = table refl refl refl refl refl refl refl refl
  valid or-left = table refl refl refl refl refl refl refl refl
  valid or-right = table refl refl refl refl refl refl refl refl
  valid neg-or = table refl refl refl refl refl refl refl refl
  valid yes→ = table refl refl refl refl refl refl refl refl
  valid yes← = table refl refl refl refl refl refl refl refl
  valid no→ = table refl refl refl refl refl refl refl refl
  valid no← = table refl refl refl refl refl refl refl refl

  valid low-out = table refl refl refl refl refl refl refl refl
  valid low-in = table refl refl refl refl refl refl refl refl
  valid mux-low = table refl refl refl refl refl refl refl refl
  valid contra = table refl refl refl refl refl refl refl refl
  valid and-left = table refl refl refl refl refl refl refl refl
  valid and-right = table refl refl refl refl refl refl refl refl
  valid orL = table refl refl refl refl refl refl refl refl
  valid orR = table refl refl refl refl refl refl refl refl

module B = Build Sh.operations
Bit = Sh.Bit
neg = invB Sh.operations
infixr 10 _⇒_
_⇒_ : Bit → Bit → Bit
x ⇒ y = either Sh.operations (neg x) y

Ctx = Bit → Set
data Der (Γ : Ctx) : Bit → Set where
  hyp : ∀ {a} → Γ a → Der Γ a
  ax : ∀ s x y z → Der Γ (sub Sh.operations (pattern-of s) x y z)
  mp : ∀ {a b} → Der Γ (a ⇒ b) → Der Γ a → Der Γ b

private
  @0 law : ∀ σ p x y z → Sh.read σ (sub Sh.operations p x y z) ≡ sub C.boolean p (Sh.read σ x) (Sh.read σ y) (Sh.read σ z)
  law σ X x y z = refl
  law σ Y x y z = refl
  law σ Z x y z = refl
  law σ T x y z = refl
  law σ F x y z = refl
  law σ (N p) x y z rewrite Sh.Sound.not-ok σ (sub Sh.operations p x y z) | law σ p x y z = refl
  law σ (O p q) x y z rewrite Sh.Sound.or-ok σ (sub Sh.operations p x y z) (sub Sh.operations q x y z) | law σ p x y z | law σ q x y z = refl
  law σ (p ⇛ q) x y z rewrite Sh.Sound.or-ok σ (neg (sub Sh.operations p x y z)) (sub Sh.operations q x y z)
    | Sh.Sound.not-ok σ (sub Sh.operations p x y z) | law σ p x y z | law σ q x y z = refl
  law σ (A p q) x y z rewrite Sh.Sound.and-ok σ (sub Sh.operations p x y z) (sub Sh.operations q x y z) | law σ p x y z | law σ q x y z = refl
  law σ (M p q r) x y z rewrite PC.Lift.mux-law Sh.operations C.boolean (Sh.read σ) (Sh.Sound.sound σ)
      (sub Sh.operations p x y z) (sub Sh.operations q x y z) (sub Sh.operations r x y z)
      | law σ p x y z | law σ q x y z | law σ r x y z = refl

  mp-valid : ∀ x y → C.orB (C.notB x) y ≡ true → x ≡ true → y ≡ true
  mp-valid .true y d refl = d

@0 sound : ∀ {Γ a} → Der Γ a → (σ : Nat → Bool) → (∀ {b} → Γ b → Sh.read σ b ≡ true) → Sh.read σ a ≡ true
sound (hyp h) σ e = e h
sound (ax s x y z) σ e = law σ (pattern-of s) x y z A.∙ row (valid s) (Sh.read σ x) (Sh.read σ y) (Sh.read σ z)
sound (mp {a} {b} f p) σ e = mp-valid _ _ (A.sym (law σ (X ⇛ Y) a b a) A.∙ sound f σ e) (sound p σ e)

record Equivalent (Γ : Ctx) (a b : Bit) : Set where
  constructor iff
  field forward : Der Γ (a ⇒ b)
        backward : Der Γ (b ⇒ a)
open Equivalent

private
  ident : ∀ {Γ} a → Equivalent Γ a a
  ident a = iff (ax id-rule a a a) (ax id-rule a a a)
  composeD : ∀ {Γ a b c} → Der Γ (a ⇒ b) → Der Γ (b ⇒ c) → Der Γ (a ⇒ c)
  composeD {a = a} {b} {c} p q = mp (mp (ax compose-rule a b c) p) q
  chain : ∀ {Γ a b c} → Equivalent Γ a b → Equivalent Γ b c → Equivalent Γ a c
  chain {Γ} {a} {b} {c} p q = iff (composeD {Γ} {a} {b} {c} (forward p) (forward q)) (composeD {Γ} {c} {b} {a} (backward q) (backward p))

-- Observe the indicated output pin, treating absent high input bits as 0.
entry : ∀ {n} → Ix n → List Bit → Bit
entry vz xs = head (z Sh.operations) xs
entry (vs i) xs = entry i (C.tail xs)

private
  fit-entry : ∀ {n} (i : Ix n) u → entry i (B.fit n u) ≡ entry i u
  fit-entry vz u = refl
  fit-entry (vs i) u = fit-entry i (C.tail u)
  select-entry : ∀ {n} (i : Ix n) c u v → entry i (B.select n c u v) ≡ B.mux c (entry i u) (entry i v)
  select-entry vz c u v = refl
  select-entry (vs i) c u v = select-entry i c (C.tail u) (C.tail v)
  on : ∀ {Γ n} (i : Ix n) c u v → Der Γ c → Equivalent Γ (entry i (B.select n c u v)) (entry i u)
  on i c u v p rewrite select-entry i c u v = iff (mp (ax yes→ c (entry i u) (entry i v)) p) (mp (ax yes← c (entry i u) (entry i v)) p)
  off : ∀ {Γ n} (i : Ix n) c u v → Der Γ (neg c) → Equivalent Γ (entry i (B.select n c u v)) (entry i v)
  off i c u v p rewrite select-entry i c u v = iff (mp (ax no→ c (entry i u) (entry i v)) p) (mp (ax no← c (entry i u) (entry i v)) p)

active : List Bit → Bit
active = C.Word.any Sh.operations

-- These are proof-producing rules. Each result consists of two genuine
-- Hilbert derivations, one for either direction of the bit equality.
-- The clock b is the common physical width chosen for the whole unrolling.
module Register (b : Nat) (e odd : B.Step) (base : List Bit) where
  reg = B.loop b e odd base
  base-eq : ∀ {Γ} (i : Ix b) → Equivalent Γ (entry i (reg [])) (entry i base)
  base-eq i rewrite fit-entry i base = ident _

  positive : ∀ {Γ} (i : Ix b) x xs → Der Γ x → Equivalent Γ (entry i (reg (x ∷ xs))) (entry i (odd xs (reg xs)))
  positive i x xs px = chain (on i (active (x ∷ xs)) inner r present) (on i x o' e' px)
    where
    r = reg xs
    o' = odd xs r
    e' = e xs r
    inner = B.select b x o' e'
    present = mp (ax or-left x (active xs) x) px

  even : ∀ {Γ} (i : Ix b) x xs → Der Γ (neg x) → Der Γ (active xs) →
    Equivalent Γ (entry i (reg (x ∷ xs))) (entry i (e xs (reg xs)))
  even i x xs nx high = chain (on i (active (x ∷ xs)) inner r present) (off i x o' e' nx)
    where
    r = reg xs
    o' = odd xs r
    e' = e xs r
    inner = B.select b x o' e'
    present = mp (ax or-right x (active xs) x) high

  leading-zero : ∀ {Γ} (i : Ix b) x xs → Der Γ (neg x) → Der Γ (neg (active xs)) →
    Equivalent Γ (entry i (reg (x ∷ xs))) (entry i (reg xs))
  leading-zero i x xs nx high = off i (active (x ∷ xs)) inner r absent
    where
    r = reg xs
    inner = B.select b x (odd xs r) (e xs r)
    absent = mp (mp (ax neg-or x (active xs) x) nx) high

-- The composite circuits are literally the circuits for f on the wired
-- outputs of its arguments, so both Hilbert implications are identity.
composition : ∀ {Γ k m n} (i : Ix n) (f : Code m) (args : Codes k m) xs →
  Equivalent Γ (entry i (B.compile (comp f args) xs)) (entry i (B.compile f (B.arguments args xs)))
composition i f args xs = ident _

-- Concrete defining equation at every bit of a compiled recursive call
-- on an odd input. The parent is carried at the SAME register width.
odd-equation : ∀ {Γ k} (p : Q.Poly) (g : Code k) (e odd : Code (suc (suc k))) xs u →
  let one = o Sh.operations; n = Q.value p (width ((one ∷ u) ∷ᵥ xs))
      evenStep = λ v r → B.compile e (v ∷ᵥ r ∷ᵥ xs)
      oddStep = λ v r → B.compile odd (v ∷ᵥ r ∷ᵥ xs)
      parent = B.loop n evenStep oddStep (B.compile g xs) u
  in (i : Ix n) → Equivalent Γ (entry i (B.compile (recN p g e odd) ((one ∷ u) ∷ᵥ xs))) (entry i (oddStep u parent))
odd-equation p g e odd xs u i = Register.positive _ _ _ _ i one u (ax one-rule one one one)
  where one = o Sh.operations

even-equation : ∀ {Γ k} (p : Q.Poly) (g : Code k) (e odd : Code (suc (suc k))) xs u →
  let low = z Sh.operations; n = Q.value p (width ((low ∷ u) ∷ᵥ xs))
      evenStep = λ v r → B.compile e (v ∷ᵥ r ∷ᵥ xs)
      oddStep = λ v r → B.compile odd (v ∷ᵥ r ∷ᵥ xs)
      parent = B.loop n evenStep oddStep (B.compile g xs) u
  in Der Γ (active u) → (i : Ix n) → Equivalent Γ
    (entry i (B.compile (recN p g e odd) ((low ∷ u) ∷ᵥ xs))) (entry i (evenStep u parent))
even-equation p g e odd xs u hi i = Register.even _ _ _ _ i low u (ax zero-rule low low low) hi
  where low = z Sh.operations

zeroes : Nat → List Bit
zeroes zero = []
zeroes (suc n) = z Sh.operations ∷ zeroes n

private
  no-active : ∀ {Γ} n → Der Γ (neg (active (zeroes n)))
  no-active zero = ax zero-rule low low low where low = z Sh.operations
  no-active (suc n) = no-active n

-- A numerically zero argument of any storage width leaves the base
-- register unchanged. The positive-even equation above must not fire here.
padding : ∀ {Γ} b e odd base n (i : Ix b) → Equivalent Γ (entry i (B.loop b e odd base (zeroes n))) (entry i base)
padding b e odd base zero i = Register.base-eq b e odd base i
padding b e odd base (suc n) i =
  chain (Register.leading-zero b e odd base i low (zeroes n) (ax zero-rule low low low) (no-active n))
        (padding b e odd base n i)
  where low = z Sh.operations

-- A constructive, local alternative to case analysis on all input letters.
-- A high bit removed by a physical clock comes with a Frege equivalence to
-- zero. All remaining operations propagate equivalences by fixed schemata.
private
  reverse : ∀ {Γ a b} → Equivalent Γ a b → Equivalent Γ b a
  reverse u = iff (backward u) (forward u)

  andArg : ∀ {Γ a b} c → Equivalent Γ a b → Equivalent Γ (Sh.andF c a) (Sh.andF c b)
  andArg {a = a} {b} c p = iff (mp (ax and-right a b c) (forward p)) (mp (ax and-right b a c) (backward p))
  orArgs : ∀ {Γ a b x y} → Equivalent Γ a b → Equivalent Γ x y → Equivalent Γ (Sh.orF a x) (Sh.orF b y)
  orArgs {Γ} {a} {b} {x} {y} p q = chain {b = Sh.orF b x}
    (iff (mp (ax orL a b x) (forward p)) (mp (ax orL b a x) (backward p)))
    (iff (mp (ax orR x y b) (forward q)) (mp (ax orR y x b) (backward q)))
  muxArgs : ∀ {Γ a b x y} c → Equivalent Γ a b → Equivalent Γ x y → Equivalent Γ (B.mux c a x) (B.mux c b y)
  muxArgs {Γ} {a} {b} {x} {y} c p q = orArgs {a = Sh.andF c a} {Sh.andF c b} {Sh.andF (neg c) x} {Sh.andF (neg c) y}
    (andArg c p) (andArg (neg c) q)
  low = z Sh.operations
  mux0 : ∀ {Γ} c → Equivalent Γ (B.mux c low low) low
  mux0 c = iff (ax mux-low c low low) (ax low-out (B.mux c low low) low low)

pinAt : Nat → List Bit → Bit
pinAt zero xs = head low xs
pinAt (suc i) xs = pinAt i (C.tail xs)

discard : Nat → List Bit → List Bit
discard zero xs = xs
discard (suc i) xs = discard i (C.tail xs)

WordEq : Ctx → List Bit → List Bit → Set
WordEq Γ u v = ∀ i → Equivalent Γ (pinAt i u) (pinAt i v)

NoOverflow : Ctx → Nat → List Bit → Set
NoOverflow Γ n w = ∀ i → Equivalent Γ (pinAt i (discard n w)) low

private
  empty-at : ∀ i → pinAt i [] ≡ low
  empty-at zero = refl
  empty-at (suc i) = empty-at i
  discarded : ∀ n w → C.len w ≡ n → discard n w ≡ []
  discarded zero [] eq = refl
  discarded zero (x ∷ xs) ()
  discarded (suc n) [] ()
  discarded (suc n) (x ∷ xs) eq = discarded n xs (inject eq)
    where inject : ∀ {m n} → suc m ≡ suc n → m ≡ n; inject refl = refl
  exact-fits : ∀ {Γ} n w → C.len w ≡ n → NoOverflow Γ n w
  exact-fits n w eq i rewrite discarded n w eq | empty-at i = ident low

  fit-all : ∀ {Γ} n w → NoOverflow Γ n w → WordEq Γ (B.fit n w) w
  fit-all zero w h i rewrite empty-at i = reverse (h i)
  fit-all (suc n) w h zero = ident _
  fit-all (suc n) w h (suc i) = fit-all n (C.tail w) h i

  select-all : ∀ {Γ} n c u v → NoOverflow Γ n u → NoOverflow Γ n v →
    ∀ i → Equivalent Γ (pinAt i (B.select n c u v)) (B.mux c (pinAt i u) (pinAt i v))
  select-all zero c u v p q i rewrite empty-at i = reverse (chain {b = B.mux c low low}
    (muxArgs c (p i) (q i)) (mux0 c))
  select-all (suc n) c u v p q zero = ident _
  select-all (suc n) c u v p q (suc i) = select-all n c (C.tail u) (C.tail v) p q i

-- Change both storage widths in one bank of multiplexers. The only
-- hypotheses beyond equivalences of incoming words certify omitted bits.
select-width : ∀ {Γ} n m c u v u' v' → NoOverflow Γ n u → NoOverflow Γ n v →
  NoOverflow Γ m u' → NoOverflow Γ m v' → WordEq Γ u u' → WordEq Γ v v' →
  WordEq Γ (B.select n c u v) (B.select m c u' v')
select-width n m c u v u' v' hu hv hu' hv' eu ev i =
  chain {b = B.mux c (pinAt i u) (pinAt i v)} (select-all n c u v hu hv i)
    (chain {b = B.mux c (pinAt i u') (pinAt i v')} (muxArgs c (eu i) (ev i)) (reverse (select-all m c u' v' hu' hv' i)))

import PVLibraryBounds as Bounds
module BW = Bounds.Width Sh.operations

-- Local certificates for a step. Congruence is needed only on its
-- register argument; both calls get exactly the same prefix and parameters.
-- The two omitted-bit proofs may depend on these concrete registers.
record StepCertificate (Γ : Ctx) (b c : Nat) (f : B.Step) : Set where
  field congruent : ∀ u r s → WordEq Γ r s → WordEq Γ (f u r) (f u s)
        bounded-left : ∀ u r → NoOverflow Γ b r → NoOverflow Γ b (f u r)
        bounded-right : ∀ u s → NoOverflow Γ c s → NoOverflow Γ c (f u s)

-- Induction on the number of input bits: there is no truth-table search
-- here. This statement bounds neither arbitrary supplied certificate
-- generators nor the unshared tree size of the assembled derivation.
change-clock : ∀ {Γ} b c e o base → NoOverflow Γ b base → NoOverflow Γ c base →
  StepCertificate Γ b c e → StepCertificate Γ b c o → ∀ w →
  WordEq Γ (B.loop b e o base w) (B.loop c e o base w)
change-clock b c e o base pb pc se so [] i = chain {b = pinAt i base} (fit-all b base pb i) (reverse (fit-all c base pc i))
change-clock {Γ} b c e o base pb pc se so (x ∷ xs) =
  select-width b c (active (x ∷ xs)) iu r iv s iuBound rBound ivBound sBound inner parent
  where
  r = B.loop b e o base xs
  s = B.loop c e o base xs
  rBound = exact-fits {Γ} b r (BW.loop-size b e o base xs)
  sBound = exact-fits {Γ} c s (BW.loop-size c e o base xs)
  parent = change-clock b c e o base pb pc se so xs
  iu = B.select b x (o xs r) (e xs r)
  iv = B.select c x (o xs s) (e xs s)
  iuBound = exact-fits {Γ} b iu (BW.select-size b x (o xs r) (e xs r))
  ivBound = exact-fits {Γ} c iv (BW.select-size c x (o xs s) (e xs s))
  inner = select-width b c x (o xs r) (e xs r) (o xs s) (e xs s)
    (StepCertificate.bounded-left so xs r rBound) (StepCertificate.bounded-left se xs r rBound)
    (StepCertificate.bounded-right so xs s sBound) (StepCertificate.bounded-right se xs s sBound)
    (StepCertificate.congruent so xs r s parent) (StepCertificate.congruent se xs r s parent)

private
  number : ∀ {n} → Ix n → Nat
  number vz = zero
  number (vs j) = suc (number j)
  pins : ∀ {n} (j : Ix n) w → pinAt (number j) w ≡ entry j w
  pins vz w = refl
  pins (vs j) w = pins j (C.tail w)
  observe : ∀ {Γ n u v} (i : Ix n) → WordEq Γ u v → Equivalent Γ (entry i u) (entry i v)
  observe {u = u} {v} i eq rewrite A.sym (pins i u) | A.sym (pins i v) = eq (number i)

-- Full independently compiled parent, using local EF certificates instead
-- of exhaustive valuation splitting. The raw branch value only contributes
-- its low b pins; the high-pin certificates are exactly the additional
-- proof data required to remove a clock truncation.
module FreshParent {k} (clock : Q.Poly) (g : Code k) (e o₁ : Code (suc (suc k)))
                   (xs : Vec (List Bit) k) (u : List Bit) where
  code = recN clock g e o₁
  base = B.compile g xs
  evenStep oddStep : B.Step
  evenStep = λ v r → B.compile e (v ∷ᵥ r ∷ᵥ xs)
  oddStep = λ v r → B.compile o₁ (v ∷ᵥ r ∷ᵥ xs)
  b = Q.value clock (width ((low ∷ u) ∷ᵥ xs))
  c = Q.value clock (width (u ∷ᵥ xs))
  local-parent = B.loop b evenStep oddStep base u
  fresh-parent = B.compile code (u ∷ᵥ xs)

  module Certificates {Γ} (pb : NoOverflow Γ b base) (pc : NoOverflow Γ c base)
                       (ev : StepCertificate Γ b c evenStep) (od : StepCertificate Γ b c oddStep) where
    agree : WordEq Γ local-parent fresh-parent
    agree = change-clock b c evenStep oddStep base pb pc ev od u
    odd : (i : Ix b) → Equivalent Γ
      (entry i (B.compile code ((C.BitOps.o Sh.operations ∷ u) ∷ᵥ xs))) (entry i (oddStep u fresh-parent))
    odd i = chain {b = entry i (oddStep u local-parent)} (odd-equation clock g e o₁ xs u i)
      (observe {u = oddStep u local-parent} {v = oddStep u fresh-parent} i (StepCertificate.congruent od u local-parent fresh-parent agree))
    even : Der Γ (active u) → (i : Ix b) → Equivalent Γ
      (entry i (B.compile code ((low ∷ u) ∷ᵥ xs))) (entry i (evenStep u fresh-parent))
    even h i = chain {b = entry i (evenStep u local-parent)} (even-equation clock g e o₁ xs u h i)
      (observe {u = evenStep u local-parent} {v = evenStep u fresh-parent} i (StepCertificate.congruent ev u local-parent fresh-parent agree))

-- With a constant register clock, the parent agrees definitionally at
-- both call sites, and no externally supplied congruence/bound proof is
-- required for the low-bit defining equation.
constant-odd : ∀ {Γ k} b (g : Code k) e o₁ xs u (i : Ix b) →
  let c = recN (Q.K b) g e o₁ in Equivalent Γ
  (entry i (B.compile c ((C.BitOps.o Sh.operations ∷ u) ∷ᵥ xs)))
  (entry i (B.compile o₁ (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs)))
constant-odd b g e o₁ xs u i = odd-equation (Q.K b) g e o₁ xs u i

constant-even : ∀ {Γ k} b (g : Code k) e o₁ xs u → Der Γ (active u) → (i : Ix b) →
  let c = recN (Q.K b) g e o₁ in Equivalent Γ
  (entry i (B.compile c ((low ∷ u) ∷ᵥ xs))) (entry i (B.compile e (u ∷ᵥ B.compile c (u ∷ᵥ xs) ∷ᵥ xs)))
constant-even b g e o₁ xs u hi i = even-equation (Q.K b) g e o₁ xs u hi i

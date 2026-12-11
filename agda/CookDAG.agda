{-# OPTIONS --safe --without-K #-}
module CookDAG where

open import Cook
open import CookCorrect using (expression-correct)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)

data Empty : Set where
absurd : ∀ {A : Set} → Empty → A
absurd ()

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl refl = refl
sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

record Pair (A B : Set) : Set where
  constructor pair
  field one : A; two : B
open Pair

infix 5 _<_
data _<_ : Nat → Nat → Set where
  zero< : ∀ {n} → zero < suc n
  next : ∀ {i n} → i < n → suc i < suc n

grow : ∀ {i n} → i < n → i < suc n
grow zero< = zero<
grow (next p) = next (grow p)

last< : ∀ n → n < suc n
last< zero = zero<
last< (suc n) = next (last< n)

apart : ∀ {i n} → i < n → (i == n) ≡ false
apart zero< = refl
apart (next p) = apart p

sameN : ∀ n → (n == n) ≡ true
sameN zero = refl
sameN (suc n) = sameN n

nat-id : ∀ i j → (i == j) ≡ true → i ≡ j
nat-id zero zero p = refl
nat-id zero (suc j) ()
nat-id (suc i) zero ()
nat-id (suc i) (suc j) p = cong suc (nat-id i j p)

and-true : ∀ x y → andB x y ≡ true → Pair (x ≡ true) (y ≡ true)
and-true false _ ()
and-true true _ p = pair refl p

eqGate : ∀ g h → same g h ≡ true → g ≡ h
eqGate (constant false) (constant false) p = refl
eqGate (constant false) (constant true) ()
eqGate (constant false) (input u) ()
eqGate (constant false) (inv u) ()
eqGate (constant false) (andG u v) ()
eqGate (constant false) (orG u v) ()
eqGate (constant false) (xorG u v) ()
eqGate (constant true) (constant false) ()
eqGate (constant true) (constant true) p = refl
eqGate (constant true) (input u) ()
eqGate (constant true) (inv u) ()
eqGate (constant true) (andG u v) ()
eqGate (constant true) (orG u v) ()
eqGate (constant true) (xorG u v) ()
eqGate (input i) (constant false) ()
eqGate (input i) (constant true) ()
eqGate (input i) (input u) p rewrite nat-id i u p = refl
eqGate (input i) (inv u) ()
eqGate (input i) (andG u v) ()
eqGate (input i) (orG u v) ()
eqGate (input i) (xorG u v) ()
eqGate (inv i) (constant false) ()
eqGate (inv i) (constant true) ()
eqGate (inv i) (input u) ()
eqGate (inv i) (inv u) p rewrite nat-id i u p = refl
eqGate (inv i) (andG u v) ()
eqGate (inv i) (orG u v) ()
eqGate (inv i) (xorG u v) ()
eqGate (andG i j) (constant false) ()
eqGate (andG i j) (constant true) ()
eqGate (andG i j) (input u) ()
eqGate (andG i j) (inv u) ()
eqGate (andG i j) (andG u v) p with and-true (i == u) (j == v) p
... | pair a b rewrite nat-id i u a | nat-id j v b = refl
eqGate (andG i j) (orG u v) ()
eqGate (andG i j) (xorG u v) ()
eqGate (orG i j) (constant false) ()
eqGate (orG i j) (constant true) ()
eqGate (orG i j) (input u) ()
eqGate (orG i j) (inv u) ()
eqGate (orG i j) (andG u v) ()
eqGate (orG i j) (orG u v) p with and-true (i == u) (j == v) p
... | pair a b rewrite nat-id i u a | nat-id j v b = refl
eqGate (orG i j) (xorG u v) ()
eqGate (xorG i j) (constant false) ()
eqGate (xorG i j) (constant true) ()
eqGate (xorG i j) (input u) ()
eqGate (xorG i j) (inv u) ()
eqGate (xorG i j) (andG u v) ()
eqGate (xorG i j) (orG u v) ()
eqGate (xorG i j) (xorG u v) p with and-true (i == u) (j == v) p
... | pair a b rewrite nat-id i u a | nat-id j v b = refl

Scoped : Gate → Nat → Set
Scoped (constant b) n = ⊤
Scoped (input i) n = ⊤
Scoped (inv i) n = i < n
Scoped (andG i j) n = Pair (i < n) (j < n)
Scoped (orG i j) n = Pair (i < n) (j < n)
Scoped (xorG i j) n = Pair (i < n) (j < n)

scoped-grow : ∀ g {n} → Scoped g n → Scoped g (suc n)
scoped-grow (constant _) p = tt
scoped-grow (input _) p = tt
scoped-grow (inv _) p = grow p
scoped-grow (andG _ _) (pair p q) = pair (grow p) (grow q)
scoped-grow (orG _ _) (pair p q) = pair (grow p) (grow q)
scoped-grow (xorG _ _) (pair p q) = pair (grow p) (grow q)

data WF : List Gate → Set where
  empty : WF []
  push : ∀ {gs g} → WF gs → Scoped g (len gs) → WF (g ∷ gs)

data At (g : Gate) : Nat → List Gate → Set where
  atHead : ∀ {gs} → At g (len gs) (g ∷ gs)
  beyond : ∀ {h i gs} → At g i gs → At g i (h ∷ gs)

at-small : ∀ {g i gs} → At g i gs → i < len gs
at-small {gs = g ∷ gs} atHead = last< (len gs)
at-small (beyond p) = grow (at-small p)

at-scoped : ∀ {g i gs} → WF gs → At g i gs → Scoped g (len gs)
at-scoped {g} (push w s) atHead = scoped-grow g s
at-scoped {g} (push w s) (beyond a) = scoped-grow g (at-scoped w a)

discovered : ∀ g gs {i} → search g (len gs) gs ≡ found i → At g i gs
discovered g [] ()
discovered g (h ∷ gs) ev with same g h in test
... | true with eqGate g h test | ev
...   | refl | refl = atHead
discovered g (h ∷ gs) ev | false = beyond (discovered g gs ev)

gateVal : (Nat → Bool) → (Nat → Bool) → Gate → Bool
gateVal σ v (constant b) = b
gateVal σ v (input i) = σ i
gateVal σ v (inv i) = notB (v i)
gateVal σ v (andG i j) = andB (v i) (v j)
gateVal σ v (orG i j) = orB (v i) (v j)
gateVal σ v (xorG i j) = xorB (v i) (v j)

table : (Nat → Bool) → List Gate → Nat → Bool
table σ [] i = false
table σ (g ∷ gs) i with i == len gs
... | false = table σ gs i
... | true = gateVal σ (table σ gs) g

module Evaluation (σ : Nat → Bool) where
  v = table σ

  old : ∀ g gs {i} → i < len gs → v (g ∷ gs) i ≡ v gs i
  old g gs p rewrite apart p = refl

  new : ∀ g gs → v (g ∷ gs) (len gs) ≡ gateVal σ (v gs) g
  new g gs rewrite sameN (len gs) = refl

  stable : ∀ g h gs → Scoped g (len gs) →
    gateVal σ (v (h ∷ gs)) g ≡ gateVal σ (v gs) g
  stable (constant b) h gs p = refl
  stable (input i) h gs p = refl
  stable (inv i) h gs p rewrite old h gs p = refl
  stable (andG i j) h gs (pair p q) rewrite old h gs p | old h gs q = refl
  stable (orG i j) h gs (pair p q) rewrite old h gs p | old h gs q = refl
  stable (xorG i j) h gs (pair p q) rewrite old h gs p | old h gs q = refl

  replay : ∀ {g i gs} → WF gs → At g i gs → v gs i ≡ gateVal σ (v gs) g
  replay {g} {gs = .g ∷ gs} (push w s) atHead = trans (new g gs) (sym (stable g g gs s))
  replay {g} {gs = h ∷ gs} (push w s) (beyond a) =
    trans (old h gs (at-small a)) (trans (replay w a) (sym (stable g h gs (at-scoped w a))))

-- A heap extension neither changes the numbers nor changes the values of old wires.
data Ext (gs : List Gate) : List Gate → Set where
  stay : Ext gs gs
  more : ∀ {hs h} → Ext gs hs → Ext gs (h ∷ hs)

after : ∀ {gs hs ks} → Ext gs hs → Ext hs ks → Ext gs ks
after p stay = p
after p (more q) = more (after p q)

record Invariant (s : Store) : Set where
  constructor ok
  field numbered : count s ≡ len (newest s)
        scoped : WF (newest s)
open Invariant public

record Signal (σ : Nat → Bool) (s : Store) (i : Nat) (b : Bool) : Set where
  constructor signal
  field bound : i < len (newest s)
        value : table σ (newest s) i ≡ b
open Signal public

record Built (σ : Nat → Bool) (s : Store) (r : Result) (b : Bool) : Set where
  constructor built
  field extension : Ext (newest s) (newest (heap r))
        invariant : Invariant (heap r)
        pin : Signal σ (heap r) (wire r) b
open Built public

module Construction (σ : Nat → Bool) where
  open Evaluation σ
  lift-pin : ∀ {ss ts i b} → Ext ss ts → i < len ss → v ss i ≡ b →
             Pair (i < len ts) (v ts i ≡ b)
  lift-pin stay p q = pair p q
  lift-pin (more {hs} {h} ext) p q with lift-pin ext p q
  ... | pair small ev = pair (grow small) (trans (old h hs small) ev)

  snap : ∀ {s t i b} → Ext (newest s) (newest t) → Signal σ s i b → Signal σ t i b
  snap ext (signal p q) with lift-pin ext p q
  ... | pair m n = signal m n

  intern-ok : ∀ s g → Invariant s → Scoped g (len (newest s)) →
              Built σ s (intern s g) (gateVal σ (v (newest s)) g)
  intern-ok (store .(len gs) gs) g (ok refl w) sc with search g (len gs) gs in test
  ... | miss = built (more stay) (ok refl (push w sc)) (signal (last< (len gs)) (new g gs))
  ... | found k = built stay (ok refl w) (signal (at-small (discovered g gs test)) (replay w (discovered g gs test)))

  cast : ∀ {s r b c} → Built σ s r b → b ≡ c → Built σ s r c
  cast k refl = k

  prefix : ∀ {s t r b} → Ext (newest s) (newest t) → Built σ t r b → Built σ s r b
  prefix e (built q w p) = built (after e q) w p

  build-ok : ∀ a s → Invariant s → Built σ s (build a s) (truth σ a)
  build-ok (bit b) s w = intern-ok s (constant b) w tt
  build-ok (inp i) s w = intern-ok s (input i) w tt
  build-ok (nt a) s w with build a s | build-ok a s w
  ... | result t i | built ex wt (signal small p) =
    prefix {s = s} {t = t} ex (cast (intern-ok t (inv i) wt small) (cong notB p))
  build-ok (an a b) s w with build a s | build-ok a s w
  ... | result t i | built ex wt p with build b t | build-ok b t wt
  ...   | result u j | built ey wu q with snap {s = t} {t = u} ey p
  ...     | signal pi vi = prefix {s = s} {t = u} (after ex ey)
           (cast (intern-ok u (andG i j) wu (pair pi (bound q))) (combine vi (value q)))
    where
    combine : ∀ {a b c d} → a ≡ b → c ≡ d → andB a c ≡ andB b d
    combine refl refl = refl
  build-ok (orr a b) s w with build a s | build-ok a s w
  ... | result t i | built ex wt p with build b t | build-ok b t wt
  ...   | result u j | built ey wu q with snap {s = t} {t = u} ey p
  ...     | signal pi vi = prefix {s = s} {t = u} (after ex ey)
           (cast (intern-ok u (orG i j) wu (pair pi (bound q))) (combine vi (value q)))
    where
    combine : ∀ {a b c d} → a ≡ b → c ≡ d → orB a c ≡ orB b d
    combine refl refl = refl
  build-ok (xx a b) s w with build a s | build-ok a s w
  ... | result t i | built ex wt p with build b t | build-ok b t wt
  ...   | result u j | built ey wu q with snap {s = t} {t = u} ey p
  ...     | signal pi vi = prefix {s = s} {t = u} (after ex ey)
           (cast (intern-ok u (xorG i j) wu (pair pi (bound q))) (combine vi (value q)))
    where
    combine : ∀ {a b c d} → a ≡ b → c ≡ d → xorB a c ≡ xorB b d
    combine refl refl = refl

-- Reverse is used only to present gates in their evaluation order.
append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

reverse-inverse : ∀ {A : Set} (xs ys zs : List A) →
  revOn (revOn xs ys) zs ≡ revOn ys (append xs zs)
reverse-inverse [] ys zs = refl
reverse-inverse (x ∷ xs) ys zs = reverse-inverse xs (x ∷ ys) zs

append-nil : ∀ {A : Set} (xs : List A) → append xs [] ≡ xs
append-nil [] = refl
append-nil (x ∷ xs) = cong (x ∷_) (append-nil xs)

evaluate : (Nat → Bool) → Circuit → Bool
evaluate σ c = table σ (revOn (gates c) []) (output c)

freeze-correct : ∀ σ a → evaluate σ (freeze a) ≡ truth σ a
freeze-correct σ a with build a (store 0 []) | Construction.build-ok σ a (store 0 []) (ok refl empty)
... | result s i | built ext w p rewrite reverse-inverse (newest s) [] [] | append-nil (newest s) = value p

compile-correct : ∀ σ n f → evaluate σ (compile n f) ≡
  Interpret.form boolean f (map (truth σ) (map inp (indices 0 n)) ∷ [])
compile-correct σ n f = trans (freeze-correct σ (expression n f)) (expression-correct σ n f)

{-# OPTIONS --safe --without-K --erasure #-}
module ProofCook where

import Input as I
import Adapter as A
import ProofInput as P
import Cook as C
import CookShared as CS
import CookCache as Cache
import CookDAG as DAG
import ProofModel as M
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.String using (String; primShowNat)
open CS using () renaming (Bit to Expr; notF to eNot; orF to eOr; andF to eAnd; xorF to eXor)
open P using (_++_)

infixr 10 _⇒_
_⇒_ : Expr → Expr → Expr
p ⇒ q = eOr (eNot p) q

-- The finite Hilbert basis is closed under substitution of Boolean circuits.
-- Smart constructors perform the same constant simplifications as compilation.
data Ax : Expr → Set where
  k : ∀ p q → Ax (p ⇒ q ⇒ p)
  s : ∀ p q r → Ax ((p ⇒ q ⇒ r) ⇒ (p ⇒ q) ⇒ p ⇒ r)
  ident : ∀ p → Ax (p ⇒ p)
  dne : ∀ p → Ax (eNot (eNot p) ⇒ p)
  one : Ax (CS.fixedBit true)
  xor-self : ∀ p → Ax (eNot (eXor p p))
  and-intro : ∀ p q → Ax (p ⇒ q ⇒ eAnd p q)

data Proof : Expr → Set where
  ax : ∀ {p} → Ax p → Proof p
  mp : ∀ p q → Proof (p ⇒ q) → Proof p → Proof q

-- A bit-by-bit Frege derivation of equality reflexivity. The only arithmetic
-- certificate used here is obtained by iterating two fixed Boolean schemata.
word-refl : ∀ w → Proof (C.Word.eqW CS.operations w w)
word-refl [] = ax one
word-refl (a ∷ as) = mp tail both (mp head (tail ⇒ both) (ax (and-intro head tail)) (ax (xor-self a))) (word-refl as)
  where
  head = eNot (eXor a a)
  tail = C.Word.eqW CS.operations as as
  both = eAnd head tail

module AtWidth (n : Nat) where
  E : I.Form → Expr
  E a = C.Interpret.form CS.operations (A.cookFormula a) (C.map CS.variableBit (C.indices 0 n) ∷ [])

  rr : ∀ {Γ a} → P.Rule Γ a → (∀ {b} → P.At b Γ → Proof (E b)) → Proof (E a)
  rr (P.axK a b) prev = ax (k (E a) (E b))
  rr (P.axS a b c) prev = ax (s (E a) (E b) (E c))
  rr (P.identity a) prev = ax (ident (E a))
  rr (P.doubleNegation a) prev = ax (dne (E a))
  rr (P.reflexivity t) prev = word-refl (C.Interpret.term CS.operations (A.cookTerm t) (C.map CS.variableBit (C.indices 0 n) ∷ []))
  rr (P.apply {a} {b} f x) prev = mp (E a) (E b) (prev f) (prev x)

  line : ∀ {Γ a} → P.Derivation Γ → P.At a Γ → Proof (E a)
  line (P.extend d r) P.here = rr r (line d)
  line (P.extend d r) (P.there i) = line d i

compile : ∀ n {a Γ} → P.Derivation (a ∷ Γ) → Proof (C.Interpret.form CS.operations (A.cookFormula a) (C.map CS.variableBit (C.indices 0 n) ∷ []))
compile n d = AtWidth.line n d P.here

xor-diagonal : ∀ a → C.notB (C.xorB a a) ≡ true
xor-diagonal false = refl
xor-diagonal true = refl

and-taut : ∀ a b → (a M.⇒ b M.⇒ C.andB a b) ≡ true
and-taut false b = refl
and-taut true false = refl
and-taut true true = refl

-- The proof basis is object-language classical. Its soundness follows in
-- constructive Agda from the gate evaluation lemmas and a finite truth table.
module Sound (σ : Nat → Bool) where
  h = CS.read σ
  open CS.Sound σ using () renaming (not-ok to not-sound; or-ok to or-sound; and-ok to and-sound; xor-ok to xor-sound)

  @0 arrow : ∀ p q → h (p ⇒ q) ≡ (h p M.⇒ h q)
  arrow p q rewrite or-sound (eNot p) q | not-sound p = refl

  @0 basis : ∀ {p} → Ax p → h p ≡ true
  basis (k p q) rewrite arrow p (q ⇒ p) | arrow q p = M.k-valid (h p) (h q)
  basis (s p q r) rewrite arrow (p ⇒ q ⇒ r) ((p ⇒ q) ⇒ p ⇒ r) | arrow (p ⇒ q) (p ⇒ r)
                        | arrow p q | arrow p r | arrow p (q ⇒ r) | arrow q r = M.s-valid (h p) (h q) (h r)
  basis (ident p) rewrite arrow p p = M.id-valid (h p)
  basis (dne p) rewrite arrow (eNot (eNot p)) p | not-sound (eNot p) | not-sound p = M.dne-valid (h p)
  basis one = refl
  basis (xor-self p) rewrite not-sound (eXor p p) | xor-sound p p = xor-diagonal (h p)
  basis (and-intro p q) rewrite arrow p (q ⇒ eAnd p q) | arrow q (eAnd p q) | and-sound p q = and-taut (h p) (h q)

  @0 sound : ∀ {p} → Proof p → h p ≡ true
  sound (ax a) = basis a
  sound (mp p q f a) = M.mp-valid {h p} {h q} (transport (arrow p q) (sound f)) (sound a)
    where
    transport : ∀ {x y : Bool} → x ≡ y → x ≡ true → y ≡ true
    transport refl e = e

axName : ∀ {p} → Ax p → String
axName (k p q) = "K"
axName (s p q r) = "S"
axName (ident p) = "ID"
axName (dne p) = "DNE"
axName one = "TRUE"
axName (xor-self p) = "NOT-XOR-SELF"
axName (and-intro p q) = "AND-INTRO"

-- A single extension-variable namespace for every circuit in a certificate.
-- The operands carried by axiom instances are also interned, so a reader can
-- reconstruct even an instance whose output has been simplified to a constant.
params : ∀ {p} → Ax p → List Expr
params (k p q) = p ∷ q ∷ []
params (s p q r) = p ∷ q ∷ r ∷ []
params (ident p) = p ∷ []
params (dne p) = p ∷ []
params one = []
params (xor-self p) = p ∷ []
params (and-intro p q) = p ∷ q ∷ []

record Trace : Set where
  constructor trace
  field heap : Cache.Indexed
        last : Nat
        newest : List String
open Trace

record NodeList : Set where
  constructor nodes
  field heap' : Cache.Indexed
        args : List Nat

record Placed : Set where
  constructor placed
  field target : Cache.Indexed
        label : Nat
open Placed

placeNet : CS.Net → Cache.Indexed → Placed
placeNet a h with CS.transfer h (C.newest (CS.heapN a))
... | im = placed (CS.destination im) (CS.ren im (CS.pinN a))

place : Expr → Cache.Indexed → Placed
place a = placeNet (CS.unwrap a)

-- Every printed gate reference denotes the supplied circuit in the common heap.
@0 place-sound : ∀ σ a h → DAG.Invariant (Cache.raw h) →
  DAG.Signal σ (Cache.raw (target (place a h))) (label (place a h)) (CS.read σ a)
place-sound σ a h wf with CS.transfer h (C.newest (CS.heapN (CS.unwrap a))) |
  CS.Correct.transfer-ok σ h (C.newest (CS.heapN (CS.unwrap a))) wf (DAG.scoped (CS.good (CS.unwrap a)))
... | im | ok = DAG.signal (DAG.bound pin) (DAG.trans (DAG.value pin) (CS.Sound.unwrap-ok σ a))
  where
  pin = CS.Correct.meaning ok (CS.pinN (CS.unwrap a)) (CS.valid (CS.unwrap a))

intern-list : List Expr → Cache.Indexed → NodeList
intern-list [] h = nodes h []
intern-list (x ∷ xs) h with place x h
... | placed h' i with intern-list xs h'
...   | nodes h'' is = nodes h'' (i ∷ is)

wire-names : List Nat → String
wire-names [] = ""
wire-names (i ∷ is) = " " ++ C.ref i ++ wire-names is

put : Expr → String → List Expr → Trace → Trace
put p label arguments (trace h lineCount rows) with intern-list arguments h
... | nodes h' js with place p h'
...   | placed h'' i = trace h'' (suc lineCount)
  (("L" ++ primShowNat (suc lineCount) ++ "  " ++ C.ref i ++ "    " ++ label ++ wire-names js) ∷ rows)

mp-label : Nat → Nat → String
mp-label i j = "MP L" ++ primShowNat i ++ " L" ++ primShowNat j

write : ∀ {p} → Proof p → Trace → Trace
write {p} (ax a) t = put p (axName a) (params a) t
write (mp p q f a) t with write f t
... | t' with write a t'
...   | t'' = put q (mp-label (last t') (last t'')) [] t''

concat-lines : List String → String
concat-lines [] = ""
concat-lines (x ∷ xs) = x ++ "\n" ++ concat-lines xs

show-trace : Trace → String
show-trace (trace h lineCount rows) =
   "Circuit gates\n" ++ C.renderFrom 0 (C.revOn (C.newest (Cache.raw h)) [])
   ++ "\nCircuit Frege proof\n" ++ concat-lines (C.revOn rows [])
   ++ "Conclusion: L" ++ primShowNat lineCount

-- Each source line remembers a target line number. Later MP instructions
-- refer to these lines directly, even when one derivation is reused.
data Positions : List I.Form → Set where
  nil : Positions []
  cons : ∀ {a Γ} → Nat → Positions Γ → Positions (a ∷ Γ)

prior : ∀ {Γ a} → P.At a Γ → Positions Γ → Nat
prior P.here (cons i _) = i
prior (P.there j) (cons _ is) = prior j is

record Compilation (Γ : List I.Form) : Set where
  constructor compiled
  field program : Trace
        positions : Positions Γ

module Print (n : Nat) where
  open AtWidth n using (E)
  addRule : ∀ {Γ a} → P.Rule Γ a → Positions Γ → Trace → Trace
  addRule (P.axK a b) ps = write (ax (k (E a) (E b)))
  addRule (P.axS a b c) ps = write (ax (s (E a) (E b) (E c)))
  addRule (P.identity a) ps = write (ax (ident (E a)))
  addRule (P.doubleNegation a) ps = write (ax (dne (E a)))
  addRule (P.reflexivity t) ps = write (word-refl (C.Interpret.term CS.operations (A.cookTerm t) (C.map CS.variableBit (C.indices 0 n) ∷ [])))
  addRule {a = b} (P.apply f x) ps = put (E b) (mp-label (prior f ps) (prior x ps)) []

  lines : ∀ {Γ} → P.Derivation Γ → Compilation Γ
  lines P.empty = compiled (trace Cache.emptyIndex 0 []) nil
  lines (P.extend d r) with lines d
  ... | compiled t ps with addRule r ps t
  ... | t' = compiled t' (cons (last t') ps)

render : ∀ n {Γ} → P.Derivation Γ → String
render n d = show-trace (Compilation.program (Print.lines n d))

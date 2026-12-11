{-# OPTIONS --safe --erasure --without-K #-}
module CookShared where

-- A gate operand is an already materialised DAG. When two such operands meet,
-- import each gate of the second graph once, using numbered wires throughout.
-- Intermediate arithmetic words therefore retain common subcomputations.
open import Cook
open import CookCorrect using (Hom; module Lift; and-right₀; and-right₁; or-right₀; or-right₁; xor-right₀; xor-right₁)
import CookDAG as D
import CookCache as K
open K using (Indexed; raw)
open D using (Invariant; ok; _<_; WF; scoped; numbered; Ext; stay; after; Signal; signal; value; bound; Built; extension; invariant; pin; gateVal; evaluate; trans; sym)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt)

renameGate : (Nat → Nat) → Gate → Gate
renameGate r (constant b) = constant b
renameGate r (input i) = input i
renameGate r (inv i) = inv (r i)
renameGate r (andG i j) = andG (r i) (r j)
renameGate r (orG i j) = orG (r i) (r j)
renameGate r (xorG i j) = xorG (r i) (r j)

record Import : Set where
  constructor imported
  field destination : Indexed
        mapping : K.Table
        steps : Nat
open Import public

ren : Import → Nat → Nat
ren im = K.getWire (mapping im)

into : Import → Store
into im = raw (destination im)

transfer : Indexed → List Gate → Import
transfer base [] = imported base K.noEntries 0
transfer base (g ∷ gs) with transfer base gs
... | imported s r k with K.insert s (renameGate (K.getWire r) g)
...   | K.cached t w _ = imported t (K.putWire r k w) (suc k)

module Correct (σ : Nat → Bool) where
  module E = D.Evaluation σ
  module C = D.Construction σ
  v = D.table σ

  record ImportOK (base : Indexed) (source : List Gate) (im : Import) : Set where
    constructor correct
    field extends : Ext (newest (raw base)) (newest (into im))
          well : Invariant (into im)
          steps-ok : steps im ≡ len source
          meaning : ∀ i → i < len source →
                    Signal σ (into im) (ren im i) (v source i)
  open ImportOK public

  sc-ren : ∀ g {gs t r} → (∀ i → i < len gs → Signal σ t (r i) (v gs i)) →
    D.Scoped g (len gs) → D.Scoped (renameGate r g) (len (newest t))
  sc-ren (constant x) m p = tt
  sc-ren (input x) m p = tt
  sc-ren (inv x) m p = bound (m x p)
  sc-ren (andG x y) m (D.pair p q) = D.pair (bound (m x p)) (bound (m y q))
  sc-ren (orG x y) m (D.pair p q) = D.pair (bound (m x p)) (bound (m y q))
  sc-ren (xorG x y) m (D.pair p q) = D.pair (bound (m x p)) (bound (m y q))

  val-ren : ∀ g {gs t r} → (∀ i → i < len gs → Signal σ t (r i) (v gs i)) →
    D.Scoped g (len gs) → gateVal σ (v (newest t)) (renameGate r g) ≡ gateVal σ (v gs) g
  val-ren (constant x) m p = refl
  val-ren (input x) m p = refl
  val-ren (inv x) m p rewrite value (m x p) = refl
  val-ren (andG x y) m (D.pair p q) rewrite value (m x p) | value (m y q) = refl
  val-ren (orG x y) m (D.pair p q) rewrite value (m x p) | value (m y q) = refl
  val-ren (xorG x y) m (D.pair p q) rewrite value (m x p) | value (m y q) = refl

  data Last (n i : Nat) : Set where
    newestAt : i ≡ n → Last n i
    earlier : i < n → Last n i

  classify : ∀ n i → i < suc n → Last n i
  classify zero .0 D.zero< = newestAt refl
  classify zero .(suc _) (D.next ())
  classify (suc n) .0 D.zero< = earlier D.zero<
  classify (suc n) (suc i) (D.next p) with classify n i p
  ... | newestAt refl = newestAt refl
  ... | earlier low = earlier (D.next low)

  extend-signal : ∀ g gs r s t j →
    (∀ i → i < len gs → Signal σ s (K.getWire r i) (v gs i)) →
    Ext (newest s) (newest t) → Signal σ t j (gateVal σ (v gs) g) →
    ∀ i → i < len (g ∷ gs) → Signal σ t (K.getWire (K.putWire r (len gs) j) i) (v (g ∷ gs) i)
  extend-signal g gs r s t j old ex new i p with classify (len gs) i p
  ... | newestAt refl rewrite K.hit (K.path (len gs) (len gs)) r (len gs) j | D.sameN (len gs) = new
  ... | earlier small rewrite K.keep (K.path (len gs) (len gs)) (K.path i i) r (len gs) j i (D.apart small) | D.apart small = C.snap {s = s} {t = t} ex (old i small)

  castSignal : ∀ {s i b c} → Signal σ s i b → b ≡ c → Signal σ s i c
  castSignal p refl = p

  @0 transfer-ok : ∀ base gs → Invariant (raw base) → WF gs → ImportOK base gs (transfer base gs)
  transfer-ok base [] okBase D.empty = correct stay okBase refl (λ i ())
  transfer-ok base (g ∷ gs) okBase (D.push wf sc)
    with transfer base gs | transfer-ok base gs okBase wf
  ... | imported s r .(len gs) | correct ex ws refl m
    with K.insert s (renameGate (K.getWire r) g) in receipt
  ... | got with K.insert-ok σ s (renameGate (K.getWire r) g) ws (sc-ren g m sc) got
  ... | D.built ey wt sig = correct (after ex ey) wt refl
     (extend-signal g gs r (raw s) (raw (K.index got)) (K.keyId got) m ey (castSignal sig (val-ren g m sc)))

record Net : Set where
  constructor net
  field indexN : Indexed
        pinN : Nat
        @0 good : Invariant (raw indexN)
        @0 valid : pinN < len (newest (raw indexN))
open Net public

heapN : Net → Store
heapN a = raw (indexN a)

discharge : Net → Circuit
discharge a = circuit (revOn (newest (heapN a)) []) (pinN a)

netVal : (Nat → Bool) → Net → Bool
netVal σ a = D.table σ (newest (heapN a)) (pinN a)

discharge-correct : ∀ σ a → evaluate σ (discharge a) ≡ netVal σ a
discharge-correct σ a rewrite D.reverse-inverse (newest (heapN a)) [] [] | D.append-nil (newest (heapN a)) = refl

-- Structural bookkeeping does not depend on the Boolean input valuation.
@0 arbitrary : Nat → Bool
arbitrary _ = false

make : (s : Indexed) (g : Gate) → @0 Invariant (raw s) → @0 D.Scoped g (len (newest (raw s))) → Net
make s g w sc with K.insert s g
... | K.cached t i why = net t i (invariant cert) (bound (pin cert))
  where
  @0 cert = K.insert-ok arbitrary s g w sc (K.cached t i why)

@0 make-sound : ∀ σ s g w sc → netVal σ (make s g w sc) ≡ gateVal σ (D.table σ (newest (raw s))) g
make-sound σ s g w sc with K.insert s g
... | K.cached t i why = value (pin (K.insert-ok σ s g w sc (K.cached t i why)))

leaf : (g : Gate) → @0 D.Scoped g 0 → Net
leaf g p = make K.emptyIndex g (ok refl D.empty) p

unary : Net → Net
unary a = make (indexN a) (inv (pinN a)) (good a) (valid a)

data Binary : Set where meet join sum : Binary

op : Binary → Nat → Nat → Gate
op meet = andG
op join = orG
op sum = xorG

apply : Binary → Bool → Bool → Bool
apply meet = andB
apply join = orB
apply sum = xorB

supports : ∀ kind {i j n} → i < n → j < n → D.Scoped (op kind i j) n
supports meet p q = D.pair p q
supports join p q = D.pair p q
supports sum p q = D.pair p q

assemble : (k : Binary) (a b : Net) (im : Import) →
  @0 Correct.ImportOK arbitrary (indexN a) (newest (heapN b)) im → Net
assemble k a b im proof =
  make (destination im) (op k (pinN a) (ren im (pinN b))) (Correct.well proof)
       (supports k (bound l) (bound r))
  where
  @0 l = D.Construction.snap arbitrary {s = heapN a} {t = into im} (Correct.extends proof)
           (signal (valid a) refl)
  @0 r = Correct.meaning proof (pinN b) (valid b)

bin : Binary → Net → Net → Net
bin k a b = assemble k a b (transfer (indexN a) (newest (heapN b)))
  (Correct.transfer-ok arbitrary (indexN a) (newest (heapN b)) (good a) (scoped (good b)))

-- The algorithm exposes constants so zero-padding wires simplify immediately.
data Bit : Set where
  fixedBit : Bool → Bit
  dynamic : Net → Bit

unwrap : Bit → Net
unwrap (fixedBit b) = leaf (constant b) tt
unwrap (dynamic a) = a

read : (Nat → Bool) → Bit → Bool
read σ (fixedBit b) = b
read σ (dynamic a) = netVal σ a

notF : Bit → Bit
notF (fixedBit b) = fixedBit (notB b)
notF (dynamic a) = dynamic (unary a)

andF orF xorF : Bit → Bit → Bit
andF (fixedBit false) b = fixedBit false
andF (fixedBit true) b = b
andF (dynamic a) (fixedBit false) = fixedBit false
andF (dynamic a) (fixedBit true) = dynamic a
andF (dynamic a) (dynamic b) = dynamic (bin meet a b)
orF (fixedBit false) b = b
orF (fixedBit true) b = fixedBit true
orF (dynamic a) (fixedBit false) = dynamic a
orF (dynamic a) (fixedBit true) = fixedBit true
orF (dynamic a) (dynamic b) = dynamic (bin join a b)
xorF (fixedBit false) b = b
xorF (fixedBit true) b = notF b
xorF (dynamic a) (fixedBit false) = dynamic a
xorF (dynamic a) (fixedBit true) = dynamic (unary a)
xorF (dynamic a) (dynamic b) = dynamic (bin sum a b)

operations : BitOps Bit
operations = kit (fixedBit false) (fixedBit true) notF andF orF xorF

variableBit : Nat → Bit
variableBit i = dynamic (leaf (input i) tt)

compileShared : Nat → Formula → Circuit
compileShared n f = discharge (unwrap (Interpret.form operations f (map variableBit (indices 0 n) ∷ [])))

module Sound (σ : Nat → Bool) where
  module C = D.Construction σ
  val = netVal σ

  @0 unary-ok : ∀ a → val (unary a) ≡ notB (val a)
  unary-ok a = make-sound σ (indexN a) (inv (pinN a)) (good a) (valid a)

  op-value : ∀ k s i j → gateVal σ s (op k i j) ≡ apply k (s i) (s j)
  op-value meet _ _ _ = refl
  op-value join _ _ _ = refl
  op-value sum _ _ _ = refl

  @0 binary-ok : ∀ k a b → val (bin k a b) ≡ apply k (val a) (val b)
  binary-ok k a b =
    trans (make-sound σ (destination im) (op k (pinN a) (r (pinN b))) (Correct.well pr) (supports k (bound l) (bound h)))
      (trans (op-value k (D.table σ (newest t)) (pinN a) (r (pinN b))) (combine (value l) (value h)))
    where
    im = transfer (indexN a) (newest (heapN b))
    t = into im
    r = ren im
    pr = Correct.transfer-ok σ (indexN a) (newest (heapN b)) (good a) (scoped (good b))
    l = C.snap {s = heapN a} {t = t} (Correct.extends pr) (signal (valid a) refl)
    h = Correct.meaning pr (pinN b) (valid b)
    combine : ∀ {a b c d} → a ≡ b → c ≡ d → apply k a c ≡ apply k b d
    combine refl refl = refl

  @0 not-ok : ∀ a → read σ (notF a) ≡ notB (read σ a)
  not-ok (fixedBit b) = refl
  not-ok (dynamic a) = unary-ok a

  @0 and-ok : ∀ a b → read σ (andF a b) ≡ andB (read σ a) (read σ b)
  and-ok (fixedBit false) _ = refl
  and-ok (fixedBit true) _ = refl
  and-ok (dynamic a) (fixedBit false) = and-right₀ (val a)
  and-ok (dynamic a) (fixedBit true) = and-right₁ (val a)
  and-ok (dynamic a) (dynamic b) = binary-ok meet a b

  @0 or-ok : ∀ a b → read σ (orF a b) ≡ orB (read σ a) (read σ b)
  or-ok (fixedBit false) _ = refl
  or-ok (fixedBit true) _ = refl
  or-ok (dynamic a) (fixedBit false) = or-right₀ (val a)
  or-ok (dynamic a) (fixedBit true) = or-right₁ (val a)
  or-ok (dynamic a) (dynamic b) = binary-ok join a b

  @0 xor-ok : ∀ a b → read σ (xorF a b) ≡ xorB (read σ a) (read σ b)
  xor-ok (fixedBit false) _ = refl
  xor-ok (fixedBit true) b = not-ok b
  xor-ok (dynamic a) (fixedBit false) = xor-right₀ (val a)
  xor-ok (dynamic a) (fixedBit true) = trans (unary-ok a) (xor-right₁ (val a))
  xor-ok (dynamic a) (dynamic b) = binary-ok sum a b

  @0 sound : Hom operations boolean (read σ)
  sound = record { zz = refl; oo = refl; ii = not-ok; aa = and-ok; vv = or-ok; xx' = xor-ok }

  @0 unwrap-ok : ∀ a → val (unwrap a) ≡ read σ a
  unwrap-ok (fixedBit b) = make-sound σ K.emptyIndex (constant b) (ok refl D.empty) tt
  unwrap-ok (dynamic n) = refl

  @0 word-ok : ∀ ns → map (read σ) (map variableBit ns) ≡ map σ ns
  word-ok [] = refl
  word-ok (i ∷ is) = cong (σ i ∷_) (word-ok is)

  @0 compile-correct : ∀ n f → evaluate σ (compileShared n f) ≡
      Interpret.form boolean f (map σ (indices 0 n) ∷ [])
  compile-correct n f = trans (discharge-correct σ (unwrap a)) (trans (unwrap-ok a)
    (trans (Lift.forms operations boolean (read σ) sound f env)
           (cong (λ w → Interpret.form boolean f (w ∷ [])) (word-ok (indices 0 n)))))
    where
    env = map variableBit (indices 0 n) ∷ []
    a = Interpret.form operations f env

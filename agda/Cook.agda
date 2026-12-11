{-# OPTIONS --safe --without-K #-}
module Cook where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

cong : ∀ {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (a ∷ as) = f a ∷ map f as

revOn : ∀ {A : Set} → List A → List A → List A
revOn [] acc = acc
revOn (a ∷ as) acc = revOn as (a ∷ acc)

len : ∀ {A : Set} → List A → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)

len-map : ∀ {A B : Set} (f : A → B) (xs : List A) → len (map f xs) ≡ len xs
len-map f [] = refl
len-map f (x ∷ xs) = cong suc (len-map f xs)

get : ∀ {A : Set} → A → List A → Nat → A
get d [] n = d
get d (a ∷ as) zero = a
get d (a ∷ as) (suc n) = get d as n

notB : Bool → Bool
notB false = true
notB true = false

andB orB xorB : Bool → Bool → Bool
andB false y = false
andB true y = y
orB false y = y
orB true y = true
xorB false y = y
xorB true y = notB y

record BitOps (A : Set) : Set where
  constructor kit
  field z o : A
        invB : A → A
        both either parity : A → A → A
open BitOps

boolean : BitOps Bool
boolean = kit false true notB andB orB xorB

drop : ∀ {A : Set} → Nat → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

-- Little-endian, untruncated words. Empty and all-zero words both encode zero.
-- The static length of each operation is independent of the input bits.
module Word {A : Set} (ops : BitOps A) where
  addCarry : A → List A → List A → List A
  addCarry c [] [] = c ∷ []
  addCarry c [] (y ∷ ys) = parity ops c y ∷ addCarry (both ops c y) [] ys
  addCarry c (x ∷ xs) [] = parity ops x c ∷ addCarry (both ops x c) xs []
  addCarry c (x ∷ xs) (y ∷ ys) =
    let d = parity ops x y
    in parity ops d c ∷ addCarry (either ops (both ops x y) (both ops d c)) xs ys

  plusW : List A → List A → List A
  plusW = addCarry (z ops)

  mulW : List A → List A → List A
  mulW [] ys = []
  mulW (x ∷ xs) ys = plusW (map (both ops x) ys) (z ops ∷ mulW xs ys)

  any : List A → A
  any [] = z ops
  any (x ∷ xs) = either ops x (any xs)

  eqW : List A → List A → A
  eqW [] ys = invB ops (any ys)
  eqW (x ∷ xs) [] = invB ops (any (x ∷ xs))
  eqW (x ∷ xs) (y ∷ ys) = both ops (invB ops (parity ops x y)) (eqW xs ys)

  -- A subtraction borrow, propagated from least to most significant bit.
  borrow : A → List A → List A → A
  borrow b [] [] = b
  borrow b [] (y ∷ ys) = borrow (either ops y b) [] ys
  borrow b (x ∷ xs) [] = borrow (both ops (invB ops x) b) xs []
  borrow b (x ∷ xs) (y ∷ ys) =
    borrow (either ops (both ops (invB ops x) y)
                       (both ops (invB ops (parity ops x y)) b)) xs ys

  guard : Nat → List A → A
  guard zero xs = o ops
  guard (suc n) xs = any (drop n xs)

-- Compact constants, constructed by increment on canonical numeral bit strings.
-- This structurally recursive input conversion is executed only on concrete numerals.
bump : List Bool → List Bool
bump [] = true ∷ []
bump (false ∷ xs) = true ∷ xs
bump (true ∷ xs) = false ∷ bump xs

bits : Nat → List Bool
bits zero = []
bits (suc n) = bump (bits n)

tail : ∀ {A : Set} → List A → List A
tail [] = []
tail (x ∷ xs) = xs

data Term : Set where
  var lit : Nat → Term
  succ half dbl : Term → Term
  plus times : Term → Term → Term

data Formula : Set where
  bot top : Formula
  eq lt : Term → Term → Formula
  neg : Formula → Formula
  conj disj imp : Formula → Formula → Formula
  allLen exLen : Term → Formula → Formula

data Mode : Set where universal existential : Mode

module Interpret {A : Set} (ops : BitOps A) where
  open Word ops
  fromBit : Bool → A
  fromBit false = z ops
  fromBit true = o ops

  number : Nat → List A
  number n = map fromBit (bits n)

  term : Term → List (List A) → List A
  term (var i) env = get [] env i
  term (lit n) env = number n
  term (succ a) env = plusW (term a env) (o ops ∷ [])
  term (half a) env = tail (term a env)
  term (dbl a) env = z ops ∷ term a env
  term (plus a b) env = plusW (term a env) (term b env)
  term (times a b) env = mulW (term a env) (term b env)

  join : Mode → A → A → A
  join universal = both ops
  join existential = either ops

  neutral : Mode → A
  neutral universal = o ops
  neutral existential = z ops

  guarded : Mode → A → A → A
  guarded universal g a = either ops (invB ops g) a
  guarded existential g a = both ops g a

  -- Indices count down from the static maximum. Only indices <= the actual
  -- binary length contribute, even when the inputs contain leading zeroes.
  fold : Mode → Nat → List A → (Nat → A) → A
  fold m zero w f = guarded m (guard 0 w) (f 0)
  fold m (suc n) w f = join m (guarded m (guard (suc n) w) (f (suc n))) (fold m n w f)

  form : Formula → List (List A) → A
  form bot e = z ops
  form top e = o ops
  form (eq t u) e = eqW (term t e) (term u e)
  form (lt t u) e = borrow (z ops) (term t e) (term u e)
  form (neg a) e = invB ops (form a e)
  form (conj a b) e = both ops (form a e) (form b e)
  form (disj a b) e = either ops (form a e) (form b e)
  form (imp a b) e = either ops (invB ops (form a e)) (form b e)
  form (allLen t a) e = let w = term t e in fold universal (len w) w (λ i → form a (number i ∷ e))
  form (exLen t a) e = let w = term t e in fold existential (len w) w (λ i → form a (number i ∷ e))

data Expr : Set where
  bit : Bool → Expr
  inp : Nat → Expr
  nt : Expr → Expr
  an orr xx : Expr → Expr → Expr

-- Smart constructors fold constant wires without consulting input valuations.
data View : Expr → Set where
  fixed : (b : Bool) → View (bit b)
  other : ∀ {a} → View a

view : (a : Expr) → View a
view (bit b) = fixed b
view _ = other

eNot : Expr → Expr
eNot a with view a
... | fixed b = bit (notB b)
... | other = nt a

eAnd eOr eXor : Expr → Expr → Expr
eAnd a b with view a | view b
... | fixed false | _ = bit false
... | fixed true | _ = b
... | other | fixed false = bit false
... | other | fixed true = a
... | other | other = an a b
eOr a b with view a | view b
... | fixed false | _ = b
... | fixed true | _ = bit true
... | other | fixed false = a
... | other | fixed true = bit true
... | other | other = orr a b
eXor a b with view a | view b
... | fixed false | _ = b
... | fixed true | _ = eNot b
... | other | fixed false = a
... | other | fixed true = eNot a
... | other | other = xx a b

symbolic : BitOps Expr
symbolic = kit (bit false) (bit true) eNot eAnd eOr eXor

indices : Nat → Nat → List Nat
indices i zero = []
indices i (suc n) = i ∷ indices (suc i) n

expression : Nat → Formula → Expr
expression n a = Interpret.form symbolic a (map inp (indices 0 n) ∷ [])

truth : (Nat → Bool) → Expr → Bool
truth σ (bit b) = b
truth σ (inp i) = σ i
truth σ (nt a) = notB (truth σ a)
truth σ (an a b) = andB (truth σ a) (truth σ b)
truth σ (orr a b) = orB (truth σ a) (truth σ b)
truth σ (xx a b) = xorB (truth σ a) (truth σ b)

-- A numbered Boolean DAG. Gates may point only to already allocated nodes.
data Gate : Set where
  constant : Bool → Gate
  input : Nat → Gate
  inv : Nat → Gate
  andG orG xorG : Nat → Nat → Gate

samePair : Nat → Nat → Nat → Nat → Bool
samePair i j k l = andB (i == k) (j == l)

same : Gate → Gate → Bool
same (constant false) (constant false) = true
same (constant true) (constant true) = true
same (input i) (input k) = i == k
same (inv i) (inv k) = i == k
same (andG i j) (andG k l) = samePair i j k l
same (orG i j) (orG k l) = samePair i j k l
same (xorG i j) (xorG k l) = samePair i j k l
same _ _ = false

record Store : Set where
  constructor store
  field count : Nat
        newest : List Gate
open Store public

record Result : Set where
  constructor result
  field heap : Store
        wire : Nat
open Result public

record Circuit : Set where
  constructor circuit
  field gates : List Gate
        output : Nat
open Circuit public

data Hit : Set where miss : Hit; found : Nat → Hit

search : Gate → Nat → List Gate → Hit
search g (suc n) (h ∷ hs) with same g h
... | true = found n
... | false = search g n hs
search _ _ _ = miss

intern : Store → Gate → Result
intern s g with search g (count s) (newest s)
... | found k = result s k
... | miss = result (store (suc (count s)) (g ∷ newest s)) (count s)

build : Expr → Store → Result
build (bit b) s = intern s (constant b)
build (inp i) s = intern s (input i)
build (nt a) s with build a s
... | result s' i = intern s' (inv i)
build (an a b) s with build a s
... | result s' i with build b s'
...   | result s'' j = intern s'' (andG i j)
build (orr a b) s with build a s
... | result s' i with build b s'
...   | result s'' j = intern s'' (orG i j)
build (xx a b) s with build a s
... | result s' i with build b s'
...   | result s'' j = intern s'' (xorG i j)

freeze : Expr → Circuit
freeze e with build e (store 0 [])
... | result s i = circuit (revOn (newest s) []) i

compile : Nat → Formula → Circuit
compile n a = freeze (expression n a)

infixr 4 _++_
_++_ : String → String → String
_++_ = primStringAppend

ref : Nat → String
ref i = "g" ++ primShowNat i

renderGate : Gate → String
renderGate (constant false) = "0"
renderGate (constant true) = "1"
renderGate (input i) = "x[" ++ primShowNat i ++ "]"
renderGate (inv i) = "¬" ++ ref i
renderGate (andG i j) = ref i ++ " ∧ " ++ ref j
renderGate (orG i j) = ref i ++ " ∨ " ++ ref j
renderGate (xorG i j) = ref i ++ " ⊕ " ++ ref j

renderFrom : Nat → List Gate → String
renderFrom n [] = ""
renderFrom n (g ∷ gs) = ref n ++ " = " ++ renderGate g ++ "\n" ++ renderFrom (suc n) gs

render : Circuit → String
render c = renderFrom 0 (gates c) ++ "output = " ++ ref (output c)

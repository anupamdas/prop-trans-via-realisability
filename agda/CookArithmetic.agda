{-# OPTIONS --safe --without-K #-}
module CookArithmetic where

import Cook as C
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_; _==_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open C.Word C.boolean
import CookCorrect as CC

infix 4 _∙_
_∙_ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
refl ∙ q = q

sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

cong = C.cong

right-zero : ∀ x → x + 0 ≡ x
right-zero zero = refl
right-zero (suc x) = cong suc (right-zero x)

right-suc : ∀ x y → x + suc y ≡ suc (x + y)
right-suc zero y = refl
right-suc (suc x) y = cong suc (right-suc x y)

comm : ∀ x y → x + y ≡ y + x
comm zero y = sym (right-zero y)
comm (suc x) y = cong suc (comm x y) ∙ sym (right-suc y x)

assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
assoc zero y z = refl
assoc (suc x) y z = cong suc (assoc x y z)

double : Nat → Nat
double zero = 0
double (suc n) = suc (suc (double n))

double-plus : ∀ m n → double (m + n) ≡ double m + double n
double-plus zero n = refl
double-plus (suc m) n = cong suc (cong suc (double-plus m n))

twice : ∀ n → n + n ≡ double n
twice zero = refl
twice (suc n) rewrite right-suc n n | twice n = refl

digit : Bool → Nat
digit false = 0
digit true = 1

value : List Bool → Nat
value [] = 0
value (b ∷ w) = digit b + double (value w)

bump-value : ∀ w → value (C.bump w) ≡ suc (value w)
bump-value [] = refl
bump-value (false ∷ xs) = refl
bump-value (true ∷ xs) rewrite bump-value xs = refl

bits-value : ∀ n → value (C.bits n) ≡ n
bits-value zero = refl
bits-value (suc n) rewrite bump-value (C.bits n) | bits-value n = refl

carry : Bool → Bool → Bool → Bool
carry c x y = C.orB (C.andB x y) (C.andB (C.xorB x y) c)

-- The full-adder identity, general in the two high-order tails.
column : ∀ c x y m n →
  digit (C.xorB (C.xorB x y) c) + double (digit (carry c x y) + (m + n))
  ≡ digit c + ((digit x + double m) + (digit y + double n))
column false false false m n = double-plus m n
column false false true m n rewrite double-plus m n | right-suc (double m) (double n) = refl
column false true false m n rewrite double-plus m n = refl
column false true true m n rewrite double-plus m n | right-suc (double m) (double n) = refl
column true false false m n rewrite double-plus m n = refl
column true false true m n rewrite double-plus m n | right-suc (double m) (double n) = refl
column true true false m n rewrite double-plus m n = refl
column true true true m n rewrite double-plus m n | right-suc (double m) (double n) = refl

left-col : ∀ c y n → digit (C.xorB c y) + double (digit (C.andB c y) + n) ≡ digit c + (digit y + double n)
left-col false false n = refl
left-col false true n = refl
left-col true false n = refl
left-col true true n = refl

right-col : ∀ c x n → digit (C.xorB x c) + double (digit (C.andB x c) + n) ≡ digit c + (digit x + double n)
right-col false false n = refl
right-col false true n = refl
right-col true false n = refl
right-col true true n = refl

plus-correct : ∀ c xs ys → value (addCarry c xs ys) ≡ digit c + (value xs + value ys)
plus-correct false [] [] = refl
plus-correct true [] [] = refl
plus-correct c [] (y ∷ ys) rewrite plus-correct (C.andB c y) [] ys = left-col c y (value ys)
plus-correct c (x ∷ xs) [] rewrite plus-correct (C.andB x c) xs [] | right-zero (value xs) | right-zero (digit x + double (value xs)) = right-col c x (value xs)
plus-correct c (x ∷ xs) (y ∷ ys) rewrite plus-correct (carry c x y) xs ys = column c x y (value xs) (value ys)

add-value : ∀ xs ys → value (plusW xs ys) ≡ value xs + value ys
add-value = plus-correct false

mask-false : ∀ ys → value (C.map (C.andB false) ys) ≡ 0
mask-false [] = refl
mask-false (y ∷ ys) rewrite mask-false ys = refl

mask-true : ∀ ys → value (C.map (C.andB true) ys) ≡ value ys
mask-true [] = refl
mask-true (y ∷ ys) rewrite mask-true ys = refl

-- Swapping the two middle terms is the induction step for distributivity.
shuffle : ∀ a b c → a + (b + c) ≡ b + (a + c)
shuffle a b c = (sym (assoc a b c) ∙ cong (λ t → t + c) (comm a b)) ∙ assoc b a c

distrib : ∀ a b c → (a + b) * c ≡ (a * c) + (b * c)
distrib zero b c = refl
distrib (suc a) b c rewrite distrib a b c = sym (assoc c (a * c) (b * c))

double-times : ∀ a b → double (a * b) ≡ double a * b
double-times a b rewrite sym (twice (a * b)) | sym (twice a) = sym (distrib a a b)

mul-value : ∀ xs ys → value (mulW xs ys) ≡ value xs * value ys
mul-value [] ys = refl
mul-value (false ∷ xs) ys rewrite add-value (C.map (C.andB false) ys) (false ∷ mulW xs ys) | mask-false ys
                                 | mul-value xs ys | double-times (value xs) (value ys) = refl
mul-value (true ∷ xs) ys rewrite add-value (C.map (C.andB true) ys) (false ∷ mulW xs ys) | mask-true ys
                                | mul-value xs ys | double-times (value xs) (value ys) = refl

digit-shift : ∀ x m → digit x + double (suc m) ≡ suc (suc (digit x + double m))
digit-shift false m = refl
digit-shift true m = refl

-- In a tie the incoming borrow decides. Processing a low-order bit pair
-- replaces this tie-breaker before continuing to the two high-order parts.
lessCarry : Bool → Nat → Nat → Bool
lessCarry b zero zero = b
lessCarry b zero (suc n) = true
lessCarry b (suc m) zero = false
lessCarry b (suc m) (suc n) = lessCarry b m n

low : Bool → Bool → Bool → Bool
low b x y = C.orB (C.andB (C.notB x) y) (C.andB (C.notB (C.xorB x y)) b)

order-column : ∀ b x y m n →
  lessCarry b (digit x + double m) (digit y + double n) ≡ lessCarry (low b x y) m n
order-column b false false zero zero = refl
order-column b false false zero (suc n) = refl
order-column b false false (suc m) zero = refl
order-column b false true zero zero = refl
order-column b false true zero (suc n) = refl
order-column b false true (suc m) zero = refl
order-column b true false zero zero = refl
order-column b true false zero (suc n) = refl
order-column b true false (suc m) zero = refl
order-column b true true zero zero = refl
order-column b true true zero (suc n) = refl
order-column b true true (suc m) zero = refl
order-column b x y (suc m) (suc n) rewrite digit-shift x m | digit-shift y n = order-column b x y m n

borrow-value : ∀ b xs ys → borrow b xs ys ≡ lessCarry b (value xs) (value ys)
borrow-value b [] [] = refl
borrow-value b [] (false ∷ ys) = borrow-value b [] ys ∙ sym (order-column b false false 0 (value ys))
borrow-value b [] (true ∷ ys) = borrow-value true [] ys ∙ sym (order-column b false true 0 (value ys))
borrow-value b (false ∷ xs) [] = borrow-value b xs [] ∙ sym (order-column b false false (value xs) 0)
borrow-value b (true ∷ xs) [] = borrow-value false xs [] ∙ sym (order-column b true false (value xs) 0)
borrow-value b (x ∷ xs) (y ∷ ys) =
  borrow-value (low b x y) xs ys ∙ sym (order-column b x y (value xs) (value ys))

lessNat : ∀ m n → lessCarry false m n ≡ (m < n)
lessNat zero zero = refl
lessNat zero (suc n) = refl
lessNat (suc m) zero = refl
lessNat (suc m) (suc n) = lessNat m n

lt-value : ∀ xs ys → borrow false xs ys ≡ (value xs < value ys)
lt-value xs ys = borrow-value false xs ys ∙ lessNat (value xs) (value ys)

nonzero : Nat → Bool
nonzero zero = false
nonzero (suc n) = true

positive-double : ∀ n → nonzero (double n) ≡ nonzero n
positive-double zero = refl
positive-double (suc n) = refl

any-value : ∀ xs → any xs ≡ nonzero (value xs)
any-value [] = refl
any-value (true ∷ xs) = refl
any-value (false ∷ xs) = any-value xs ∙ sym (positive-double (value xs))

zero-left : ∀ n → C.notB (nonzero n) ≡ (0 == n)
zero-left zero = refl
zero-left (suc _) = refl

zero-right : ∀ n → C.notB (nonzero n) ≡ (n == 0)
zero-right zero = refl
zero-right (suc _) = refl

equality-column : ∀ x y m n → ((digit x + double m) == (digit y + double n))
  ≡ C.andB (C.notB (C.xorB x y)) (m == n)
equality-column false false zero zero = refl
equality-column false false zero (suc n) = refl
equality-column false false (suc m) zero = refl
equality-column false true zero zero = refl
equality-column false true zero (suc n) = refl
equality-column false true (suc m) zero = refl
equality-column true false zero zero = refl
equality-column true false zero (suc n) = refl
equality-column true false (suc m) zero = refl
equality-column true true zero zero = refl
equality-column true true zero (suc n) = refl
equality-column true true (suc m) zero = refl
equality-column x y (suc m) (suc n) rewrite digit-shift x m | digit-shift y n = equality-column x y m n

eq-value : ∀ xs ys → eqW xs ys ≡ (value xs == value ys)
eq-value [] ys = cong C.notB (any-value ys) ∙ zero-left (value ys)
eq-value (x ∷ xs) [] = cong C.notB (any-value (x ∷ xs)) ∙ zero-right (value (x ∷ xs))
eq-value (x ∷ xs) (y ∷ ys) rewrite eq-value xs ys = sym (equality-column x y (value xs) (value ys))

halfNat : Nat → Nat
halfNat zero = zero
halfNat (suc zero) = zero
halfNat (suc (suc n)) = suc (halfNat n)

half-double : ∀ b n → halfNat (digit b + double n) ≡ n
half-double false zero = refl
half-double true zero = refl
half-double false (suc n) = cong suc (half-double false n)
half-double true (suc n) = cong suc (half-double true n)

half-value : ∀ xs → value (C.tail xs) ≡ halfNat (value xs)
half-value [] = refl
half-value (x ∷ xs) = sym (half-double x (value xs))

termNat : C.Term → List Nat → Nat
termNat (C.var i) e = C.get 0 e i
termNat (C.lit n) e = n
termNat (C.succ t) e = suc (termNat t e)
termNat (C.half t) e = halfNat (termNat t e)
termNat (C.dbl t) e = double (termNat t e)
termNat (C.plus t u) e = termNat t e + termNat u e
termNat (C.times t u) e = termNat t e * termNat u e

get-value : ∀ i e → value (C.get [] e i) ≡ C.get 0 (C.map value e) i
get-value i [] = refl
get-value zero (w ∷ e) = refl
get-value (suc i) (w ∷ e) = get-value i e

module Bits = C.Interpret C.boolean

from-id : ∀ w → C.map Bits.fromBit w ≡ w
from-id [] = refl
from-id (false ∷ w) rewrite from-id w = refl
from-id (true ∷ w) rewrite from-id w = refl

number-value : ∀ n → value (Bits.number n) ≡ n
number-value n rewrite from-id (C.bits n) = bits-value n

term-value : ∀ t e → value (Bits.term t e) ≡ termNat t (C.map value e)
term-value (C.var i) e = get-value i e
term-value (C.lit n) e = number-value n
term-value (C.succ t) e rewrite add-value (Bits.term t e) (true ∷ [])
                              | right-suc (value (Bits.term t e)) 0 | right-zero (value (Bits.term t e))
                              | term-value t e = refl
term-value (C.half t) e = half-value (Bits.term t e) ∙ cong halfNat (term-value t e)
term-value (C.dbl t) e = cong double (term-value t e)
term-value (C.plus t u) e rewrite add-value (Bits.term t e) (Bits.term u e) | term-value t e | term-value u e = refl
term-value (C.times t u) e rewrite mul-value (Bits.term t e) (Bits.term u e) | term-value t e | term-value u e = refl

{-# OPTIONS --safe --without-K #-}
module HilbertTrace where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primShowNat; primStringAppend)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Hilbert
import PW
open PW using (Prop; impP)

-- An intrinsically checked Hilbert *line* proof. Newest lines are stored
-- first. Both references in an MP are members of the preceding prefix.
data Reason (Γ prev : List Prop) : Prop → Set where
  hypothesis : ∀ {p} → p ∈ Γ → Reason Γ prev p
  instanceOf : ∀ {p} → Ax p → Reason Γ prev p
  application : ∀ {p q} → (p ⇒ q) ∈ prev → p ∈ prev → Reason Γ prev q

data Script (Γ : List Prop) : List Prop → Set where
  start : Script Γ []
  line : ∀ {prev p} → Script Γ prev → Reason Γ prev p → Script Γ (p ∷ prev)

record Extended (Γ prev : List Prop) (p : Prop) : Set where
  constructor end
  field
    {earlier} : List Prop
    script : Script Γ (p ∷ earlier)
    retained : prev ⊆ (p ∷ earlier)
open Extended

appendProof : ∀ {Γ prev p} → Script Γ prev → Γ ⊢ p → Extended Γ prev p
appendProof s (hyp h) = end (line s (hypothesis h)) there
appendProof s (ax a) = end (line s (instanceOf a)) there
appendProof s (mp f a) with appendProof s f
... | end sf old with appendProof sf a
...   | end sa later = end (line sa (application (later here) here)) (old then later then there)

serialise : ∀ {Γ p} → Γ ⊢ p → Extended Γ [] p
serialise = appendProof start

-- The converse interpretation makes the semantics of the two backwards
-- references explicit. No inference or formula validation is delegated.
replay : ∀ {Γ prev p} → Script Γ prev → p ∈ prev → Γ ⊢ p
replay (line s r) (there i) = replay s i
replay (line s (hypothesis h)) here = hyp h
replay (line s (instanceOf a)) here = ax a
replay (line s (application f a)) here = mp (replay s f) (replay s a)

infixr 5 _++_
_++_ = primStringAppend

axName : ∀ {p} → Ax p → String
axName K = "K"
axName S = "S"
axName DNE = "DNE"
axName truth = "truth"
axName nil-and = "empty conjunction"
axName cons-and = "conjunction introduction"
axName head-and = "conjunction projection"
axName tail-and = "conjunction tail"
axName ni = "negation introduction"
axName ne = "negation elimination"
axName ci = "and introduction"
axName ce = "and elimination"
axName oi = "or introduction"
axName oe = "or elimination"
axName (ei n j p) = "finite De Morgan"
axName (ee n j p) = "finite De Morgan (converse)"

offset : ∀ {A : Set} {a : A} {as} → a ∈ as → Nat
offset here = zero
offset (there i) = suc (offset i)

explain : ∀ {Γ prev p} → Nat → Reason Γ prev p → String
explain n (hypothesis i) = "hyp " ++ primShowNat (suc (offset i))
explain n (instanceOf a) = axName a
explain n (application f a) =
  "MP " ++ primShowNat (n - offset f) ++ ", " ++ primShowNat (n - offset a)

-- Walk the chronological prefix just once. A difference list postpones
-- string joining until the reverse traversal is complete.
record Printed : Set where
  constructor rows
  field count : Nat
        emit : String → String

listing : ∀ {Γ ps} → Script Γ ps → Printed
listing start = rows zero (λ s → s)
listing (line {p = p} s r) with listing s
... | rows n emit = rows (suc n) (λ tail →
  emit (primShowNat (suc n) ++ ". " ++ PW.render p ++ "   [" ++ explain n r ++ "]\n" ++ tail))

renderProof : ∀ {Γ p} → Γ ⊢ p → String
renderProof d = Printed.emit (listing (script (serialise d))) ""

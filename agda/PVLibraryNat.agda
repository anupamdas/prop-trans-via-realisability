{-# OPTIONS --safe --without-K #-}
module PVLibraryNat where

open import PVLibrary
import Cook as C
import CookArithmetic as A
import CookSharp as S
import PW as P
import PWSize as Q
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open A using (value; double; _∙_; sym; cong)
open P using (_≤_; z≤; s≤; ≤refl; ≤step; ≤trans)
module B = Build C.boolean

NFun : Nat → Set
NFun k = Vec Nat k → Nat

-- The length condition attaches to the function defined by recursion,
-- just as in Cobham's bounded recursion schema. It has no premise about
-- how the compiler evaluates its code.
ArgsFit : ∀ {k} → Vec Nat k → Nat → Set
ArgsFit ys n = ∀ i → S.bitLength (at i ys) ≤ n

record Equations {k} (p : Q.Poly) (g : NFun k) (e o : NFun (suc (suc k))) (f : NFun (suc k)) : Set where
  field base : ∀ ys → f (0 ∷ᵥ ys) ≡ g ys
        even : ∀ j ys → f (double (suc j) ∷ᵥ ys) ≡ e (suc j ∷ᵥ f (suc j ∷ᵥ ys) ∷ᵥ ys)
        odd : ∀ j ys → f (suc (double j) ∷ᵥ ys) ≡ o (j ∷ᵥ f (j ∷ᵥ ys) ∷ᵥ ys)
        bounded : ∀ u ys n → S.bitLength u ≤ n → ArgsFit ys n → S.bitLength (f (u ∷ᵥ ys)) ≤ Q.value p n

-- Independently specified numerical functions for all finite code shapes.
mutual
  data Defines : ∀ {k} → Code k → NFun k → Set₁ where
    Z : ∀ {k} → Defines {k} zeroF (λ _ → 0)
    V : ∀ {k} (j : Ix k) → Defines (proj j) (at j)
    S₀ : Defines bit0 (λ { (x ∷ᵥ nil) → double x })
    S₁ : Defines bit1 (λ { (x ∷ᵥ nil) → suc (double x) })
    Cmp : ∀ {k m f fs args g} → Defines {m} f g → DefinesArgs fs args → Defines {k} (comp f fs) (λ xs → g (args xs))
    Brn : ∀ {k p b l r g e o f} → Defines {k} b g → Defines l e → Defines r o → Equations p g e o f →
      Defines (recN p b l r) f
  data DefinesArgs {k} : ∀ {m} → Codes k m → (Vec Nat k → Vec Nat m) → Set₁ where
    Nil : DefinesArgs end (λ _ → nil)
    Cons : ∀ {m c f fs args} → Defines c f → DefinesArgs {k} {m} fs args →
      DefinesArgs (arg c fs) (λ xs → f xs ∷ᵥ args xs)

private
  lookup-nat : ∀ {k} (j : Ix k) xs → value (at j xs) ≡ at j (mapV value xs)
  lookup-nat vz (x ∷ᵥ xs) = refl
  lookup-nat (vs j) (x ∷ᵥ xs) = lookup-nat j xs

  bounded-word : ∀ w → S.bitLength (value w) ≤ C.len w
  bounded-word w rewrite sym (S.actual-value w) = S.storage-bound w

  bounded-args : ∀ {k} (xs : Vec (List Bool) k) → ArgsFit (mapV value xs) (width xs)
  bounded-args nil ()
  bounded-args (x ∷ᵥ xs) vz = ≤trans (bounded-word x) (P.max-left _ _)
  bounded-args (x ∷ᵥ xs) (vs i) = ≤trans (bounded-args xs i) (P.max-right _ _)

  pred≤ : ∀ {a b} → suc a ≤ suc b → a ≤ b
  pred≤ (s≤ h) = h

  empty-word : ∀ w → S.actual w ≤ 0 → value w ≡ 0
  empty-word [] p = refl
  empty-word (true ∷ w) ()
  empty-word (false ∷ w) p with S.actual w | empty-word w
  ... | zero | ih = cong double (ih z≤)
  ... | suc n | ih with p
  ...   | ()

  fit-zero : ∀ n → value (B.fit n []) ≡ 0
  fit-zero zero = refl
  fit-zero (suc n) rewrite fit-zero n = refl

  fit-value : ∀ n w → S.actual w ≤ n → value (B.fit n w) ≡ value w
  fit-value zero w q = sym (empty-word w q)
  fit-value (suc n) [] q = fit-zero (suc n)
  fit-value (suc n) (true ∷ w) (s≤ q) rewrite fit-value n w q = refl
  fit-value (suc n) (false ∷ w) q with S.actual w | fit-value n w
  ... | zero | ih = cong double (ih z≤)
  ... | suc v | ih = cong double (ih (pred≤ q))

  clipped : ∀ b u n → value u ≡ n → S.bitLength n ≤ b → value (B.fit b u) ≡ n
  clipped b u .(value u) refl h = fit-value b u (transfer (S.actual-value u) h)
    where
    transfer : ∀ {x y b} → x ≡ y → y ≤ b → x ≤ b
    transfer refl h = h

  mux-yes : ∀ x y → B.mux true x y ≡ x
  mux-yes true y = refl
  mux-yes false y = refl
  sel-yes : ∀ n x y → B.select n true x y ≡ B.fit n x
  sel-yes zero x y = refl
  sel-yes (suc n) x y rewrite mux-yes (head false x) (head false y) | sel-yes n (C.tail x) (C.tail y) = refl
  sel-no : ∀ n x y → B.select n false x y ≡ B.fit n y
  sel-no zero x y = refl
  sel-no (suc n) x y rewrite sel-no n (C.tail x) (C.tail y) = refl
  fit-fit : ∀ n x → B.fit n (B.fit n x) ≡ B.fit n x
  fit-fit zero x = refl
  fit-fit (suc n) x rewrite fit-fit n (C.tail x) = refl

  choose : Nat → Bool → Bool → List Bool → List Bool → List Bool → List Bool
  choose b false _    e o r = B.fit b r
  choose b true false e o r = B.fit b e
  choose b true true  e o r = B.fit b o

  choose-law : ∀ b active x e o r →
    B.select b active (B.select b x o e) r ≡ choose b active x e o r
  choose-law b false x e o r = sel-no b _ r
  choose-law b true true e o r rewrite sel-yes b (B.select b true o e) r | sel-yes b o e = fit-fit b o
  choose-law b true false e o r rewrite sel-yes b (B.select b false o e) r | sel-no b o e = fit-fit b e

  module Verify (b N : Nat) (E O : Nat → Nat → Nat) (F : Nat → Nat)
                (evn : ∀ j → F (double (suc j)) ≡ E (suc j) (F (suc j)))
                (odd : ∀ j → F (suc (double j)) ≡ O j (F j))
                (cap : ∀ w → C.len w ≤ N → S.bitLength (F (value w)) ≤ b) where
    choose-value : ∀ x m e o r → value e ≡ E m (F m) → value o ≡ O m (F m) → value r ≡ F m →
      let n = A.digit x Agda.Builtin.Nat.+ double m in S.bitLength (F n) ≤ b →
      value (choose b (A.nonzero n) x e o r) ≡ F n
    choose-value false zero e o r he ho hr hb = clipped b r _ hr hb
    choose-value false (suc j) e o r he ho hr hb = clipped b e _ (he ∙ sym (evn j)) hb
    choose-value true m e o r he ho hr hb = clipped b o _ (ho ∙ sym (odd m)) hb

    loop-value : (base : List Bool) (e o : B.Step) → value base ≡ F 0 →
      (∀ u r → value (e u r) ≡ E (value u) (value r)) →
      (∀ u r → value (o u r) ≡ O (value u) (value r)) →
      ∀ w → C.len w ≤ N → value (B.loop b e o base w) ≡ F (value w)
    loop-value base e o bg eg og [] h = clipped b base _ bg (cap [] h)
    loop-value base e o bg eg og (x ∷ w) h =
      (cong value (choose-law b (C.Word.any C.boolean (x ∷ w)) x (e w r) (o w r) r)
       ∙ cong (λ active → value (choose b active x (e w r) (o w r) r)) (A.any-value (x ∷ w))) ∙
       choose-value x (value w) (e w r) (o w r) r (eg w r ∙ cong (E (value w)) ih)
         (og w r ∙ cong (O (value w)) ih) ih (cap (x ∷ w) h)
      where
      r = B.loop b e o base w
      ih = loop-value base e o bg eg og w (≤trans (≤step ≤refl) h)

mutual
  represents : ∀ {k c f} → Defines {k} c f → ∀ xs → value (B.compile c xs) ≡ f (mapV value xs)
  represents Z xs = refl
  represents (V j) xs = lookup-nat j xs
  represents S₀ (x ∷ᵥ nil) = refl
  represents S₁ (x ∷ᵥ nil) = refl
  represents (Cmp {f = f} {fs} pr args) xs rewrite represents pr (B.arguments fs xs) | represents-args args xs = refl
  represents (Brn {p = clock} {b = base} {l = e} {r = o} {g} {E} {O} {F} pb pe po eq) (x ∷ᵥ xs) =
    Verify.loop-value (Q.value clock N) N (λ n r → E (n ∷ᵥ r ∷ᵥ ys)) (λ n r → O (n ∷ᵥ r ∷ᵥ ys))
      (λ n → F (n ∷ᵥ ys)) (λ j → Equations.even eq j ys) (λ j → Equations.odd eq j ys)
      cap (B.compile base xs) (λ u reg → B.compile e (u ∷ᵥ reg ∷ᵥ xs)) (λ u reg → B.compile o (u ∷ᵥ reg ∷ᵥ xs))
      (represents pb xs ∙ sym (Equations.base eq ys)) (λ u reg → represents pe (u ∷ᵥ reg ∷ᵥ xs))
      (λ u reg → represents po (u ∷ᵥ reg ∷ᵥ xs)) x (P.max-left _ _)
    where
    N = width (x ∷ᵥ xs)
    ys = mapV value xs
    cap : ∀ w → C.len w ≤ N → S.bitLength (F (value w ∷ᵥ ys)) ≤ Q.value clock N
    cap w h = Equations.bounded eq (value w) ys N (≤trans (bounded-word w) h)
      (λ i → ≤trans (bounded-args xs i) (P.max-right _ _))
  represents-args : ∀ {k m cs fs} → DefinesArgs {k} {m} cs fs → ∀ xs → mapV value (B.arguments cs xs) ≡ fs (mapV value xs)
  represents-args Nil xs = refl
  represents-args (Cons c cs) xs rewrite represents c xs | represents-args cs xs = refl

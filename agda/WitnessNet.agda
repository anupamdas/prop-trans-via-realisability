{-# OPTIONS --safe --without-K #-}
module WitnessNet where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Witness using (Fin; first; next; F; bot; letter; _⇒_; mux; Word; ε; _▸_; bit; at; Matrix; Der; Ctx; _·_)

cong : ∀ {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl
trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p
sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

-- A gate locally references only earlier wires. Pin declarations stand for
-- input letters or constants; all assignments for a prefix only rewire pins.
data Pin : Set where
  low high : Pin
  pin : Nat → Pin

pinF : Pin → F
pinF low = bot
pinF high = bot ⇒ bot
pinF (pin k) = letter k

data Gate (n : Nat) : Set where
  source : Pin → Gate n
  imp : Fin n → Fin n → Gate n
  cond : Fin n → Fin n → Fin n → Gate n

data Net (n b : Nat) : Set where
  out : (Fin b → Fin n) → Net n b
  put : Gate n → Net (suc n) b → Net n b

size : ∀ {n b} → Net n b → Nat
size (out o) = zero
size (put g p) = suc (size p)

Env : Nat → Set
Env n = Fin n → F

push : ∀ {n} → F → Env n → Env (suc n)
push a ρ first = a
push a ρ (next i) = ρ i

meaning : ∀ {n} → Gate n → Env n → F
meaning (source j) ρ = pinF j
meaning (imp i j) ρ = ρ i ⇒ ρ j
meaning (cond i j k) ρ = mux (ρ i) (ρ j) (ρ k)

run : ∀ {n b} → Net n b → Env n → Env b
run (out o) ρ i = ρ (o i)
run (put g p) ρ = run p (push (meaning g ρ) ρ)

up : ∀ {m n} → (Fin m → Fin n) → Fin (suc m) → Fin (suc n)
up f first = first
up f (next i) = next (f i)

moveGate : ∀ {m n} → (Fin m → Fin n) → Gate m → Gate n
moveGate f (source i) = source i
moveGate f (imp i j) = imp (f i) (f j)
moveGate f (cond i j k) = cond (f i) (f j) (f k)

move : ∀ {m n b} → (Fin m → Fin n) → Net m b → Net n b
move f (out o) = out (λ i → f (o i))
move f (put g p) = put (moveGate f g) (move (up f) p)

link : ∀ {n m b} → Net n m → Net m b → Net n b
link (out o) q = move o q
link (put g p) q = put g (link p q)

move-size : ∀ {m n b} f (p : Net m b) → size (move {n = n} f p) ≡ size p
move-size f (out o) = refl
move-size f (put g p) = cong suc (move-size (up f) p)

link-size : ∀ {n m b} (p : Net n m) (q : Net m b) →
            size (link p q) ≡ size p + size q
link-size (out o) q = move-size o q
link-size (put g p) q = cong suc (link-size p q)

moveGate-ok : ∀ {m n} (f : Fin m → Fin n) (g : Gate m) (e : Env n) (h : Env m) →
              (∀ i → e (f i) ≡ h i) → meaning (moveGate f g) e ≡ meaning g h
moveGate-ok f (source a) e h k = refl
moveGate-ok f (imp i j) e h k rewrite k i | k j = refl
moveGate-ok f (cond i j l) e h k rewrite k i | k j | k l = refl

move-ok : ∀ {m n b} (f : Fin m → Fin n) (p : Net m b) (e : Env n) (h : Env m) →
          (∀ i → e (f i) ≡ h i) → ∀ j → run (move f p) e j ≡ run p h j
move-ok f (out o) e h k j = k (o j)
move-ok f (put g p) e h k j = move-ok (up f) p _ _ agree j
  where
  agree : ∀ i → push (meaning (moveGate f g) e) e (up f i) ≡ push (meaning g h) h i
  agree first = moveGate-ok f g e h k
  agree (next i) = k i

link-ok : ∀ {n m b} (p : Net n m) (q : Net m b) (e : Env n) (j : Fin b) →
          run (link p q) e j ≡ run q (run p e) j
link-ok (out o) q e j = move-ok o q e _ (λ i → refl) j
link-ok (put g p) q e j = link-ok p q (push (meaning g e) e) j

Wiring = Nat → Pin

wireGate : ∀ {n} → Wiring → Gate n → Gate n
wireGate f (source (pin i)) = source (f i)
wireGate f (source low) = source low
wireGate f (source high) = source high
wireGate f (imp i j) = imp i j
wireGate f (cond i j k) = cond i j k

wire : ∀ {n b} → Wiring → Net n b → Net n b
wire f (out o) = out o
wire f (put g p) = put (wireGate f g) (wire f p)

wire-size : ∀ {n b} f (p : Net n b) → size (wire f p) ≡ size p
wire-size f (out o) = refl
wire-size f (put g p) = cong suc (wire-size f p)

-- Compile the whole register to ONE straight-line net. No previously
-- constructed register circuit is copied into any occurrence of its input.
unroll : ∀ {n b} → Net n b → Net b b → List Wiring → Net n b
unroll base step [] = base
unroll base step (f ∷ fs) = link (unroll base step fs) (wire f step)

len : ∀ {A : Set} → List A → Nat
len [] = 0
len (x ∷ xs) = suc (len xs)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)
+-zero : ∀ a → a + 0 ≡ a
+-zero zero = refl
+-zero (suc a) = cong suc (+-zero a)
+-suc : ∀ a b → a + suc b ≡ suc (a + b)
+-suc zero b = refl
+-suc (suc a) b = cong suc (+-suc a b)
+-comm : ∀ a b → a + b ≡ b + a
+-comm zero b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

unroll-size : ∀ {n b} (base : Net n b) (step : Net b b) (fs : List Wiring) →
              size (unroll base step fs) ≡ size base + len fs * size step
unroll-size base step [] = sym (+-zero _)
unroll-size base step (f ∷ fs) rewrite link-size (unroll base step fs) (wire f step)
  | unroll-size base step fs | wire-size f step | +-assoc (size base) (len fs * size step) (size step)
  | +-comm (len fs * size step) (size step) = refl

toWord : ∀ {b} → Env b → Word b
toWord {zero} ρ = ε
toWord {suc n} ρ = ρ first ▸ toWord (λ j → ρ (next j))

toWord-cong : ∀ {b} {ρ τ : Env b} → (∀ i → ρ i ≡ τ i) → toWord ρ ≡ toWord τ
toWord-cong {zero} e = refl
toWord-cong {suc b} {ρ} {τ} e rewrite e first | toWord-cong {b} {λ i → ρ (next i)} {λ i → τ (next i)} (λ i → e (next i)) = refl

-- A Frege-correct step on register inputs lifts to a Frege proof for the
-- actual compiled net. 'stepProof' supplies each specialised proof. The
-- argument is an input word, so a proof of the prior stage is used only by MP.
certify : ∀ {n b Γ} (base : Net n b) (step : Net b b) (e : Env n)
          (r : List Wiring → Matrix b) →
          Der Γ (at (r []) (toWord (run base e))) →
          (∀ f fs (u : Env b) → Der Γ
            (at (r fs) (toWord u) ⇒ at (r (f ∷ fs)) (toWord (run (wire f step) u)))) →
          (fs : List Wiring) → Der Γ (at (r fs) (toWord (run (unroll base step fs) e)))
certify base step e r p q [] = p
certify base step e r p q (f ∷ fs) rewrite toWord-cong (link-ok (unroll base step fs) (wire f step) e) =
  q f fs (run (unroll base step fs) e) · certify base step e r p q fs

{-# OPTIONS --safe --without-K #-}
module WitnessCompile where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Witness using (F; bot; letter; _⇒_; mux; Word; ε; _▸_; Fin; first; next; bit)
open import WitnessNet
open import WitnessTemplate using (sub; subWord)

-- A leaf names either a local register bit or a constant/input pin.
data Port (n : Nat) : Set where
  local : Fin n → Port n
  external : Pin → Port n

portMeaning : ∀ {n} → Env n → Port n → F
portMeaning ρ (local i) = ρ i
portMeaning ρ (external j) = pinF j

ports : ∀ {n} → (Nat → Port n) → Env n → Nat → F
ports a ρ i = portMeaning ρ (a i)

raise : ∀ {n} → Port n → Port (suc n)
raise (local j) = local (next j)
raise (external j) = external j

pop2 : ∀ {n} → Fin (suc n) → Fin (suc (suc (suc n)))
pop2 first = first
pop2 (next i) = next (next (next i))

pop3 : ∀ {n} → Fin (suc n) → Fin (suc (suc (suc (suc n))))
pop3 first = first
pop3 (next i) = next (next (next (next i)))

-- On exit the top wire stores the expression; all old wires are retained.
formulaNet : ∀ {n} → (Nat → Port n) → F → Net n (suc n)
formulaNet a bot = put (source low) (out (λ i → i))
formulaNet a (letter k) with a k
... | local j = out (pushFin j)
  where
  pushFin : ∀ {n} → Fin n → Fin (suc n) → Fin n
  pushFin j first = j
  pushFin j (next i) = i
... | external j = put (source j) (out (λ i → i))
formulaNet a (x ⇒ y) = link (formulaNet a x) (link (formulaNet (λ k → raise (a k)) y)
  (put (imp (next first) first) (out pop2)))
formulaNet a (mux h x y) =
  link (formulaNet a h) (link (formulaNet (λ k → raise (a k)) x)
    (link (formulaNet (λ k → raise (raise (a k))) y)
      (put (cond (next (next first)) (next first) first) (out pop3))))

-- Extensionality is proved for evaluations, without function extensionality.
run-cong : ∀ {n b} (p : Net n b) {ρ τ : Env n} →
           (∀ j → ρ j ≡ τ j) → ∀ i → run p ρ i ≡ run p τ i
run-cong (out o) e i = e (o i)
run-cong (put g p) {ρ} {τ} e = run-cong p more
  where
  gate-cong : ∀ {n} (g : Gate n) {ρ τ : Env n} →
              (∀ j → ρ j ≡ τ j) → meaning g ρ ≡ meaning g τ
  gate-cong (source i) e = refl
  gate-cong (imp i j) e rewrite e i | e j = refl
  gate-cong (cond i j k) e rewrite e i | e j | e k = refl
  more : ∀ j → push (meaning g ρ) ρ j ≡ push (meaning g τ) τ j
  more first = gate-cong g e
  more (next i) = e i

data Located {n : Nat} (ρ : Env n) (s : Nat → F) : Nat → Port n → Set where
  inPort : ∀ i j → ρ j ≡ s i → Located ρ s i (local j)
  onPin : ∀ i j → pinF j ≡ s i → Located ρ s i (external j)

raise-ok : ∀ {n} {ρ : Env n} {s i p} → (x : F) →
           Located ρ s i p → Located (push x ρ) s i (raise p)
raise-ok x (inPort i j e) = inPort i (next j) e
raise-ok x (onPin i j e) = onPin i j e

-- Composing a net with a continuation can substitute a pointwise-equal
-- environment; this avoids any axioms for equality of functions.
plug : ∀ {n b c} (p : Net n b) (q : Net b c) (ρ : Env n) (τ : Env b) →
       (∀ i → run p ρ i ≡ τ i) → ∀ j → run (link p q) ρ j ≡ run q τ j
plug p q ρ τ e j = trans (link-ok p q ρ j) (run-cong q e j)

formula-ok : ∀ {n} (a : Nat → Port n) (r : F) (ρ : Env n) (s : Nat → F) →
             (∀ k → Located ρ s k (a k)) →
             ∀ j → run (formulaNet a r) ρ j ≡ push (sub s r) ρ j
formula-ok a bot ρ s g j = refl
formula-ok a (letter k) ρ s g j with a k | g k | j
... | local i | inPort .k .i e | first = e
... | local i | inPort .k .i e | next j = refl
... | external i | onPin .k .i e | first = e
... | external i | onPin .k .i e | next j = refl
formula-ok a (x ⇒ y) ρ s g j =
  trans (plug (formulaNet a x) _ ρ _ (formula-ok a x ρ s g) j)
    (trans (plug (formulaNet _ y) _ _ _
                 (formula-ok _ y _ s (λ k → raise-ok (sub s x) (g k))) j)
           (end j))
  where
  end : ∀ j → push (sub s x ⇒ sub s y) (push (sub s y) (push (sub s x) ρ)) (pop2 j) ≡
              push (sub s x ⇒ sub s y) ρ j
  end first = refl
  end (next i) = refl
formula-ok a (mux h x y) ρ s g j =
  trans (plug (formulaNet a h) _ ρ _ (formula-ok a h ρ s g) j)
    (trans (plug (formulaNet _ x) _ _ _
                 (formula-ok _ x _ s (λ k → raise-ok (sub s h) (g k))) j)
      (trans (plug (formulaNet _ y) _ _ _
                   (formula-ok _ y _ s (λ k → raise-ok (sub s x) (raise-ok (sub s h) (g k)))) j)
             (end j)))
  where
  end : ∀ j → push (mux (sub s h) (sub s x) (sub s y))
                (push (sub s y) (push (sub s x) (push (sub s h) ρ))) (pop3 j) ≡
                push (mux (sub s h) (sub s x) (sub s y)) ρ j
  end first = refl
  end (next i) = refl

open import Agda.Builtin.Nat using (_+_)

after : ∀ {n} b → Fin (b + suc n)
after zero = first
after (suc b) = next (after b)

skip : ∀ {n} b → Fin (b + n) → Fin (b + suc n)
skip zero i = next i
skip (suc b) first = first
skip (suc b) (next i) = next (skip b i)

rotate : ∀ {n} b → Fin (suc (b + n)) → Fin (b + suc n)
rotate b first = after b
rotate b (next i) = skip b i

prefix : ∀ {n} b → Fin b → Fin (b + n)
prefix (suc b) first = first
prefix (suc b) (next i) = next (prefix b i)

-- Keep the original wires at the end of the result vector, so compiling
-- the remaining bits reuses the same input registers.
rememberWord : ∀ {n b} → (Nat → Port n) → Word b → Net n (b + n)
rememberWord a ε = out (λ i → i)
rememberWord {b = suc b} a (x ▸ xs) =
  link (formulaNet a x) (link (rememberWord (λ k → raise (a k)) xs) (out (rotate b)))

wordNet : ∀ {n b} → (Nat → Port n) → Word b → Net n b
wordNet {b = b} a w = link (rememberWord a w) (out (prefix b))

appendEnv : ∀ {n b} → Word b → Env n → Env (b + n)
appendEnv ε ρ = ρ
appendEnv (x ▸ xs) ρ = push x (appendEnv xs ρ)

after-ok : ∀ {n b} (xs : Word b) x (ρ : Env n) →
           appendEnv xs (push x ρ) (after b) ≡ x
after-ok ε x ρ = refl
after-ok (y ▸ ys) x ρ = after-ok ys x ρ

skip-ok : ∀ {n b} (xs : Word b) x (ρ : Env n) i →
          appendEnv xs (push x ρ) (skip b i) ≡ appendEnv xs ρ i
skip-ok ε x ρ i = refl
skip-ok (y ▸ ys) x ρ first = refl
skip-ok (y ▸ ys) x ρ (next i) = skip-ok ys x ρ i

rotate-ok : ∀ {n b} (xs : Word b) x (ρ : Env n) i →
            appendEnv xs (push x ρ) (rotate b i) ≡ appendEnv (x ▸ xs) ρ i
rotate-ok xs x ρ first = after-ok xs x ρ
rotate-ok xs x ρ (next i) = skip-ok xs x ρ i

prefix-ok : ∀ {n b} (w : Word b) (ρ : Env n) i →
            appendEnv w ρ (prefix b i) ≡ bit w i
prefix-ok (x ▸ xs) ρ first = refl
prefix-ok (x ▸ xs) ρ (next i) = prefix-ok xs ρ i

rememberWord-ok : ∀ {n b} (a : Nat → Port n) (w : Word b) (ρ : Env n) (s : Nat → F) →
                  (∀ k → Located ρ s k (a k)) →
                  ∀ j → run (rememberWord a w) ρ j ≡ appendEnv (subWord s w) ρ j
rememberWord-ok a ε ρ s g j = refl
rememberWord-ok a (x ▸ xs) ρ s g j =
  trans (plug (formulaNet a x) _ ρ _ (formula-ok a x ρ s g) j)
    (trans (plug (rememberWord _ xs) _ _ _
                 (rememberWord-ok _ xs _ s (λ k → raise-ok (sub s x) (g k))) j)
           (rotate-ok (subWord s xs) (sub s x) ρ j))

wordNet-ok : ∀ {n b} (a : Nat → Port n) (w : Word b) (ρ : Env n) (i : Fin b) →
             run (wordNet a w) ρ i ≡ bit (subWord (ports a ρ) w) i
wordNet-ok {b = b} a w ρ i =
  trans (plug (rememberWord a w) _ ρ _ (rememberWord-ok a w ρ (ports a ρ) eq) i)
        (prefix-ok (subWord (ports a ρ) w) ρ i)
  where
  eq : ∀ k → Located ρ (ports a ρ) k (a k)
  eq k with a k in ak
  ... | local i = inPort k i (sym (cong (portMeaning ρ) ak))
  ... | external j = onPin k j (sym (cong (portMeaning ρ) ak))

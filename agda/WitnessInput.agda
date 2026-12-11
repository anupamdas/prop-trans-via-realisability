{-# OPTIONS --safe --without-K #-}
module WitnessInput where

import Witness as W
import WitnessDemo as D
import WitnessReal as R
import WitnessCook as WC
import Cook as C
import Adapter as A
import Input as I
import ProofInput as P
open W using (F; Matrix; Word; Fin; _⇒_; _⇛_; Ctx; Tagged; bot; letter; _▸_; ordinary; apply; letLine)
open P using (Result; good; bad; _++_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.String using (String; primShowNat)

data Raw : Set where
  fals : Raw
  input witness : Nat → Raw
  arr : Raw → Raw → Raw

data Command : Set where
  tagLine certify : List Raw → Command
  K CASES : Raw → Raw → Command
  S : Raw → Raw → Raw → Command
  DNE ID : Raw → Command
  MP : Nat → Nat → Command

fin : ∀ n → Nat → Maybe (Fin n)
fin zero i = nothing
fin (suc n) zero = just W.first
fin (suc n) (suc i) with fin n i
... | just j = just (W.next j)
... | nothing = nothing

infixl 3 _>>=_
_>>=_ : ∀ {A B : Set} → Result A → (A → Result B) → Result B
bad msg >>= f = bad msg
good a >>= f = f a

parameter : Nat → Nat → Result F
parameter n i with i < n
... | true = good (letter i)
... | false = bad "input-bit index outside the selected width"

ground : Nat → Raw → Result F
ground n fals = good bot
ground n (input i) = parameter n i
ground n (witness _) = bad "witness bits may occur only in the matrix"
ground n (arr a b) = ground n a >>= λ u → ground n b >>= λ v → good (u ⇒ v)

matrix : ∀ n b → Raw → Result (Matrix b)
matrix n b fals = good (W.fixed bot)
matrix n b (input i) = parameter n i >>= λ p → good (W.fixed p)
matrix n b (witness i) with fin b i
... | just j = good (W.arg j)
... | nothing = bad "witness-bit index outside witnessBits"
matrix n b (arr a c) = matrix n b a >>= λ u → matrix n b c >>= λ v → good (u ⇛ v)

word : ∀ n b → List Raw → Result (Word b)
word n zero [] = good W.ε
word n (suc b) (v ∷ vs) = ground n v >>= λ p → word n b vs >>= λ w → good (p ▸ w)
word n _ _ = bad "tagged word length must equal witnessBits"

same3 : ∀ {A B C D : Set} (f : A → B → C → D) {x x' y y' z z'} →
  Maybe (x ≡ x') → Maybe (y ≡ y') → Maybe (z ≡ z') → Maybe (f x y z ≡ f x' y' z')
same3 f (just refl) (just refl) (just refl) = just refl
same3 f _ _ _ = nothing

sameF : ∀ (a b : F) → Maybe (a ≡ b)
sameF bot bot = just refl
sameF (letter i) (letter j) = I.one letter (I.sameNat i j)
sameF (a ⇒ b) (c ⇒ d) = I.two _⇒_ (sameF a c) (sameF b d)
sameF (W.mux h a b) (W.mux k c d) = same3 W.mux (sameF h k) (sameF a c) (sameF b d)
sameF _ _ = nothing

Entries : Ctx → Set
Entries Γ = List (Σ F Γ)

entry : ∀ {Γ} → Entries Γ → Nat → Result (Σ F Γ)
entry [] i = bad "invalid line reference"
entry (p ∷ ps) zero = good p
entry (p ∷ ps) (suc i) = entry ps i

get : ∀ {Γ} → Nat → Entries Γ → Nat → Result (Σ F Γ)
get k es i with P.position k i
... | nothing = bad "references must name earlier lines, starting at 1"
... | just j = entry es j

extendAll : ∀ {Γ a} → Entries Γ → Entries (W.Extend Γ a)
extendAll [] = []
extendAll ((q , h) ∷ es) = (q , W.old h) ∷ extendAll es

Line : ∀ {b} → Matrix b → Ctx → Set
Line r Γ = Σ F (Tagged r Γ)

applyEntries : ∀ {b} {r : Matrix b} {Γ} → Σ F Γ → Σ F Γ → Result (Line r Γ)
applyEntries (a ⇒ c , f) (a' , u) with sameF a a'
... | nothing = bad "modus ponens antecedents differ"
... | just refl = good (c , apply (ordinary f) (ordinary u))
applyEntries _ _ = bad "first reference must prove an implication"

-- Constant propagation constructs target Hilbert proofs. A symbolic leaf with
-- no proof in either direction remains undecided. This optional convenience
-- command therefore accepts only when it has actually built a derivation.
data Verdict (a : F) : Set where
  yes : W.Der W.Empty a → Verdict a
  no : W.Der W.Empty (W.neg a) → Verdict a
  unknown : Verdict a

from-bot : ∀ {a} → W.Der W.Empty (bot ⇒ a)
from-bot = W.ded (W.ax W.DN W.· W.ded (W.hyp (W.old W.here)))

decImp : ∀ a b → Verdict a → Verdict b → Verdict (a ⇒ b)
decImp a b _ (yes q) = yes (W.under q)
decImp a b (no p) _ = yes (W.compose p from-bot)
decImp a b (yes p) (no q) = no (W.ded (W.wk q W.· (W.hyp W.here W.· W.wk p)))
decImp a b _ _ with sameF a b
... | just refl = yes W.ident
... | nothing = unknown

decide : ∀ a → Verdict a
decide bot = no W.ident
decide (letter _) = unknown
decide (a ⇒ b) = decImp a b (decide a) (decide b)
decide (W.mux _ _ _) = unknown

certificate : ∀ {b Γ} (r : Matrix b) (w : Word b) → Result (Line r Γ)
certificate r w with decide (W.at r w)
... | yes p = good (_ , R.tagLines (λ ()) p)
... | no p = bad "the candidate's instantiated matrix is false"
... | unknown = bad "constant propagation could not prove this matrix instance; supply Hilbert lines instead"

step : ∀ {b Γ} (r : Matrix b) → Nat → Nat → Entries Γ → Command → Result (Line r Γ)
step {b} r n k es (tagLine xs) = word n b xs >>= λ w → good (_ , W.tag w)
step {b} r n k es (certify xs) = word n b xs >>= certificate r
step r n k es (ID a) = ground n a >>= λ p → good (p ⇒ p , R.tagLines (λ ()) (W.ident {Γ = W.Empty}))
step r n k es (K a b) = ground n a >>= λ p → ground n b >>= λ q → good (_ , W.schema (W.K {a = p} {q}))
step r n k es (S a b c) = ground n a >>= λ p → ground n b >>= λ q → ground n c >>= λ t →
  good (_ , W.schema (W.S {a = p} {q} {t}))
step r n k es (DNE a) = ground n a >>= λ p → good (_ , W.schema (W.DN {a = p}))
step r n k es (CASES a b) = ground n a >>= λ p → ground n b >>= λ q → good (_ , W.schema (W.cases {h = p} {q}))
step r n k es (MP i j) = get k es i >>= λ f → get k es j >>= λ p → applyEntries f p

-- Name a preceding line in the ordinary context, retaining sharing at MP.
-- Its tag payload is recorded once, regardless of how many times it is cited.
check : ∀ {b Γ} (r : Matrix b) → Nat → Nat → Entries Γ → List Command → Result (Tagged r Γ bot)
check r n k ((bot , p) ∷ es) [] = good (ordinary p)
check r n k _ [] = bad "the last line must derive falsum"
check r n k es (c ∷ cs) with step r n k es c
... | bad message = bad ("Line " ++ primShowNat (suc k) ++ ": " ++ message)
... | good (a , p) = check r n (suc k) ((a , W.here) ∷ extendAll es) cs >>= λ rest → good (letLine p rest)

describe : ∀ {b} (r : Matrix b) → Tagged r W.Empty bot → String
describe r p with W.extract r p
... | w , d with D.lineFor d (λ ()) (D.trace 0 0 [])
...   | tr =
  "Recorded candidate words (least significant bit first)\n" ++ D.showUses (W.uses p)
  ++ "\nExtracted selector\nW = [" ++ D.showWord w ++ "]\n"
  ++ "\nCertified matrix instance\n" ++ D.showF (W.at r w)
  ++ "\n\nFrege proof, " ++ primShowNat (D.Trace.lastLine tr) ++ " lines\n"
  ++ D.joinReverse (D.Trace.lines tr) ""
  ++ "Conclusion: line " ++ primShowNat (D.Trace.resultLine tr)

runMatrix : ∀ {b} → Nat → Matrix b → List Command → Result String
runMatrix n r cs = check r n 0 [] cs >>= λ p → good (describe r p)

run : Nat → Nat → Raw → List Command → Result String
run n b a cs = matrix n b a >>= λ r → runMatrix n r cs


-- The arithmetic matrix is read with y at index 0 and x at index 1.
-- WitnessCook.matrix-correct identifies this circuit instance with its
-- first-order arithmetic denotation for every valuation of the input wires.
runArithmetic : Nat → Nat → I.Form → List Command → Result String
runArithmetic n b f cs with A.allowed A.cook f
... | false = bad "arithmetic matrix uses a symbol outside Cook's language"
... | true = runMatrix n (WC.compileMatrix b (A.cookFormula f) (C.map letter (C.indices 0 n) ∷ [])) cs

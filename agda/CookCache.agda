{-# OPTIONS --safe --without-K --erasure #-}
module CookCache where

open import Cook
import CookDAG as D
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; div-helper; mod-helper)
open import Agda.Builtin.Unit using (⊤; tt)

data Path : Set where
  stop : Path
  left right : Path → Path

path : Nat → Nat → Path
path zero n = stop
path (suc f) zero = stop
path (suc f) (suc n) with mod-helper 0 1 n 1
... | zero = left (path f (div-helper 0 1 n 1))
... | suc _ = right (path f (div-helper 0 1 n 1))

pairKey : Nat → Nat → Nat
pairKey x y = (x + y) * (x + y) + x

code : Gate → Nat
code (constant false) = 0
code (constant true) = 1
code (input i) = 8 * i + 2
code (inv i) = 8 * i + 3
code (andG i j) = 8 * pairKey i j + 4
code (orG i j) = 8 * pairKey i j + 5
code (xorG i j) = 8 * pairKey i j + 6

key : Gate → Path
key g = path (code g) (code g)

data Entry : Set where
  absent : Entry
  present : Gate → Nat → Entry

data Trie : Set where
  blank : Trie
  branch : Entry → Trie → Trie → Trie

put : Path → Entry → Trie → Trie
put stop a blank = branch a blank blank
put stop a (branch b l r) = branch a l r
put (left p) a blank = branch absent (put p a blank) blank
put (left p) a (branch b l r) = branch b (put p a l) r
put (right p) a blank = branch absent blank (put p a blank)
put (right p) a (branch b l r) = branch b l (put p a r)

look : Path → Trie → Entry
look p blank = absent
look stop (branch a l r) = a
look (left p) (branch a l r) = look p l
look (right p) (branch a l r) = look p r

Located : List Gate → Entry → Set
Located gs absent = ⊤
Located gs (present g i) = D.At g i gs

data Valid (gs : List Gate) : Trie → Set where
  triv : Valid gs blank
  fork : ∀ {e l r} → Located gs e → Valid gs l → Valid gs r → Valid gs (branch e l r)

look-valid : ∀ {gs} p t → Valid gs t → Located gs (look p t)
look-valid p blank v = tt
look-valid stop (branch _ _ _) (fork z _ _) = z
look-valid (left p) (branch _ l _) (fork _ hl _) = look-valid p l hl
look-valid (right p) (branch _ _ r) (fork _ _ hr) = look-valid p r hr

put-valid : ∀ {gs} p e t → Located gs e → Valid gs t → Valid gs (put p e t)
put-valid stop e blank h _ = fork h triv triv
put-valid stop e (branch _ _ _) h (fork _ l r) = fork h l r
put-valid (left p) e blank h _ = fork tt (put-valid p e blank h triv) triv
put-valid (left p) e (branch _ l _) h (fork x hl hr) = fork x (put-valid p e l h hl) hr
put-valid (right p) e blank h _ = fork tt triv (put-valid p e blank h triv)
put-valid (right p) e (branch _ _ r) h (fork x hl hr) = fork x hl (put-valid p e r h hr)

lift-located : ∀ {g gs} e → Located gs e → Located (g ∷ gs) e
lift-located absent p = tt
lift-located (present _ _) p = D.beyond p

lift-valid : ∀ {g gs t} → Valid gs t → Valid (g ∷ gs) t
lift-valid triv = triv
lift-valid (fork {e} h l r) = fork (lift-located e h) (lift-valid l) (lift-valid r)

record Indexed : Set where
  constructor indexed
  field raw : Store
        tree : Trie
        @0 size-ok : count raw ≡ len (newest raw)
        @0 tree-ok : Valid (newest raw) tree
open Indexed public

add : Indexed → Gate → Indexed
add (indexed (store n gs) t pr v) g =
  indexed (store (suc n) (g ∷ gs)) (put (key g) (present g n) t)
          (cong suc pr) (put-valid (key g) (present g n) t (at pr) (lift-valid v))
  where
  at : n ≡ len gs → D.At g n (g ∷ gs)
  at refl = D.atHead

emptyIndex : Indexed
emptyIndex = indexed (store 0 []) blank refl triv

data Change (s : Indexed) (g : Gate) : Indexed → Nat → Set where
  reused : ∀ {i} → D.At g i (newest (raw s)) → Change s g s i
  allocated : Change s g (add s g) (count (raw s))

record Cached (s : Indexed) (g : Gate) : Set where
  constructor cached
  field index : Indexed
        keyId : Nat
        @0 why : Change s g index keyId
open Cached public

insert : (s : Indexed) (g : Gate) → Cached s g
insert s g with look (key g) (tree s) in pr
... | absent = cached (add s g) (count (raw s)) allocated
... | present h i with same g h in test
...   | false = cached (add s g) (count (raw s)) allocated
...   | true = cached s i (reused (validAt (D.eqGate g h test) pr))
  where
  @0 validAt : g ≡ h → look (key g) (tree s) ≡ present h i → D.At g i (newest (raw s))
  validAt refl visible = transport visible (look-valid (key g) (tree s) (tree-ok s))
    where
    transport : ∀ {e e'} → e ≡ e' → Located (newest (raw s)) e → Located (newest (raw s)) e'
    transport refl p = p

@0 insert-ok : ∀ σ s g → D.Invariant (raw s) → D.Scoped g (len (newest (raw s))) →
  (t : Cached s g) → D.Built σ (raw s) (result (raw (index t)) (keyId t))
     (D.gateVal σ (D.table σ (newest (raw s))) g)
insert-ok σ s g wf sc (cached .s i (reused p)) =
  D.built D.stay wf (D.signal (D.at-small p) (D.Evaluation.replay σ (D.scoped wf) p))
insert-ok σ (indexed (store .(len gs) gs) t refl okT) g (D.ok _ wf) sc
  (cached _ _ allocated) = D.built (D.more D.stay) (D.ok refl (D.push wf sc))
                                (D.signal (D.last< (len gs)) (D.Evaluation.new σ g gs))

-- A second trie stores the image of each source wire during relocation.
-- Each leaf retains its previous bucket. Correctness therefore even holds for
-- colliding keys, without assuming anything about the numeral-to-path function.
data Table : Set where
  noEntries : Table
  node : (Nat → Nat) → Table → Table → Table

zeroFn : Nat → Nat
zeroFn _ = 0

bucket : Path → Table → Nat → Nat
bucket p noEntries = zeroFn
bucket stop (node f l r) = f
bucket (left p) (node f l r) = bucket p l
bucket (right p) (node f l r) = bucket p r

writeAt : (Nat → Nat) → Nat → Nat → Nat → Nat
writeAt f n w i with i == n
... | true = w
... | false = f i

alter : Path → Nat → Nat → Table → Table
alter stop i w noEntries = node (writeAt zeroFn i w) noEntries noEntries
alter stop i w (node f l r) = node (writeAt f i w) l r
alter (left p) i w noEntries = node zeroFn (alter p i w noEntries) noEntries
alter (left p) i w (node f l r) = node f (alter p i w l) r
alter (right p) i w noEntries = node zeroFn noEntries (alter p i w noEntries)
alter (right p) i w (node f l r) = node f l (alter p i w r)

hit : ∀ p t n w → bucket p (alter p n w t) n ≡ w
hit stop noEntries n w rewrite D.sameN n = refl
hit stop (node f l r) n w rewrite D.sameN n = refl
hit (left p) noEntries n w = hit p noEntries n w
hit (left p) (node f l r) n w = hit p l n w
hit (right p) noEntries n w = hit p noEntries n w
hit (right p) (node f l r) n w = hit p r n w

keep : ∀ p q t n w i → (i == n) ≡ false →
  bucket q (alter p n w t) i ≡ bucket q t i
keep stop stop noEntries n w i distinct rewrite distinct = refl
keep stop stop (node f l r) n w i distinct rewrite distinct = refl
keep stop (left q) noEntries n w i distinct = refl
keep stop (left q) (node f l r) n w i distinct = refl
keep stop (right q) noEntries n w i distinct = refl
keep stop (right q) (node f l r) n w i distinct = refl
keep (left p) stop noEntries n w i distinct = refl
keep (left p) stop (node f l r) n w i distinct = refl
keep (left p) (left q) noEntries n w i distinct = keep p q noEntries n w i distinct
keep (left p) (left q) (node f l r) n w i distinct = keep p q l n w i distinct
keep (left p) (right q) noEntries n w i distinct = refl
keep (left p) (right q) (node f l r) n w i distinct = refl
keep (right p) stop noEntries n w i distinct = refl
keep (right p) stop (node f l r) n w i distinct = refl
keep (right p) (left q) noEntries n w i distinct = refl
keep (right p) (left q) (node f l r) n w i distinct = refl
keep (right p) (right q) noEntries n w i distinct = keep p q noEntries n w i distinct
keep (right p) (right q) (node f l r) n w i distinct = keep p q r n w i distinct

getWire : Table → Nat → Nat
getWire t i = bucket (path i i) t i

putWire : Table → Nat → Nat → Table
putWire t i w = alter (path i i) i w t

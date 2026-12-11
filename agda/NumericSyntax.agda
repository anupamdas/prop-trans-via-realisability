{-# OPTIONS --safe --without-K #-}
module NumericSyntax where

import PWBridge as B
import PW as P
import NumericAxioms as N
open N public using (predecessor)

-- The finite deep signature is indexed by source SYNTAX, so that proof
-- bounds can be established by structural matching on each axiom instance.
private
  Z = P.lit 0
  S = B.successor

data Numeric : B.First → Set where
  nonzero : ∀ t → Numeric (B.bounded (P.neg (P.eq (S t) Z)))
  injective : ∀ s t → Numeric (B.bounded (P.imp (P.eq (S s) (S t)) (P.eq s t)))
  pred : Numeric (B.bounded predecessor)
  add-zero : ∀ t → Numeric (B.bounded (P.eq (P.add t Z) t))
  add-succ : ∀ s t → Numeric (B.bounded (P.eq (P.add s (S t)) (S (P.add s t))))
  mul-zero : ∀ t → Numeric (B.bounded (P.eq (P.mul t Z) Z))
  mul-succ : ∀ s t → Numeric (B.bounded (P.eq (P.mul s (S t)) (P.add (P.mul s t) s)))
  below-zero : ∀ t → Numeric (B.bounded (P.neg (P.lt t Z)))
  zero-below-succ : ∀ t → Numeric (B.bounded (P.lt Z (S t)))
  lt-succ-elim : ∀ s t → Numeric (B.bounded (P.imp (P.lt (S s) (S t)) (P.lt s t)))
  lt-succ-intro : ∀ s t → Numeric (B.bounded (P.imp (P.lt s t) (P.lt (S s) (S t))))

forget : ∀ {a} → Numeric a → N.Numeric (B.meaning a)
forget (nonzero t) = N.nonzero t
forget (injective s t) = N.injective s t
forget pred = N.pred
forget (add-zero t) = N.add-zero t
forget (add-succ s t) = N.add-succ s t
forget (mul-zero t) = N.mul-zero t
forget (mul-succ s t) = N.mul-succ s t
forget (below-zero t) = N.below-zero t
forget (zero-below-succ t) = N.zero-below-succ t
forget (lt-succ-elim s t) = N.lt-succ-elim s t
forget (lt-succ-intro s t) = N.lt-succ-intro s t

numeric-sound : B.NumericalSound Numeric
numeric-sound ax = N.numeric-sound (forget ax)

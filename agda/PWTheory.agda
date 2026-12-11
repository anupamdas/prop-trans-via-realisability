{-# OPTIONS --safe --without-K #-}
module PWTheory where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([])
import PW as P
import Hilbert as H
import PWBridge as B
import NumericSyntax as N

-- Fixed finite-schema calculus for IΔ₀(R): numerical Q with comparison,
-- equality, the K/S/classical first-order rules, and bounded induction.
Proof : B.First → Set
Proof = B.Derivation N.Numeric

-- The input is a proof certificate on explicit first-order syntax.
-- Its middle formulas may contain arbitrary unbounded quantifiers.
compilePW : (D : P.Formula) → Proof (B.all (B.bounded D)) → (n : Nat) → [] H.⊢ P.run D n
compilePW = B.translate-derivation N.numeric-sound

-- Example invoking a numerical axiom with bounded quantification.
bounded-predecessor : Proof (B.all (B.bounded N.predecessor))
bounded-predecessor = B.genS (B.numericalS (B.bounded N.predecessor) N.pred)

predecessor-proof : (n : Nat) → [] H.⊢ P.run N.predecessor n
predecessor-proof = compilePW N.predecessor bounded-predecessor

-- The intermediate formula in the outer MP has an unbounded universal.
-- Its proof also invokes the bounded-induction scheme.
unbounded-cut : Proof (B.all (B.bounded N.predecessor))
unbounded-cut =
  B.mpS (B.mpS (B.kS (B.all (B.bounded N.predecessor))
                     (B.all (B.bounded (B.reflexive (P.var 0)))))
                bounded-predecessor)
        B.induction-example

oracle-congruence : (s t : P.Term) →
  Proof (B.arr (B.bounded (P.eq s t)) (B.arr (B.bounded (P.rel s)) (B.bounded (P.rel t))))
oracle-congruence = B.equalityS (B.bounded (P.rel (P.var 0)))

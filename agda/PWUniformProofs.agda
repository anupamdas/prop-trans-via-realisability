{-# OPTIONS --safe --without-K #-}
module PWUniformProofs where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true)
import PW as P
import PWSize as Z
import PWBridge as B
import Hilbert as H
import HilbertBounds as HB
import PWUniform as U
import PWUniformBounded as Conv
import PWEncoding as E
open U using (Map; NumericEnv; Family; World; Envs; U; Index)
open B.Both using (forward; backward)

-- No unrestricted function from a realiser to a realiser is assumed to
-- be polynomial. At MP the induction hypothesis for the implication can
-- be applied precisely because the argument's own hypothesis certifies it.
UniformNumerics : (B.First → Set) → Set
UniformNumerics N = ∀ {a} → N a → ∀ env Γ → NumericEnv env → U a env Γ

fundamental : ∀ {N a} → UniformNumerics N → B.Derivation N a →
  ∀ env Γ → NumericEnv env → U a env Γ
fundamental sound (B.kS a b) env Γ h = U.K-preserves a b env Γ
fundamental sound (B.sS a b c) env Γ h = U.S-preserves a b c env Γ
fundamental sound (B.dneS a) env Γ h = U.DNE-preserves a env Γ h
fundamental sound (B.instS a t) env Γ h r {Δ} j f =
  backward (U.uniform-subst a (B.plug t) e _ Δ (λ s → B.plug-law t (e s)))
    (f U.id (λ _ → H.same) v (U.term-feasible t e (U.env-pull h r)))
  where
  e = U.atIndex env r
  v = λ s → P.evalT t (e s)
fundamental sound (B.distS a b) env Γ h r j f k {Θ} l x m {Ω} g v pv =
  f (k U.∘ m) (λ s → l (U.Map.act m s) H.then g s) v pv U.id (λ _ → H.same)
    (backward (U.uniform-subst a B.shiftSub _ e Ω (λ s → B.shift-lawF (v s) (e s)))
        (U.future a _ Θ Ω m g x))
  where e = U.atIndex (U.atIndex (U.atIndex env r) k) m
fundamental sound (B.mpS f x) env Γ h =
  fundamental sound f env Γ h U.id (λ _ → H.same) (fundamental sound x env Γ h)
fundamental sound (B.genS d) env Γ h r {Δ} j v pv =
  fundamental sound d (U.bind v (U.atIndex env r)) Δ (U.env-bind pv (U.env-pull h r))
fundamental sound (B.indS b) env Γ h = U.U-induction b env Γ h
fundamental sound (B.reflS t) env Γ h = U.retag
  (λ s → B.sym (B.cong P.constant (B.reflexive-eq (P.evalT t (env s)))))
  (U.axiom 0 (λ _ → H.truth) (λ _ → P.z≤) U.small-true)
fundamental sound (B.numeralS n) env Γ h = U.retag
  (λ s → B.sym (B.cong P.constant (B.reflexive-eq (suc n))))
  (U.axiom 0 (λ _ → H.truth) (λ _ → P.z≤) U.small-true)
fundamental sound (B.equalityS a s t) env Γ h = U.U-Leibniz a s t env Γ h
fundamental sound (B.numericalS a axiom) env Γ h = sound axiom env Γ h
fundamental sound (B.unfoldS spelling d) env Γ h =
  forward (Conv.spellingU spelling env Γ h) (fundamental sound d env Γ h)
fundamental sound (B.foldS spelling d) env Γ h =
  backward (Conv.spellingU spelling env Γ h) (fundamental sound d env Γ h)

record Translation (b : P.Formula) : Set where
  field
    proof : ∀ n → [] H.⊢ P.run b n
    polynomial : Z.Poly
    line-count : ∀ n → HB.lines (proof n) P.≤ Z.value polynomial n
    depth : Nat
    line-depth : ∀ n → HB.Fits depth (proof n)
    symbolPolynomial : Z.Poly
    symbol-count : ∀ n → E.proofMass (proof n) P.≤ Z.value symbolPolynomial n

-- Multiplying the line budget by the maximum line mass pays even for
-- a tree-printed proof, with unary costs for the indices of oracle letters.
mass-bound : ∀ {Γ p} (d : Family Γ p) → U.Polynomial (λ s → E.proofMass (U.Family.proof d s))
mass-bound d = U.by (Z.times lines (Z.compose tree width)) cost
  where
  depth = U.Family.ceiling d
  tree = E.poly depth
  width = U.Family.width d
  lines = U.Polynomial.expression (U.Family.lines d)
  cost : ∀ s → E.proofMass (U.Family.proof d s) P.≤ Z.value (Z.times lines (Z.compose tree width)) (U.norm s)
  cost s rewrite Z.compose-correct tree width (U.norm s) = P.≤trans
    (E.proof-bound (U.Family.fits d s) (U.Family.labels d s))
    (Z.prod-mono (U.Polynomial.bounds (U.Family.lines d) s) P.≤refl)


instantiate : ∀ {N b} → UniformNumerics N → B.Derivation N (B.all (B.bounded b)) → Translation b
instantiate {b = b} num d = record
  { proof = emit
  ; polynomial = Z.compose poly (Z.plus (Z.K 1) Z.X)
  ; line-count = bound
  ; depth = U.Family.ceiling result
  ; line-depth = λ n → U.Family.fits result (n ∷ [])
  ; symbolPolynomial = Z.compose massPoly (Z.plus (Z.K 1) Z.X)
  ; symbol-count = massAt
  }
  where
  e : Envs
  e s i = 0
  Γ : World
  Γ s = []
  result : Family Γ (λ s → P.run b (U.head s))
  result = fundamental num d e Γ (U.bounded-by (Z.K 0) (λ _ _ → P.z≤)) U.id (λ _ → H.same) U.head U.head-bound
  emit = λ n → U.Family.proof result (n ∷ [])
  poly = U.Polynomial.expression (U.Family.lines result)
  zero-right : ∀ n → n + 0 ≡ n
  zero-right zero = refl
  zero-right (suc n) = B.cong suc (zero-right n)
  massPoly = U.Polynomial.expression (mass-bound result)
  massAt : ∀ n → E.proofMass (emit n) P.≤ Z.value (Z.compose massPoly (Z.plus (Z.K 1) Z.X)) n
  massAt n with U.Polynomial.bounds (mass-bound result) (n ∷ [])
  ... | q rewrite zero-right n | Z.compose-correct massPoly (Z.plus (Z.K 1) Z.X) n = q
  bound : ∀ n → HB.lines (emit n) P.≤ Z.value (Z.compose poly (Z.plus (Z.K 1) Z.X)) n
  bound n with U.Polynomial.bounds (U.Family.lines result) (n ∷ [])
  ... | q rewrite zero-right n | Z.compose-correct poly (Z.plus (Z.K 1) Z.X) n = q

import PWTheory as T
import PWUniformNumeric as Num

-- The closed theorem: no parameter for arithmetic axioms or admissibility.
paris-wilkie : ∀ b → T.Proof (B.all (B.bounded b)) → Translation b
paris-wilkie b proof = instantiate Num.numeric proof

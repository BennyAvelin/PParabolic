/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Reference

/-!
Defines the positive truncation of the difference of two profiles and its spatial gradient.
The weak difference inequality allows a signed source. The file also defines the obstacle
penalty and the weak-solution predicate for a zero-data reference slab.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open PParabolic.FunctionSpaces.Evolution
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The positive excess in the proof of the difference smoothing lemma. -/
def differenceExcess (u v : Space n × ℝ → ℝ) (k : ℝ) (z : Space n × ℝ) : ℝ :=
  max (v z - u z - k) 0

/-- The coherent spatial gradient of the positive excess. -/
def differenceExcessGradient (u v : Space n × ℝ → ℝ)
    (Gu Gv : Space n × ℝ → HilbertVec n) (k : ℝ) (z : Space n × ℝ) : HilbertVec n :=
  if k < v z - u z then Gv z - Gu z else 0

/-- The weak residual of the actual difference of the two equations. -/
def differenceResidual (A : StructureOperator n) (u v : Space n × ℝ → ℝ)
    (Gu Gv : Space n × ℝ → HilbertVec n) (φ : Space n × ℝ → ℝ)
    (z : Space n × ℝ) : ℝ :=
  weakIntegrand A v Gv φ z - weakIntegrand A u Gu φ z

/-- The original one-sided weak difference inequality, with a possible signed source upper bound. -/
def WeakDifferenceLe (A : StructureOperator n) (U : Set (Space n × ℝ))
    (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) : Prop :=
  ∀ φ : Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : Space n × ℝ → ℝ) z) →
    (∫ z in U, differenceResidual A u v Gu Gv φ z) ≤ ∫ z in U, f z * φ.val z

/-- The right-hand side of the original obstacle penalty equation. -/
def obstaclePenalty (k : ℕ) (ψ u : Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  (k : ℝ) * max (ψ z - u z) 0

/-- A weak solution of the original penalty on a zero-data reference slab.
The closed pivot records the initial datum and the chosen time sections. -/
def IsReferencePenalty (p : Exponent) (A : StructureOperator n)
    (Q : ReferenceCylinder n) (k : ℕ) (ψ u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (P : HPath Q.domain.carrier Q.bottom Q.top) : Prop :=
  PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G (obstaclePenalty k ψ u) ∧
  Equation.LocalEnergy.Weak.HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
  HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
  HasInitialTrace P Q.bottom_lt_top.le 0 ∧
  ∀ t : ClosedTime Q.bottom Q.top, IsIdentifiedSlice u P t

end PParabolic.Coefficient.Internal

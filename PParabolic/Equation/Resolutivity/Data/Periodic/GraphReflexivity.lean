/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.EnergySublevels
public import PParabolic.FunctionSpaces.Sobolev.Periodic.ClosedGraph
public import Mathlib.Analysis.Normed.Module.DoubleDual
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.BidualProduct
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import PParabolic.Analysis.BochnerFoundations.WeakCompactness

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

set_option linter.style.haveILetI false in
theorem torus_graph_reflexive {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    CompleteSpace (Graph n ℓ p) ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Graph n ℓ p)) := by
  let μ := torusVolume n ℓ
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure μ := hμ
  have hValue : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (ValueLp n ℓ p)) := by
    exact PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual μ p
  have hGradient : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (GradientLp n ℓ p)) := by
    exact PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual μ p
  have hValueTwo : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (ValueL2 n ℓ)) := by
    let pTwo : Exponent := ⟨2, by norm_num⟩
    have hq : pTwo.q = 2 := by norm_num [Exponent.q, pTwo]
    have hTwo (q : ℝ≥0∞) (heq : q = pTwo.q) [Fact (1 ≤ q)] :
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ q μ)) := by
      subst q
      exact PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual μ pTwo
    exact hTwo 2 hq.symm
  have hTail :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Data.bidual_product_and_closed_subspace_reflexivity.1
      (Y₁ := GradientLp n ℓ p) (Y₂ := ValueL2 n ℓ) hGradient hValueTwo
  have hGraphProduct :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Data.bidual_product_and_closed_subspace_reflexivity.1
      (Y₁ := ValueLp n ℓ p) (Y₂ := WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ)) hValue hTail.1
  have hSubmoduleReflexivity := hGraphProduct.2.2.2
  have hGraph : CompleteSpace (Graph n ℓ p) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Graph n ℓ p)) :=
    hSubmoduleReflexivity (graphSubmodule n ℓ p) (isClosed_graph p)
  exact hGraph

end PParabolic.Equation.Internal.Resolutivity.Periodic

end

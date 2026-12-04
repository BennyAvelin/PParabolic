/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.UniformApproximation

/-! Proof of the uniform time-average error estimate; see
(manuscript, `supp:lem:cell-testing`). -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.Internal.TierA

/-- The uniform-time-average error bound follows from the direct Sobolev
estimate; see (manuscript, `supp:lem:cell-testing`). -/
theorem eLpNorm_uniformTimeAverageProfile_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Exponent) {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (v vprime : Time b T → E)
    (hv : MemLp v r.q (timeMeasure b T))
    (hvprime : MemLp vprime r.q (timeMeasure b T))
    (hder : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : Time b T, deriv φ t.val • v t ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • vprime t ∂timeMeasure b T)) :
    eLpNorm (fun t => uniformTimeAverageProfile hbt hN v t - v t) r.q
      (timeMeasure b T) ≤ ENNReal.ofReal (uniformStep b T N) *
        eLpNorm vprime r.q (timeMeasure b T) := by
  exact PParabolic.FunctionSpaces.Internal.Evolution.eLpNorm_uniformTimeAverageProfile_sub_le
    r hbt hN v vprime hv hvprime hder

end PParabolic.Internal.TierA

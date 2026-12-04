/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceCutoffJointLimits
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- On a Sobolev field whose gradient vanishes at the two breakpoints,
the literal derivative of the limiting slope is the strict source mask. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropySlope_derivative_times_gradient {ε : ℝ} (hε : 0 < ε)
    (s : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (G : X)
    (hzero : s = 0 → G = 0) (hlevel : s = ε → G = 0) :
    deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) s • G = (if 0 < s ∧ s < ε then 1 / ε else 0) • G := by
  by_cases hs0 : s = 0
  · simp [hzero hs0]
  by_cases hse : s = ε
  · simp [hlevel hse]
  have hs0' := lt_or_gt_of_ne hs0
  have hse' := lt_or_gt_of_ne hse
  rcases hs0' with hsneg | hspos
  · have heq : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hsneg] with x hx
      change min (max x 0 / ε) 1 = 0
      simp [max_eq_right hx.le]
    rw [heq.deriv_eq, deriv_const]
    simp [not_lt_of_ge hsneg.le]
  · rcases hse' with hslow | hshigh
    · have heq : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε =ᶠ[𝓝 s] fun x => x / ε := by
        filter_upwards [lt_mem_nhds hspos,gt_mem_nhds hslow] with x hx0 hxe
        change min (max x 0 / ε) 1 = x / ε
        rw [max_eq_left hx0.le, min_eq_left ((div_le_one hε).2 hxe.le)]
      rw [heq.deriv_eq, deriv_div_const]
      simp [hspos,hslow]
    · have heq : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hshigh] with x hx
        change min (max x 0 / ε) 1 = 1
        have hx0 : 0 ≤ x := by linarith
        rw [max_eq_left hx0, min_eq_right ((one_le_div hε).2 hx.le)]
      rw [heq.deriv_eq, deriv_const]
      simp [not_lt_of_ge hshigh.le]
end Wiener.Resolutivity.Dirichlet
end

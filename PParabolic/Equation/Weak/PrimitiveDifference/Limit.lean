/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.PrimitiveDifference.Pairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
end Wiener.LocalEnergy.Weak.PrimitiveDifference


/-! Actual primitive forward-difference pairing convergence against compact C1
joint cutoffs. The dominating function is produced from compactness and C1. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
variable {n : ℕ}

/-- The limiting primitive pairing is genuinely integrable from original L1 data
and the internally bounded compact C1 time derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative_pairing {D : Set (PParabolic.Space n)} {f q : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f 1 ((volume.restrict D).prod volume))
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) :
    Integrable (fun y => f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) ((volume.restrict D).prod volume) := by
  obtain ⟨C, _, hC⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.exists_bound_timeDerivative hq hc
  exact (memLp_one_iff_integrable.mp hf).mul_bdd
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hq).aestronglyMeasurable (Eventually.of_forall hC)

/-- Literal forward primitive difference pairing converges to minus the pairing
with the actual physical time derivative. Original f needs only joint L1; all
cutoff bounds and quotient convergence are derived from compact C1 q. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.tendsto_integral_forwardDifference {D : Set (PParabolic.Space n)} {f q : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f 1 ((volume.restrict D).prod volume))
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) :
    Tendsto (fun h : ℝ => ∫ y, h⁻¹*(f (y.1,y.2+h)-f y)*q y
      ∂(volume.restrict D).prod volume) (𝓝[>] 0)
      (𝓝 (-(∫ y, f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y ∂(volume.restrict D).prod volume))) := by
  obtain ⟨C, _, hC⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.exists_bound_timeDerivative hq hc
  have hfi := memLp_one_iff_integrable.mp hf
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume.restrict D).prod volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun h y => f y*PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q y)
    (f := fun y => f y*(-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))
    (fun y => ‖f y‖*C) ?_ ?_ (hfi.norm.mul_const C) ?_
  · have hEq (h : ℝ) := (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.forwardPairing_eq_backward hf hq hc h).2.2
    simpa only [hEq, mul_neg, integral_neg] using hlim
  · apply Eventually.of_forall
    intro h
    have hcont : Continuous (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference h q) := by
      unfold PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.backwardDifference
      exact continuous_const.mul ((hq.continuous.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const))).sub hq.continuous)
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.norm_backwardDifference_le hq hC (ne_of_gt hh) y)
        (norm_nonneg _)
  · exact Eventually.of_forall fun y => tendsto_const_nhds.mul (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.tendsto_backwardDifference hq y)

end Wiener.LocalEnergy.Weak.PrimitiveDifference

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.PrimitiveDifference.Limit
public import PParabolic.Equation.Weak.PrimitiveDifference.Constant
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
end Wiener.LocalEnergy.Weak.PrimitiveDifference


/-! Arbitrary primitive constants are restored internally. The uncentered
primitive need not itself belong to L1 on the full real time line. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.LocalEnergy.Weak.PrimitiveDifference
variable {n : ℕ}

/-- Adding an arbitrary constant to an L1 primitive leaves its pairing with the
actual compact cutoff time derivative unchanged. The product is integrable even
when the uncentered primitive has no global L1 membership. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.add_const_timeDerivative_pairing {D : Set (PParabolic.Space n)} {f q : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f 1 ((volume.restrict D).prod volume))
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (k : ℝ) :
    Integrable (fun y => (f y+k)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y) ((volume.restrict D).prod volume) ∧
    (∫ y, (f y+k)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y ∂(volume.restrict D).prod volume) =
      ∫ y, f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y ∂(volume.restrict D).prod volume := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative_pairing hf hq hc
  have hki := (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hq hc D).const_mul k
  have heq (y : PParabolic.Space n × ℝ) :
      (f y+k)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y = f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y+k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y :=
    add_mul _ _ _
  refine ⟨(hi.add hki).congr (Eventually.of_forall fun y => (heq y).symm), ?_⟩
  simp_rw [heq]
  rw [integral_add hi hki, PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero hq hc D k, add_zero]

/-- Forward primitive pairing convergence with an arbitrary restored constant.
Only the centered primitive f has to be L1; no k=0 condition is used. -/
private theorem tendsto_integral_forwardDifference_add_const {D : Set (PParabolic.Space n)}
    {f q : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f 1 ((volume.restrict D).prod volume))
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (k : ℝ) :
    Tendsto (fun h : ℝ => ∫ y, h⁻¹*((f (y.1,y.2+h)+k)-(f y+k))*q y
      ∂(volume.restrict D).prod volume) (𝓝[>] 0)
      (𝓝 (-(∫ y, (f y+k)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y ∂(volume.restrict D).prod volume))) := by
  rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.add_const_timeDerivative_pairing hf hq hc k).2]
  simpa only [add_sub_add_right_eq_sub] using PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.tendsto_integral_forwardDifference hf hq hc

end Wiener.LocalEnergy.Weak.PrimitiveDifference

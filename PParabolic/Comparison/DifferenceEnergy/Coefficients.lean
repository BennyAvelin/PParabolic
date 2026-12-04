/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.CoefficientProfiles
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Genuine mixed raw membership produces actual coefficient classes and both exact sections. -/
theorem _root_.PParabolic.Comparison.Internal.exists_mixed_coefficient_classes {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (q : PParabolic.Space n × ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hq : MemLp q 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∃ Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
    ∃ F : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => q (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => f (x,t.val))) := by
  obtain ⟨a,ha,has⟩ := PParabolic.Comparison.Internal.exists_l2_dual_time_profile p hp D b T q hq
  obtain ⟨j,hj,hjs⟩ := PParabolic.Existence.Internal.exists_raw_lp_sections_unbounded (E := PParabolic.HilbertVec n) D b T p.dual f hf
  refine ⟨ha.toLp a,hj.toLp j,?_,?_⟩
  · filter_upwards [ha.coeFn_toLp,has] with t ht hs
    rw [ht]
    exact hs
  · filter_upwards [hj.coeFn_toLp,hjs] with t ht hs
    rw [ht]
    exact hs
end Wiener

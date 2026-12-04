/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- On the finite time slab the genuine L2 coefficient has a dual-time profile, with unchanged L2 spatial sections. -/
theorem _root_.PParabolic.Comparison.Internal.exists_l2_dual_time_profile {n : ℕ} (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : MemLp q 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∃ Q : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ 2 (volume.restrict D),
      MemLp Q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => q (x,t.val)) := by
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := ℝ) 2 (by norm_num)
  have hqt := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hq
  let W := hqt.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => q (y.1,y.2.val))
  have hdual : p.dual.q ≤ 2 := by
    change ENNReal.ofReal (p.val/(p.val-1)) ≤ 2
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (sub_pos.mpr p.one_lt)).mpr
    linarith
  refine ⟨e W,(Lp.memLp (e W)).mono_exponent hdual,?_⟩
  filter_upwards [he W,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hqt.coeFn_toLp] with t ht hs
  exact ht.trans hs
end Wiener

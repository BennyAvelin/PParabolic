/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Degenerate.IntegralEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! The degenerate L¹ upper estimate and its normalized form. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate
open Wiener.LocalEnergy.Moser

/-- For a weak subsolution on the unit cylinder with `1 ≤ v ≤ M` almost
everywhere, the half-time Lᵖ integral and terminal essential supremum are
bounded by powers of the maximal spatial average. The proof combines
one-dimensional interpolation, Caccioppoli, absorption, and iteration. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_l1_upper_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
        ∀ M : ℝ,
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
          1 ≤ v y ∧ v y ≤ M) →
        (∫ y, v y ^ p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2)) ≤
            C * PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v ^ p.val ∧
        essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure 0) ≤
            C * PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v ^ (p.val-1) := by
  obtain ⟨CL, hCL, hLp⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_lp_constant n hn p hp
  obtain ⟨CM, hCM, hMoser⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_pminusone_constant n hn p hp
  let a := (p.val-1)/p.val
  have ha : 0 < a := div_pos (sub_pos.mpr p.one_lt) p.pos
  have ha1 : a < 1 := (div_lt_one p.pos).mpr (sub_lt_self _ zero_lt_one)
  let V := (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2) univ).toReal+1
  have hV : 0 < V := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let CS := CM*CL^a*V^(1-a)
  have hCS : 0 < CS := mul_pos (mul_pos hCM (Real.rpow_pos_of_pos hCL _))
    (Real.rpow_pos_of_pos hV _)
  refine ⟨CL+CS, add_pos hCL hCS, ?_⟩
  intro v g H M hrange
  have hA0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v :=
    zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_average_bounds H.toHasLocalEnergy hrange).2.1
  have hLP := hLp v g H M hrange
  refine ⟨hLP.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hCS.le) (Real.rpow_nonneg hA0 _)), ?_⟩
  have hsub : PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2) ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (by norm_num)
  have hr : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2), 1 ≤ v y ∧ v y ≤ M := ae_mono hsub hrange
  have hm := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.integral_power_interpolation
    (H.value_aestronglyMeasurable.mono_measure hsub) hr
    (sub_pos.mpr p.one_lt) (sub_lt_self p.val zero_lt_one)
  have hI0 : 0 ≤ ∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2) := integral_nonneg_of_ae
    (hr.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
  have hvol : (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2) univ).toReal ≤ V :=
    le_add_of_nonneg_right zero_le_one
  have hvolpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hvol (sub_pos.mpr ha1).le
  have hpower : (CL*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^p.val)^a = CL^a*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^(p.val-1) := by
    rw [Real.mul_rpow hCL.le (Real.rpow_nonneg hA0 _), ← Real.rpow_mul hA0,
      show p.val*a = p.val-1 by dsimp only [a]; field_simp]
  have hS : essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure 0) ≤ CS*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^(p.val-1) := by
    calc
      _ ≤ CM*(∫ y, v y^(p.val-1) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2)) := hMoser v g H M hrange
      _ ≤ CM*((∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2))^a*
          (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) (1/2) univ).toReal^(1-a)) :=
        mul_le_mul_of_nonneg_left hm hCM.le
      _ ≤ CM*((CL*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^p.val)^a*V^(1-a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow hI0 hLP ha.le)
          hvolpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg (mul_nonneg hCL.le (Real.rpow_nonneg hA0 _)) _)) hCM.le
      _ = _ := by rw [hpower]; dsimp only [CS]; ring
  exact hS.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hCL.le) (Real.rpow_nonneg hA0 _))

end Wiener.LocalEnergy.Upper.Degenerate

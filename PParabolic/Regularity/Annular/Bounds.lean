/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Geometry
public import PParabolic.Regularity.Caccioppoli.Physical
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Annular
end Wiener.LocalEnergy.Annular


/-! The physical cutoff RHS bound, conditional on the local annular value bound.
This module does not prove the preceding annular supremum estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Annular
open Evolution Caccioppoli

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder (n : ℕ) (b T : ℝ) : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :=
  PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ (Subtype.val ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume (n : ℕ) : ℝ :=
  (volume (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n)).toReal * (21 / 8)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume_nonneg (n : ℕ) : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n :=
  mul_nonneg ENNReal.toReal_nonneg (by norm_num)

private theorem measurableSet_closedOuterCylinder (n : ℕ) (b T : ℝ) :
    MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) :=
  (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).measurableSet.prod
    (measurableSet_Icc.preimage measurable_subtype_coe)

private theorem spatialMeasure_closedOuterAnnulus_le {n : ℕ} (D : Set (PParabolic.Space n)) :
    PParabolic.FunctionSpaces.spatialMeasure D (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) ≤ volume (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) :=
  Measure.restrict_apply_le _ _

private theorem timeMeasure_closedOuterTime_le (b T : ℝ) :
    PParabolic.FunctionSpaces.Evolution.timeMeasure b T (Subtype.val ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime) ≤ ENNReal.ofReal (21 / 8) := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T _ (show MeasurableSet
    ((Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime) from
      measurableSet_Icc.preimage measurable_subtype_coe)]
  calc
    _ ≤ volume PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime := measure_mono (image_preimage_subset _ _)
    _ = ENNReal.ofReal (77 / 32) := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime, Real.volume_Icc]
      norm_num
    _ ≤ ENNReal.ofReal (21 / 8) := ENNReal.ofReal_le_ofReal (by norm_num)

private theorem closedOuterCylinder_measure_le {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) ≤
      volume (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) * ENNReal.ofReal (21 / 8) := by
  change (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ×ˢ (Subtype.val ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime)) ≤ _
  exact (Measure.prod_prod_le _ _).trans
    (mul_le_mul' (spatialMeasure_closedOuterAnnulus_le D)
      (timeMeasure_closedOuterTime_le b T))

private theorem closedOuterCylinder_measure_lt_top {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) < (∞ : ℝ≥0∞) :=
  (closedOuterCylinder_measure_le D b T).trans_lt
    (ENNReal.mul_lt_top (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).measure_lt_top
      ENNReal.ofReal_lt_top)

private theorem closedOuterCylinder_measureReal_le {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).real (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) ≤ PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).measure_lt_top.ne
      ENNReal.ofReal_ne_top) (closedOuterCylinder_measure_le D b T)
  simpa only [Measure.real, PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 21 / 8)] using h

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.spatialGradient_eq_zero_off_tsupport {n : ℕ} {χ : PParabolic.Space n → ℝ}
    {x : PParabolic.Space n} (hx : x ∉ tsupport χ) : PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0 := by
  apply PiLp.ext
  intro i
  change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

private theorem spatialDensity_eq_zero_off_cylinder {n : ℕ} (p : PParabolic.Exponent)
    {b T : ℝ} {χ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hsχ : tsupport χ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n) (hsθ : tsupport θ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T}
    (hy : y ∉ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) : PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y = 0 := by
  by_cases hx : y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n
  · have ht : y.2.val ∉ tsupport θ := by
      intro ht
      exact hy ⟨hx, (hsθ ht).1.le, (hsθ ht).2.le⟩
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity, image_eq_zero_of_notMem_tsupport ht,
      Real.zero_rpow p.pos.ne', mul_zero]
  · have hxs : y.1 ∉ tsupport χ := by
      intro hxs
      exact hx ⟨(hsχ hxs).1.le, (hsχ hxs).2.le⟩
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity, PParabolic.Regularity.Internal.LocalEnergy.Annular.spatialGradient_eq_zero_off_tsupport hxs, norm_zero,
      Real.zero_rpow p.pos.ne', mul_zero, zero_mul]

private theorem temporalDensity_eq_zero_off_cylinder {n : ℕ} (p : PParabolic.Exponent)
    {b T : ℝ} {χ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hsχ : tsupport χ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n) (hsθ : tsupport θ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T}
    (hy : y ∉ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) : PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y = 0 := by
  by_cases hx : y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n
  · have ht : y.2.val ∉ tsupport θ := by
      intro ht
      exact hy ⟨hx, (hsθ ht).1.le, (hsθ ht).2.le⟩
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity, image_eq_zero_of_notMem_tsupport ht,
      Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero, zero_mul]
  · have hxs : y.1 ∉ tsupport χ := by
      intro hxs
      exact hx ⟨(hsχ hxs).1.le, (hsχ hxs).2.le⟩
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity, image_eq_zero_of_notMem_tsupport hxs,
      Real.zero_rpow p.pos.ne', mul_zero, zero_mul]

/-- A finite fixed cylinder majorizes the integrable function; the ambient
space-time measure need not be finite. -/
private theorem integrable_and_integral_le_geometricVolume {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hzero : ∀ y, y ∉ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T → f y = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T → ‖f y‖ ≤ C) :
    Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * C := by
  have hs := measurableSet_closedOuterCylinder n b T
  have hiC : Integrable ((PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T).indicator (fun _ => C))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (integrable_indicator_iff hs).2
      (integrableOn_const (closedOuterCylinder_measure_lt_top D b T).ne)
  have hb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      ‖f y‖ ≤ (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T).indicator (fun _ => C) y := by
    filter_upwards [hbound] with y hy
    by_cases hys : y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T
    · rw [indicator_of_mem hys]
      exact hy hys
    · rw [hzero y hys, norm_zero, indicator_of_notMem hys]
  have hi := hiC.mono' hf hb
  refine ⟨hi, ?_⟩
  calc
    (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        ∫ y, (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T).indicator (fun _ => C) y
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
      integral_mono_ae hi hiC (hb.mono fun y hy => (le_abs_self (f y)).trans hy)
    _ = (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).real (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T) * C := by
      rw [integral_indicator_const C hs, smul_eq_mul]
    _ ≤ PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * C :=
      mul_le_mul_of_nonneg_right (closedOuterCylinder_measureReal_le D b T) hC

/-- The right-hand-side estimate, conditional only on a local annular
value bound. Both integrability statements are conclusions. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.cutoff_rhs_bound {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    {χ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hsχ : tsupport χ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hsθ : tsupport θ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1)
    {Kx Kt M : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt) (hM : 0 ≤ M)
    (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ Kx)
    (hderiv : ∀ t, |deriv θ t| ≤ Kt)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hlocal : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T → |U y| ≤ M) :
    Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * (M ^ p.val * Kx ^ p.val) ∧
    (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * (M ^ 2 * Kt) := by
  have hc : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => χ y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hχ.continuous.comp continuous_fst).aestronglyMeasurable
  have ht : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => θ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have hcp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hc
  have htp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable ht
  have htm := (Real.continuous_rpow_const (sub_pos.mpr p.one_lt).le).comp_aestronglyMeasurable ht
  have hd : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by norm_num))).comp
      continuous_fst).aestronglyMeasurable
  have hdp := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hd.norm
  have hup : AEStronglyMeasurable (fun y => |U y| ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [Real.norm_eq_abs] using
      (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hU.norm
  have hdt : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => |deriv θ y.2.val|)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((hθ.continuous_deriv (by norm_num)).abs.comp
      (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have hSm : AEStronglyMeasurable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hup.mul hdp).mul htp
  have hQm : AEStronglyMeasurable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (((hU.pow 2).mul hcp).mul htm).mul hdt
  have hSb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T →
      ‖PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y‖ ≤ M ^ p.val * Kx ^ p.val := by
    filter_upwards [hlocal] with y hy
    intro hys
    have hUp := Real.rpow_le_rpow (abs_nonneg (U y)) (hy hys) p.pos.le
    have hGp := Real.rpow_le_rpow (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1))
      (hgrad y.1) p.pos.le
    have hθp := Real.rpow_le_one (hθ0 y.2.val) (hθ1 y.2.val) p.pos.le
    rw [Real.norm_of_nonneg (by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hθ0 _) _))]
    change |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val * θ y.2.val ^ p.val ≤ _
    calc
      _ ≤ (M ^ p.val * Kx ^ p.val) * 1 :=
        mul_le_mul (mul_le_mul hUp hGp (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg hM _)) hθp (Real.rpow_nonneg (hθ0 _) _)
            (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hKx _))
      _ = _ := mul_one _
  have hQb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T →
      ‖PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y‖ ≤ M ^ 2 * Kt := by
    filter_upwards [hlocal] with y hy
    intro hys
    have hU2 : (U y) ^ 2 ≤ M ^ 2 := by
      calc
        (U y) ^ 2 = |U y| ^ 2 := (sq_abs (U y)).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy hys) 2
    have hχp := Real.rpow_le_one (hχ0 y.1) (hχ1 y.1) p.pos.le
    have hθm := Real.rpow_le_one (hθ0 y.2.val) (hθ1 y.2.val)
      (sub_pos.mpr p.one_lt).le
    have ha : (U y) ^ 2 * χ y.1 ^ p.val ≤ M ^ 2 * 1 :=
      mul_le_mul hU2 hχp (Real.rpow_nonneg (hχ0 _) _) (sq_nonneg _)
    have hb : (U y) ^ 2 * χ y.1 ^ p.val * θ y.2.val ^ (p.val - 1) ≤ M ^ 2 := by
      simpa only [mul_one] using
        mul_le_mul ha hθm (Real.rpow_nonneg (hθ0 _) _) (mul_nonneg (sq_nonneg _) zero_le_one)
    rw [Real.norm_of_nonneg (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (hχ0 _) _)) (Real.rpow_nonneg (hθ0 _) _)) (abs_nonneg _))]
    exact mul_le_mul hb (hderiv _) (abs_nonneg _) (sq_nonneg _)
  obtain ⟨hSi, hS⟩ := Wiener.LocalEnergy.Annular.integrable_and_integral_le_geometricVolume hSm
    (fun y hy => Wiener.LocalEnergy.Annular.spatialDensity_eq_zero_off_cylinder p hsχ hsθ U hy)
    (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hKx _)) hSb
  obtain ⟨hQi, hQ⟩ := Wiener.LocalEnergy.Annular.integrable_and_integral_le_geometricVolume hQm
    (fun y hy => Wiener.LocalEnergy.Annular.temporalDensity_eq_zero_off_cylinder p hsχ hsθ U hy)
    (mul_nonneg (sq_nonneg _) hKt) hQb
  exact ⟨hSi, hQi, hS, hQ⟩

end Wiener.LocalEnergy.Annular

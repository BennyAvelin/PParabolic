/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Mesh-weighted affine norm bounds for the actual source interpolation.
The explicit factor is valid throughout p > 1. -/
@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Wiener.Evolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of a closed cell is bounded by its two actual endpoint norms. -/
private theorem norm_affineProfile_le_adjacent {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (u : Fin (K + 1) → E) (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t‖ ≤ ‖u k.castSucc‖ + ‖u k.succ‖ := by
  let θ := (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hθ1 : θ ≤ 1 := by
    apply (div_le_one (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)).mpr
    linarith only [hr, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k t hl hr]
  calc
    _ ≤ ‖(1 - θ) • u k.castSucc‖ + ‖θ • u k.succ‖ := norm_add_le _ _
    _ = (1 - θ) * ‖u k.castSucc‖ + θ * ‖u k.succ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
        Real.norm_of_nonneg hθ0]
    _ ≤ ‖u k.castSucc‖ + ‖u k.succ‖ := by
      apply add_le_add
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (sub_le_self 1 hθ0) (norm_nonneg (u k.castSucc))
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ1 (norm_nonneg (u k.succ))

/-- The endpoint-power bound has an explicit p-dependent factor, also for p < 2. -/
private theorem rpow_affineProfile_le_adjacent (p : PParabolic.Exponent) {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → E)
    (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t‖ ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) *
      (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
  have hs : (‖u k.castSucc‖ + ‖u k.succ‖) ^ p.val ≤
      (2 : ℝ) ^ (p.val - 1) * (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨‖u k.castSucc‖, norm_nonneg _⟩ : ℝ≥0)
      (⟨‖u k.succ‖, norm_nonneg _⟩ : ℝ≥0) p.one_lt.le
  exact (Real.rpow_le_rpow (norm_nonneg _)
    (norm_affineProfile_le_adjacent hbt hK u k t hl hr) p.pos.le).trans hs

/-- The power is bounded by a genuine finite-valued source step profile. -/
private theorem rpow_affineProfile_le_step (p : PParabolic.Exponent) {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) *
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun k => ‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) t := by
  have ht := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hK t
  exact rpow_affineProfile_le_adjacent p hbt hK u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)
    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ht.1.le ht.2

/-- Integrability follows from continuity and the proved finite-profile bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_rpow_affineProfile (p : PParabolic.Exponent) {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → E) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hcont := ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).norm
  have hm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hcont.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hg := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK
    (fun k => ‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val)).const_mul
      ((2 : ℝ) ^ (p.val - 1))
  apply hg.mono' hm
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Wiener.Evolution.rpow_affineProfile_le_step p hbt hK u t

/-- The exact mesh weights are retained in the affine V estimate. -/
private theorem integral_rpow_affineProfile_le_adjacent (p : PParabolic.Exponent) {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → E) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        ∑ k : Fin K, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
  have hg := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK
    (fun k => ‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val)).const_mul
      ((2 : ℝ) ^ (p.val - 1))
  have he := integral_mono_ae (PParabolic.FunctionSpaces.Internal.Evolution.integrable_rpow_affineProfile p hbt hK u) hg
    (Filter.Eventually.of_forall fun t => rpow_affineProfile_le_step p hbt hK u t)
  rw [integral_const_mul, PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile] at he
  simpa only [smul_eq_mul, mul_assoc] using he

/-- Separating the initial endpoint leaves its mesh-weighted V energy visible. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial (p : PParabolic.Exponent) {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → E) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        (‖u 0‖ ^ p.val + 2 * ∑ k : Fin K, ‖u k.succ‖ ^ p.val) := by
  have hbal : (∑ k : Fin K, ‖u k.castSucc‖ ^ p.val) + ‖u (Fin.last K)‖ ^ p.val =
      ‖u 0‖ ^ p.val + ∑ k : Fin K, ‖u k.succ‖ ^ p.val := by
    calc
      _ = ∑ j : Fin (K + 1), ‖u j‖ ^ p.val := (Fin.sum_univ_castSucc _).symm
      _ = _ := Fin.sum_univ_succ _
  have hlast := Real.rpow_nonneg (norm_nonneg (u (Fin.last K))) p.val
  have hs : (∑ k : Fin K, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val)) ≤
      ‖u 0‖ ^ p.val + 2 * ∑ k : Fin K, ‖u k.succ‖ ^ p.val := by
    rw [Finset.sum_add_distrib]
    linarith only [hbal, hlast]
  exact (Wiener.Evolution.integral_rpow_affineProfile_le_adjacent p hbt hK u).trans
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le))


/-- Every actual continuous linear map commutes with the whole affine interpolation. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    L (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t) = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (fun k => L (u k)) t := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, map_add, map_sum, map_smul, map_sub]

end Wiener.Evolution
end

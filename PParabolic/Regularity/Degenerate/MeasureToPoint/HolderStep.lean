/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.IterationSlices
public import PParabolic.Analysis.ConjugateExponent
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! The lower-level gap and Hölder step. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

/-- Holder on the lower-level set, with its actual measure factor. -/
theorem _root_.PParabolic.Regularity.Internal.lower_set_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (q : PParabolic.Exponent) (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (A B : Set α) (hB : NullMeasurableSet B μ) (hBA : B ⊆ A)
    (δ : ℝ) (hδ : ∀ x ∈ B, δ ≤ f x) :
    ENNReal.ofReal δ * μ B ≤
      (∫⁻ x, ‖f x‖ₑ ^ q.val ∂μ) ^ (1/q.val) * μ A ^ (1-1/q.val) := by
  have hlow : ∀ᵐ x ∂μ.restrict B, ENNReal.ofReal δ ≤ ‖f x‖ₑ := by
    filter_upwards [ae_restrict_mem₀ hB] with x hx
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hδ x hx).trans (le_abs_self _))
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A)
    q.real_holder_conjugate (hf.mono_measure Measure.restrict_le_self).enorm
    (aemeasurable_const : AEMeasurable (fun _ : α => (1:ℝ≥0∞)) (μ.restrict A))
  have he : 1/q.conjugate = 1-1/q.val := by
    dsimp only [PParabolic.Exponent.conjugate]
    field_simp [q.pos.ne',(sub_pos.mpr q.one_lt).ne']
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,
    Measure.restrict_apply_univ,one_mul,he] at hH
  calc
    ENNReal.ofReal δ*μ B = ∫⁻ _x in B, ENNReal.ofReal δ ∂μ := by
      simp only [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in B, ‖f x‖ₑ ∂μ := lintegral_mono_ae hlow
    _ ≤ ∫⁻ x in A, ‖f x‖ₑ ∂μ :=
      lintegral_mono' (Measure.restrict_mono_set μ hBA) le_rfl
    _ ≤ _ := hH.trans (mul_le_mul'
      (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl)
        (div_nonneg zero_le_one q.pos.le)) le_rfl)

end Wiener
namespace Wiener.LocalEnergy.Degenerate

private theorem measureToPointNestedCylinder_succ_subset {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p (j+1) ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j := by
  have hR := mul_le_mul_of_nonneg_left
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_antitone (Nat.le_succ j)) hr.le
  have hpos : 0 ≤ r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1) :=
    mul_nonneg hr.le (le_trans (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j+1)).1)
  have hpow : Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)) p.val ≤
      Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val := Real.rpow_le_rpow hpos hR p.pos.le
  intro y hy
  exact ⟨fun i => (hy.1 i).trans_le hR,by linarith only [hy.2.1,hpow],hy.2.2⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointLowSet_succ_subset {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r M a : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (ha : a ≤ 1) (u : PParabolic.Space n × ℝ → ℝ) (μ : ℝ) (j : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1) ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j := by
  intro y hy
  exact ⟨Wiener.LocalEnergy.Degenerate.measureToPointNestedCylinder_succ_subset p x₀ t₀ hr j hy.1,
    hy.2.trans_le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel_antitone hM ha (Nat.le_succ j))⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointTruncation_ge_gap {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ r μ M a : ℝ) (u ζ : PParabolic.Space n × ℝ → ℝ) (j : ℕ)
    (hone : ∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p (j+1), ζ y = 1) :
    ∀ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a (j+1),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a (j+1) ≤
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u ζ μ M a j p y := by
  intro y hy
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation]
  have honepow : Real.rpow (1:ℝ) (max p.val 2/min p.val 2) = 1 := Real.one_rpow _
  rw [hone y hy.1,honepow,one_mul]
  apply le_max_of_le_left
  linarith only [hy.2]

end Wiener.LocalEnergy.Degenerate

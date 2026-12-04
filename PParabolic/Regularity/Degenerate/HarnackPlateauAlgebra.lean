/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedOscillationScalarChoices
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- The correction in the actual initial Harnack estimate has exactly the
source intrinsic scaling. -/
private theorem degenerate_harnack_correction {p : PParabolic.Exponent} (hp : 2 < p.val)
    {C1 K R ω : ℝ} (hC1 : 0 < C1) (hK : 0 < K) (hR : 0 < R) (hω : 0 < ω) :
    (C1*R^p.val/(K*ω^(2-p.val)*R^p.val))^(1/(p.val-2)) =
      (C1/K)^(1/(p.val-2))*ω := by
  have hexp : p.val-2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hpR : R^p.val ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hpω : ω^(2-p.val) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
  have hneg : ω^(p.val-2) = (ω^(2-p.val))⁻¹ := by
    rw [show p.val-2 = -(2-p.val) by ring,Real.rpow_neg hω.le]
  have hin : C1*R^p.val/(K*ω^(2-p.val)*R^p.val) = (C1/K)*ω^(p.val-2) := by
    rw [hneg]
    field_simp
  rw [hin,Real.mul_rpow (div_pos hC1 hK).le (Real.rpow_nonneg hω.le _)]
  have hcancel : (ω^(p.val-2))^(1/(p.val-2)) = ω := by
    rw [← Real.rpow_mul hω.le]
    rw [show (p.val-2)*(1/(p.val-2)) = 1 by field_simp,Real.rpow_one]
  rw [hcancel]

/-- The source Harnack correction is absorbed before data are selected. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_harnack_correction_le {p : PParabolic.Exponent} (hp : 2 < p.val)
    {C1 K R ω : ℝ} (hC1 : 0 < C1) (hK : 0 < K) (hR : 0 < R) (hω : 0 < ω)
    (hchoice : (C1/K)^(1/(p.val-2)) ≤ 1/4) :
    (C1*R^p.val/(K*ω^(2-p.val)*R^p.val))^(1/(p.val-2)) ≤ ω/4 := by
  rw [Wiener.LocalEnergy.Weak.degenerate_harnack_correction hp hC1 hK hR hω]
  simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hchoice hω.le

/-- The extended-real Harnack inequality implies the literal almost-everywhere
plateau after the source's quarter-omega correction absorption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_plateau_of_harnack_estimate {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v : α → ℝ) {A corr C2 ω : ℝ}
    (hC2 : 0 < C2) (hA : ω/2 ≤ A) (hcorr : corr ≤ ω/4)
    (hest : (A : EReal) ≤ (corr : EReal)+(C2 : EReal)*essInf (fun z => (v z : EReal)) μ) :
    ∀ᵐ z ∂μ,(4*C2)⁻¹*ω ≤ v z := by
  filter_upwards [ae_essInf_le (μ := μ) (f := fun z => (v z : EReal))] with z hz
  have hmul := mul_le_mul_of_nonneg_left hz (show (0 : EReal) ≤ (C2 : EReal) by
    exact_mod_cast hC2.le)
  have he : (A : EReal) ≤ ((corr+C2*v z : ℝ) : EReal) := by
    rw [EReal.coe_add,EReal.coe_mul]
    exact hest.trans (add_le_add le_rfl hmul)
  have hr := EReal.coe_le_coe_iff.mp he
  apply (mul_le_mul_iff_right₀ hC2).mp
  have hid : C2*((4*C2)⁻¹*ω) = ω/4 := by field_simp
  rw [hid]
  linarith only [hA,hcorr,hr]

/-- Full source value-Lp membership supplies one common set of genuine good
slices for all smaller spatial balls, with the source extended-power average. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_degenerate_local_good_slice {n : ℕ} {p : PParabolic.Exponent}
    (x0 : PParabolic.Space n) {R b T : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) b T v G) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),∀ r : ℝ,0 < r → r < 8*R →
      MemLp (fun x => v (x,t)) p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
        ∫⁻ a in Ioo (t-h) (t+h),∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r,
          ENNReal.ofReal (|v (x,a)-v (x,t)|^p.val)) (𝓝[>] 0) (𝓝 0) := by
  let : Fact (p.q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have hbD : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) := by
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.FunctionSpaces.Internal.poincareBall,PParabolic.Analysis.spatialLength_eq_norm] using PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (8*R)
  let : IsFiniteMeasure (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R))) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Hot.ae_strong_time_average_on_product
    (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R))) p b T v hE.value_memLp
  filter_upwards [hg] with t ht
  intro r _hr hrR
  have hsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) := fun _ hx => hx.trans hrR
  refine ⟨ht.1.mono_measure (Measure.restrict_mono hsub le_rfl),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht.2
  · intro h
    exact bot_le
  · intro h
    apply mul_le_mul_right
    apply lintegral_mono
    intro a
    exact lintegral_mono_set hsub

end Wiener.LocalEnergy.Weak

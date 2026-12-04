/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.Estimate
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! Literal finite spatial averages from the original bounded source data. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate
open Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (t : ℝ) : ℝ :=
  (volume (PParabolic.euclideanBall (n := n) 2)).toReal⁻¹ *
    ∫ x, v (x, t) ∂volume.restrict (PParabolic.euclideanBall 2)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  essSup (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage v) (volume.restrict (Ioo (0 : ℝ) 1))

/-- The spatial integral and the real time essential supremum are genuine:
all finiteness, measurability and conditional boundedness follow from the source. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_average_bounds {n : ℕ} {p : PParabolic.Exponent}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {M : ℝ}
    (H : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall 2) 0 1 v g)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
      1 ≤ v y ∧ v y ≤ M) :
    AEStronglyMeasurable (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage v) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    1 ≤ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v ∧ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v ≤ M ∧
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      Integrable (fun x => v (x,t)) (volume.restrict (PParabolic.euclideanBall 2)) ∧
      (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall 2), 1 ≤ v (x,t) ∧ v (x,t) ≤ M) ∧
      (∫ x, v (x,t) ∂volume.restrict (PParabolic.euclideanBall 2)) ≤
        (volume (PParabolic.euclideanBall (n := n) 2)).toReal * PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v := by
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall 2)
  let nu : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let V := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0:ℝ) < 2)).ne'
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (mu.prod nu) := inferInstance
  have hi : Integrable v (mu.prod nu) := by
    have hpow := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power (mu := mu.prod nu) H.value_aestronglyMeasurable hrange (1:ℝ)
    simpa only [Real.rpow_one] using hpow
  have hs : ∀ᵐ t ∂nu, ∀ᵐ x ∂mu, 1 ≤ v (x,t) ∧ v (x,t) ≤ M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrange
  have hm : AEStronglyMeasurable (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage v) nu :=
    hi.integral_prod_right.aestronglyMeasurable.const_mul _
  have havg : ∀ᵐ t ∂nu, 1 ≤ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage v t ∧ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.spatialAverage v t ≤ M := by
    filter_upwards [hi.prod_left_ae, hs] with t hit hrt
    have hlo := integral_mono_ae (integrable_const (1:ℝ)) hit (hrt.mono (fun _ hx => hx.1))
    have hhi := integral_mono_ae hit (integrable_const M) (hrt.mono (fun _ hx => hx.2))
    have hconst (c : ℝ) : (∫ _x, c ∂mu) = V*c := by
      simp only [integral_const, smul_eq_mul, mu, Measure.real,
        Measure.restrict_apply_univ, V]
    rw [hconst] at hlo hhi
    constructor
    · change 1 ≤ V⁻¹ * _
      exact (le_inv_mul_iff₀ hV).mpr (by simpa only [mul_one] using hlo)
    · change V⁻¹ * _ ≤ M
      exact (inv_mul_le_iff₀ hV).mpr hhi
  have hnu : nu ≠ 0 := by
    intro hz
    have hz' := Measure.restrict_eq_zero.mp hz
    norm_num [Real.volume_Ioo] at hz'
  have hb := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_bounds_of_bounded hnu
    (havg.mono (fun _ hx => hx.1)) (havg.mono (fun _ hx => hx.2))
  refine ⟨hm, hb.1, hb.2.1, ?_⟩
  filter_upwards [hi.prod_left_ae, hs, hb.2.2] with t hit hrt hat
  refine ⟨hit, hrt, ?_⟩
  exact (inv_mul_le_iff₀ hV).mp hat

/-- The d=1 moment of the literal localized state is controlled by A,
without any supplied mass hypothesis. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_localized_mass {n : ℕ} {p : PParabolic.Exponent}
    {v phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {M : ℝ}
    (H : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall 2) 0 1 v g)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
      1 ≤ v y ∧ v y ≤ M)
    {U : Set (PParabolic.Space n)} (hU : U ⊆ PParabolic.euclideanBall 2)
    {nu : Measure ℝ} (hnu : nu ≤ volume.restrict (Ioo (0 : ℝ) 1))
    (hphi : ∀ y, 0 ≤ phi y ∧ phi y ≤ 1) :
    essSup (fun t => ∫⁻ x in U, ‖v (x,t)*phi (x,t)‖ₑ ^ (1:ℝ)) nu ≤
      ENNReal.ofReal ((volume (PParabolic.euclideanBall (n := n) 2)).toReal * PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v) := by
  have hb := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_average_bounds H hrange
  apply essSup_le_of_ae_le _
  filter_upwards [ae_mono hnu hb.2.2.2] with t ht
  have hmu : volume.restrict U ≤ volume.restrict (PParabolic.euclideanBall (n := n) 2) :=
    Measure.restrict_mono_set volume hU
  calc
    _ ≤ ∫⁻ x in U, ENNReal.ofReal (v (x,t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_mono hmu ht.2.1] with x hx
      rw [ENNReal.rpow_one, Real.enorm_eq_ofReal
        (mul_nonneg (zero_le_one.trans hx.1) (hphi (x,t)).1)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (zero_le_one.trans hx.1) (hphi (x,t)).2)
    _ ≤ ∫⁻ x in PParabolic.euclideanBall 2, ENNReal.ofReal (v (x,t)) :=
      lintegral_mono' hmu le_rfl
    _ = ENNReal.ofReal (∫ x in PParabolic.euclideanBall 2, v (x,t)) :=
      (ofReal_integral_eq_lintegral_ofReal ht.1
        (ht.2.1.mono (fun _ hx => zero_le_one.trans hx.1))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ht.2.2

end Wiener.LocalEnergy.Upper.Degenerate

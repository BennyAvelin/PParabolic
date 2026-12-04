/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Extension
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The literal power time primitive of the actual Steklov regularization,
specialized internally from its original scalar source data. -/

public section
noncomputable section

open Set MeasureTheory Filter

namespace Wiener.LocalEnergy.Power

/-- The forward average retains both original state bounds at every interior
time. These are bounds for the average, not an all-time original representative. -/
private theorem movingTimeAverage_mem_Icc {f : ℝ → ℝ} {a b h M t : ℝ}
    (hf : LocallyIntegrable f volume) (hh : 0 < h)
    (hbounds : ∀ᵐ s ∂volume.restrict (Icc a (b + h)), 1 ≤ f s ∧ f s ≤ M)
    (ht : t ∈ Icc a b) : PParabolic.Analysis.Internal.movingTimeAverage h f t ∈ Icc 1 M := by
  have him : IntervalIntegrable f volume t (t + h) :=
    intervalIntegrable_iff.mpr
      ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hset : Icc t (t + h) ⊆ Icc a (b + h) :=
    fun s hs => ⟨ht.1.trans hs.1, hs.2.trans (add_le_add ht.2 le_rfl)⟩
  have hw : ∀ᵐ s ∂volume.restrict (Icc t (t + h)), 1 ≤ f s ∧ f s ≤ M :=
    ae_mono (Measure.restrict_mono hset le_rfl) hbounds
  have hl := intervalIntegral.integral_mono_ae_restrict (le_add_of_nonneg_right hh.le)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume t (t+h))
    him (hw.mono fun _ hx => hx.1)
  have hu := intervalIntegral.integral_mono_ae_restrict (le_add_of_nonneg_right hh.le)
    him (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) volume t (t+h))
    (hw.mono fun _ hx => hx.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_one] at hl hu
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh t t
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] at heq
  rw [heq]
  constructor
  · calc
      1 = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hh.le)
  · calc
      _ ≤ h⁻¹ * (h * M) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hh.le)
      _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

/-- The source power test and primitive are produced from the bounded positive
original scalar profile. This retains the actual upper-time boundary term and
allows an arbitrary absolutely continuous temporal weight. -/
private theorem integral_steklov_power_time_of_bottom_zero
    {f q : ℝ → ℝ} {a b h eps M : ℝ}
    (hf : LocallyIntegrable f volume) (hab : a ≤ b) (hh : 0 < h) (heps : 0 < eps)
    (hbounds : ∀ᵐ s ∂volume.restrict (Icc a (b + h)), 1 ≤ f s ∧ f s ≤ M)
    (hq : AbsolutelyContinuousOnInterval q a b) (hqa : q a = 0) :
    IntervalIntegrable (fun t => (h⁻¹ * (f (t+h) - f t)) *
      PParabolic.Analysis.Internal.movingTimeAverage h f t ^ eps * q t) volume a b ∧
    (∫ t in a..b, (h⁻¹ * (f (t+h) - f t)) *
      PParabolic.Analysis.Internal.movingTimeAverage h f t ^ eps * q t) =
      (PParabolic.Analysis.Internal.movingTimeAverage h f b ^ (1 + eps) / (1 + eps)) * q b -
      ∫ t in a..b, (PParabolic.Analysis.Internal.movingTimeAverage h f t ^ (1 + eps) / (1 + eps)) * deriv q t := by
  have hrange {t : ℝ} (ht : t ∈ Icc a b) : PParabolic.Analysis.Internal.movingTimeAverage h f t ∈ Icc 1 M :=
    movingTimeAverage_mem_Icc hf hh hbounds ht
  have hM : 1 ≤ M := (hrange (left_mem_Icc.mpr hab)).1.trans
    (hrange (left_mem_Icc.mpr hab)).2
  obtain ⟨J, G, A, hJ, hG, _, _, _, _, hagree⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension heps hM
  have hJderiv : deriv J = G := funext (fun s => (hJ s).deriv)
  have hJc1 : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hJ s).differentiableAt, hJderiv.symm ▸ hG.continuous⟩
  have heq {t : ℝ} (ht : t ∈ Icc a b) :
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) = PParabolic.Analysis.Internal.movingTimeAverage h f t ^ eps := by
    rw [hJderiv]
    exact (hagree _ (hrange ht)).2.1
  have hJeq {t : ℝ} (ht : t ∈ Icc a b) :
      J (PParabolic.Analysis.Internal.movingTimeAverage h f t) = PParabolic.Analysis.Internal.movingTimeAverage h f t ^ (1 + eps) / (1 + eps) :=
    (hagree _ (hrange ht)).1
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.intervalIntegrable_steklov_nonlinear_time hf hJc1 hh hq
  have hi' : IntervalIntegrable (fun t => (h⁻¹ * (f (t+h) - f t)) *
      PParabolic.Analysis.Internal.movingTimeAverage h f t ^ eps * q t) volume a b := by
    apply hi.congr
    intro t ht
    have ht := uIoc_subset_uIcc ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [heq ht]
  refine ⟨hi', ?_⟩
  have hid := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time_of_bottom_zero hf hJc1 hh hq hqa
  rw [hJeq (right_mem_Icc.mpr hab)] at hid
  have hleft : (∫ t in a..b, (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * q t) =
      ∫ t in a..b, (h⁻¹ * (f (t+h) - f t)) * PParabolic.Analysis.Internal.movingTimeAverage h f t ^ eps * q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [heq ht]
  have hright : (∫ t in a..b, J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv q t) =
      ∫ t in a..b, (PParabolic.Analysis.Internal.movingTimeAverage h f t ^ (1 + eps) / (1 + eps)) * deriv q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [hJeq ht]
  rwa [hleft, hright] at hid

end Wiener.LocalEnergy.Power

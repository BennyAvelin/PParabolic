/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Coefficients
public import PParabolic.Regularity.Power.Passage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Terminal Lebesgue-time passage to the complete cylinder and literal
essential supremum, followed by the exact source epsilon-factor algebra. -/

public section
noncomputable section

open MeasureTheory Set Filter

namespace Wiener.LocalEnergy.Power

/-- An AE bound on initial-segment integrals reaches the full upper endpoint
by continuity of the actual primitive. No trace of the original state is used. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integral_full_le_of_ae_initial_integral_le {F : ℝ → ℝ} {a b B : ℝ}
    (hab : a < b) (hF : IntervalIntegrable F volume a b)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioo a b), (∫ t in a..s, F t) ≤ B) :
    (∫ t in a..b, F t) ≤ B := by
  have hcont : ContinuousOn (fun s => ∫ t in a..s, F t) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
  have hsmall := hcont.mono Ioo_subset_Icc_self
  have heq : (fun s => min (∫ t in a..s, F t) B) =ᵐ[volume.restrict (Ioo a b)]
      fun s => ∫ t in a..s, F t := hbound.mono (fun _ hs => min_eq_left hs)
  have hall := Measure.eqOn_open_of_ae_eq heq isOpen_Ioo
    (hsmall.inf continuousOn_const) hsmall
  have hle (s : ℝ) (hs : s ∈ Ioo a b) : (∫ t in a..s, F t) ≤ B := by
    exact (hall hs).symm.trans_le (min_le_right _ _)
  apply le_on_closure hle
  · simpa only [closure_Ioo hab.ne] using hcont
  · exact continuousOn_const
  · rw [closure_Ioo hab.ne]
    exact right_mem_Icc.mpr hab.le

/-- The two scalar bounds implied by the regularized-and-limited terminal
inequality, with its actual epsilon weights. This is a scalar passage lemma;
the weak PDE must produce that terminal inequality internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.terminal_power_energy_bounds {E F : ℝ → ℝ} {a b eps B : ℝ}
    (hab : a < b) (heps : 0 < eps) (hF : IntervalIntegrable F volume a b)
    (hF0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ F t)
    (hE0 : ∀ᵐ s ∂volume.restrict (Ioo a b), 0 ≤ E s)
    (hterminal : ∀ᵐ s ∂volume.restrict (Ioo a b),
      E s / (1 + eps) + (eps / 2) * (∫ t in a..s, F t) ≤ B) :
    (∀ᵐ s ∂volume.restrict (Ioo a b), E s ≤ (1 + eps) * B) ∧
      (∫ t in a..b, F t) ≤ (2 / eps) * B := by
  have hden : 0 < 1 + eps := by linarith only [heps]
  have hhalf : 0 < eps / 2 := div_pos heps (by norm_num)
  have hsegment {s : ℝ} (hs : s ∈ Ioo a b) : 0 ≤ ∫ t in a..s, F t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hs.1.le
    exact ae_mono (Measure.restrict_mono
      (show Icc a s ⊆ Icc a b from fun _ ht => ⟨ht.1, ht.2.trans hs.2.le⟩) le_rfl) hF0
  constructor
  · filter_upwards [hterminal, ae_restrict_mem measurableSet_Ioo] with s ht hs
    have he : E s / (1 + eps) ≤ B :=
      (le_add_of_nonneg_right (mul_nonneg hhalf.le (hsegment hs))).trans ht
    simpa only [mul_comm B (1 + eps)] using (div_le_iff₀ hden).mp he
  · apply PParabolic.Regularity.Internal.LocalEnergy.Power.integral_full_le_of_ae_initial_integral_le hab hF
    filter_upwards [hterminal, hE0] with s ht h0
    have hprincipal : (eps / 2) * (∫ t in a..s, F t) ≤ B :=
      (le_add_of_nonneg_left (div_nonneg h0 hden.le)).trans ht
    have hdiv : (∫ t in a..s, F t) ≤ B / (eps / 2) :=
      (le_div_iff₀ hhalf).mpr (by simpa only [mul_comm] using hprincipal)
    have heq : B / (eps / 2) = (2 / eps) * B := by field_simp
    rwa [heq] at hdiv

/-- The exact source essential supremum and full-cylinder term follow from
the AE terminal inequality, with the explicit source epsilon coefficient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.terminal_power_energy_add_le {E F : ℝ → ℝ} {a b p eps C P Q : ℝ}
    (hab : a < b) (hp : 2 ≤ p) (heps : 0 < eps) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hF : IntervalIntegrable F volume a b)
    (hF0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ F t)
    (hE0 : ∀ᵐ s ∂volume.restrict (Ioo a b), 0 ≤ E s)
    (hterminal : ∀ᵐ s ∂volume.restrict (Ioo a b),
      E s / (1 + eps) + (eps / 2) * (∫ t in a..s, F t) ≤
        C * eps ^ (1 - p) * P + (p / (1 + eps)) * Q) :
    essSup E (volume.restrict (Ioo a b)) + (∫ t in a..b, F t) ≤
      (3 * C + 3 * p) * ((1 + eps) ^ p / (min 1 eps) ^ p) * (P + Q) := by
  have hmu : volume.restrict (Ioo a b) ≠ 0 := by
    intro hz
    have hzero := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo] at hzero
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hzero
  let : NeZero (volume.restrict (Ioo a b)) := ⟨hmu⟩
  obtain ⟨he, hg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.terminal_power_energy_bounds hab heps hF hF0 hE0 hterminal
  have hsup := essSup_le_of_ae_le _ he
    (isCoboundedUnder_le_of_eventually_le (ae (volume.restrict (Ioo a b))) hE0)
  have hden : 1 + eps ≠ 0 := ne_of_gt (by linarith only [heps])
  have hEP : (1 + eps) * (C * eps ^ (1 - p) * P + p / (1 + eps) * Q) =
      (1 + eps) * C * eps ^ (1 - p) * P + p * Q := by field_simp
  have hscale : eps ^ (1 - p) / eps = eps ^ (-p) := by
    calc
      _ = eps ^ (1 - p) / eps ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = eps ^ ((1 - p) - 1) := (Real.rpow_sub heps _ _).symm
      _ = _ := by congr 1; ring
  have hGP : (2 / eps) * (C * eps ^ (1 - p) * P + p / (1 + eps) * Q) =
      2 * C * eps ^ (-p) * P + 2 * p * (eps * (1 + eps))⁻¹ * Q := by
    calc
      _ = 2 * C * (eps ^ (1 - p) / eps) * P +
          2 * p * (eps * (1 + eps))⁻¹ * Q := by rw [mul_inv_rev]; ring
      _ = _ := by rw [hscale]
  rw [hEP] at hsup
  rw [hGP] at hg
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.absorbed_energy_add_le hp heps hC hP hQ hsup hg

end Wiener.LocalEnergy.Power

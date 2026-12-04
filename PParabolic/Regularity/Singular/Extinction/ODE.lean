/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

/-! The literal singular amplitude solves the source ODE across its zero continuation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement
private theorem hasDerivAt_positive_rpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0) ^ q)
      (q * (max s 0) ^ (q - 1)) s := by
  apply hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (g := fun x : ℝ => q * (max x 0) ^ (q - 1)) (y := s)
  · intro y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have he : (fun x : ℝ => (max x 0) ^ q) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hy] with x hx
        rw [max_eq_right hx.le, Real.zero_rpow (by linarith : q ≠ 0)]
      have hD := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he
      simpa only [max_eq_right hy.le, Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero] using hD
    · have he : (fun x : ℝ => (max x 0) ^ q) =ᶠ[𝓝 y] fun x => x ^ q := by
        filter_upwards [eventually_gt_nhds hy] with x hx
        rw [max_eq_left hx.le]
      simpa only [max_eq_left hy.le] using
        (Real.hasDerivAt_rpow_const (Or.inl hy.ne') :
          HasDerivAt (fun x : ℝ => x ^ q) (q * y ^ (q-1)) y).congr_of_eventuallyEq he
  · exact (continuous_id.max continuous_const).continuousAt.rpow_const (Or.inr (by linarith))
  · exact continuousAt_const.mul
      ((continuous_id.max continuous_const).continuousAt.rpow_const (Or.inr (sub_pos.mpr hq).le))

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_ode (p : PParabolic.Exponent) (hp : p.val < 2) (M k A c t : ℝ)
    (hM : 0 < M) (hk : 0 < k) (hA : 0 ≤ A) :
    HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c)
      (-(k / M) * PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c t ^ (p.val - 1)) t := by
  have hr : 0 < 2 - p.val := sub_pos.mpr hp
  have hr1 : 2 - p.val < 1 := by linarith only [p.one_lt]
  have hq : 1 < 1 / (2 - p.val) := (one_lt_div hr).mpr hr1
  let L : ℝ → ℝ := fun s => A ^ (2-p.val) - (2-p.val) * k * (s-c) / M
  have hL : HasDerivAt L (-((2-p.val)*k/M)) t := by
    simpa only [L, Pi.sub_def, id_eq, mul_one, zero_sub] using (hasDerivAt_const t (A ^ (2-p.val))).sub
      (((hasDerivAt_id t).sub_const c).const_mul ((2-p.val)*k) |>.div_const M)
  have hd := (Wiener.LocalEnergy.Singular.hasDerivAt_positive_rpow hq (L t)).comp t hL
  change HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c) _ t at hd
  convert hd using 1
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude
  rw [← Real.rpow_mul (le_max_right (L t) 0)]
  have hexp : (1 / (2-p.val)) * (p.val-1) = 1 / (2-p.val) - 1 := by
    field_simp
    ring
  rw [hexp]
  field_simp



theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg (p : PParabolic.Exponent) (hp : p.val < 2) (M k A : ℝ)
    (hM : 0 < M) (hk : 0 < k) (hA : 0 ≤ A) (c t : ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c t :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous (p : PParabolic.Exponent) (hp : p.val < 2) (M k A : ℝ)
    (hM : 0 < M) (hk : 0 < k) (hA : 0 ≤ A) (c : ℝ) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c) :=
  continuous_iff_continuousAt.mpr fun t =>
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_ode p hp M k A c t hM hk hA).continuousAt

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_initial (p : PParabolic.Exponent) (hp : p.val < 2) (M k A : ℝ)
    (hM : 0 < M) (hk : 0 < k) (hA : 0 ≤ A) (c : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c c = A := by
  have hr : 2 - p.val ≠ 0 := (sub_pos.mpr hp).ne'
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude
  rw [sub_self, mul_zero, zero_div, sub_zero,
    max_eq_left (Real.rpow_nonneg hA _), ← Real.rpow_mul hA]
  rw [mul_one_div_cancel hr, Real.rpow_one]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_zero_after (p : PParabolic.Exponent) (hp : p.val < 2) (M k A : ℝ)
    (hM : 0 < M) (hk : 0 < k) (hA : 0 ≤ A) (c t : ℝ)
    (ht : c + M * A ^ (2 - p.val) / ((2 - p.val) * k) ≤ t) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp M k A hM hk hA c t = 0 := by
  have hr : 0 < 2 - p.val := sub_pos.mpr hp
  have hrate : 0 < (2 - p.val) * k := mul_pos hr hk
  have hdelay : M * A ^ (2 - p.val) ≤ ((2 - p.val) * k) * (t - c) := by
    have h := (div_le_iff₀ hrate).mp (show M * A ^ (2-p.val) / ((2-p.val)*k) ≤ t-c by
      linarith only [ht])
    simpa only [mul_comm] using h
  have hbase : A ^ (2 - p.val) - (2 - p.val) * k * (t - c) / M ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ hM).mpr (by simpa only [mul_comm] using hdelay))
  unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude
  rw [max_eq_right hbase, Real.zero_rpow (one_div_pos.mpr hr).ne']
end Wiener.LocalEnergy.Singular


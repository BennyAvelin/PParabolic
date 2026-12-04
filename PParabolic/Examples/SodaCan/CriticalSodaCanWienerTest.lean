/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import Mathlib.Tactic
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Wiener.Sufficiency

private theorem soda_can_radius_power_identity (p : PParabolic.Exponent) (j : ℕ)
    (q : ℝ) (hq : 0 < q) :
    PParabolic.intrinsicRadius p j q hq ^ p.val =
      q ^ (p.val - 2) * PParabolic.intrinsicTime j := by
  have hflip : q ^ (p.val - 2) * q ^ (2 - p.val) = 1 := by
    calc
      q ^ (p.val - 2) * q ^ (2 - p.val) =
          q ^ ((p.val - 2) + (2 - p.val)) := (Real.rpow_add hq _ _).symm
      _ = 1 := by rw [show (p.val - 2) + (2 - p.val) = 0 by ring,
        Real.rpow_zero]
  calc
    PParabolic.intrinsicRadius p j q hq ^ p.val =
        (q ^ (p.val - 2) * q ^ (2 - p.val)) *
          PParabolic.intrinsicRadius p j q hq ^ p.val := by rw [hflip, one_mul]
    _ = q ^ (p.val - 2) *
        (q ^ (2 - p.val) * PParabolic.intrinsicRadius p j q hq ^ p.val) := by ring
    _ = q ^ (p.val - 2) * PParabolic.intrinsicTime j := by
      rw [(PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.2]

/-- Critical l=p geometry: the prescribed q0 makes every intrinsic ball fit
under the soda-can profile. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_critical_q0 {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (theta a Cstar : ℝ)
    (htheta : 0 < theta) (ha : 0 < a) (hCstar : 0 < Cstar) :
    ∃ q0 : ℝ, ∃ hq0 : 0 < q0,
      q0 = min
        (PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
          (by norm_num) (by norm_num) hCstar * a)
        (theta ^ (-1 / (p.val - 2))) ∧
      q0 ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ∧
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ≤ a ∧
      ∀ j : ℕ, 1 ≤ j →
        theta * PParabolic.intrinsicRadius p j q0 hq0 ^ p.val =
          theta * (q0 ^ (p.val - 2) * PParabolic.intrinsicTime j) ∧
        theta * PParabolic.intrinsicRadius p j q0 hq0 ^ p.val ≤ PParabolic.intrinsicTime j := by
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 2) Cstar hn p.one_lt hpn
    (by norm_num) (by norm_num) hCstar
  let q0 := min
    (PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
      (by norm_num) (by norm_num) hCstar * a)
    (theta ^ (-1 / (p.val - 2)))
  have hq0 : 0 < q0 := by
    dsimp [q0]
    apply lt_min
    · exact mul_pos heta.2.1 ha
    · exact Real.rpow_pos_of_pos htheta _
  have hqeta : q0 ≤
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a :=
    (min_le_left _ _)
  have heta_le :
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ≤ a := by
    have hη : PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar ≤ 1 / 2 := heta.2.2
    nlinarith [ha]
  have hqbound : q0 ≤ theta ^ (-1 / (p.val - 2)) := min_le_right _ _
  have hpminus : 0 < p.val - 2 := by linarith
  have hqpow : q0 ^ (p.val - 2) ≤
      (theta ^ (-1 / (p.val - 2))) ^ (p.val - 2) :=
    Real.rpow_le_rpow hq0.le hqbound hpminus.le
  have hpowid :
      (theta ^ (-1 / (p.val - 2))) ^ (p.val - 2) = theta⁻¹ := by
    calc
      (theta ^ (-1 / (p.val - 2))) ^ (p.val - 2) =
          theta ^ ((-1 / (p.val - 2)) * (p.val - 2)) :=
        (Real.rpow_mul htheta.le _ _).symm
      _ = theta ^ (-1 : ℝ) := by
        congr 1
        field_simp [ne_of_gt hpminus]
      _ = theta⁻¹ := Real.rpow_neg_one theta
  refine ⟨q0, hq0, rfl, hqeta, heta_le, ?_⟩
  intro j _hj
  have hrad := Wiener.Examples.soda_can_radius_power_identity p j q0 hq0
  constructor
  · rw [hrad]
  · rw [hrad]
    have htime := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q0 hq0).1
    calc
      theta * (q0 ^ (p.val - 2) * PParabolic.intrinsicTime j) =
          (theta * q0 ^ (p.val - 2)) * PParabolic.intrinsicTime j := by ring
      _ ≤ 1 * PParabolic.intrinsicTime j := by
        apply mul_le_mul_of_nonneg_right _ htime.le
        calc
          theta * q0 ^ (p.val - 2) ≤ theta * theta⁻¹ :=
            mul_le_mul_of_nonneg_left (hqpow.trans_eq hpowid) htheta.le
          _ = 1 := by field_simp [ne_of_gt htheta]
      _ = PParabolic.intrinsicTime j := by ring

end Wiener.Examples

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.SingularPowerTerms
import PParabolic.Examples.BallBand.Admissibility
import PParabolic.Examples.BallBand.RadialWeak
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency MeasureTheory Set

/-- The ratio-admissibility statement at sigma = 1/8, using the radial profile's
weak equation and local Sobolev regularity. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) :
    PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput hn p hp C beta hC := by
  unfold PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput
  intro T hT a ha j hj
  dsimp only
  intro _hqEtaOuter hqEta hball hK
  have hpUpper : p.val < n :=
    lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  have hneq2 : p.val ≠ 2 := ne_of_lt hp.2
  let hprofile := fun {m : ℕ} (hm : 2 ≤ m) (pp : PParabolic.Exponent)
      (hpp : 1 < pp.val) (hpm : pp.val < m)
      (rr ss gg : ℝ) (hrr : 0 < rr) (hss : 0 < ss) (hss1 : ss < 1)
      (hgg : 0 < gg) (yy : PParabolic.Space m) =>
    PParabolic.Examples.Internal.Examples.ball_band_radial_profile hm pp hpm rr ss gg hrr hss hss1 hgg yy
  have hj1 : 1 ≤ j := by omega
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
    hpUpper (by norm_num) (by norm_num) T.threshold_pos
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^
    (-1 / (2 - p.val))
  let q : ℝ := min (eta * a) (c₁ * PParabolic.intrinsicTime j ^ ((1 - p.val * beta) / (2 - p.val)))
  have hq : 0 < q := by
    have heta : 0 < eta :=
      (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt hpUpper
        (by norm_num) (by norm_num) T.threshold_pos).2.1
    have hc : 0 < c₁ := by
      dsimp [c₁]
      apply Real.rpow_pos_of_pos
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)
    have hs : 0 < PParabolic.intrinsicTime j := by
      dsimp [PParabolic.intrinsicTime]
      positivity
    dsimp [q]
    exact lt_min (mul_pos heta ha)
      (mul_pos hc (Real.rpow_pos_of_pos hs _))
  let r := PParabolic.intrinsicRadius p j q hq
  let y := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
  have hratio := PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_admissibility hprofile hn p
    hp.1 hpUpper hneq2
    (1 / 8) (by norm_num) (by norm_num) T a ha j hj1
    q hq (by simpa [q, eta, c₁, div_eq_mul_inv, one_div,
      mul_comm, mul_left_comm, mul_assoc] using hqEta) y
    (by simpa [r, y, q, eta, c₁, div_eq_mul_inv, one_div,
      mul_comm, mul_left_comm, mul_assoc] using hball)
    (by simpa [r, y, q, eta, c₁, div_eq_mul_inv, one_div,
      mul_comm, mul_left_comm, mul_assoc] using hK)
  simpa only [PParabolic.Examples.Internal.Examples.singularPowerRatioAdmissibilityClaim] using hratio

end Wiener.Examples

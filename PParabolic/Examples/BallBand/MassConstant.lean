/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Examples.BallBand.RadialProfile
import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

open MeasureTheory Wiener Wiener.LocalEnergy.Upper.Continuous.Degenerate

namespace Wiener.Examples

/-- The radial source strength fixed by the profile construction; it depends
only on the dimension, exponent, and relative ball radius.
-/
@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.g_ball_band_g {n : ℕ} (p sigma : ℝ)
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hσ : 0 < sigma) (hσ1 : sigma < 1) : ℝ :=
  Classical.choose (PParabolic.Examples.Internal.Examples.g_ball_band_choice_of_g hn hp hnp hσ hσ1)

/-- The mass constant selected from the radial profile source.
-/
@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma {n : ℕ} (p sigma : ℝ)
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hσ : 0 < sigma) (hσ1 : sigma < 1) : ℝ :=
  PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 *
    (volume (PParabolic.euclideanBall (n := n) 1)).toReal * sigma ^ n

/-- The source mass identity, including positivity and the `c_sigma`
identification. The variable `ell` represents the length `|J|`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant {n : ℕ} (p sigma : ℝ)
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hσ : 0 < sigma) (hσ1 : sigma < 1) :
    0 < PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 ∧
    0 < PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 ∧
    ∀ (r a ell : ℝ), 0 < r → 0 < a → 0 < ell → ∀ y : PParabolic.Space n,
      a ^ (p - 1) * PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 * r ^ (-p) *
          (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma * r))).toReal * ell =
        PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 *
          a ^ (p - 1) * ell * r ^ ((n : ℝ) - p) := by
  have hg : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 := by
    exact (Classical.choose_spec
      (PParabolic.Examples.Internal.Examples.g_ball_band_choice_of_g hn hp hnp hσ hσ1)).1
  have hV : 0 < (volume (PParabolic.euclideanBall (n := n) 1)).toReal := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0 : ℝ) < 1)
    rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal (0 : PParabolic.Space n) (by norm_num : (0 : ℝ) < 1)] at h
    simpa using h
  have hc : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p sigma hn hp hnp hσ hσ1 := by
    rw [PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma]
    exact mul_pos (mul_pos hg hV) (pow_pos hσ n)
  refine ⟨hg, hc, ?_⟩
  intro r a ell hr ha hell y
  have hρ : 0 < sigma * r := mul_pos hσ hr
  rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal y hρ]
  rw [PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma]
  have hrpow_nat : r ^ n = r ^ (n : ℝ) := by
    rw [← Real.rpow_natCast]
  have hsum : r ^ (-p) * r ^ (n : ℝ) = r ^ ((n : ℝ) - p) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    a ^ (p - 1) * PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 * r ^ (-p) *
        ((sigma * r) ^ n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal) * ell =
      (PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 *
          (volume (PParabolic.euclideanBall (n := n) 1)).toReal * sigma ^ n) *
        a ^ (p - 1) * ell * r ^ ((n : ℝ) - p) := by
          rw [mul_pow, hrpow_nat]
          rw [← hsum]
          ring
    _ = PParabolic.Examples.Internal.Examples.g_ball_band_g p sigma hn hp hnp hσ hσ1 *
          (volume (PParabolic.euclideanBall (n := n) 1)).toReal * sigma ^ n *
        a ^ (p - 1) * ell * r ^ ((n : ℝ) - p) := rfl


end Wiener.Examples

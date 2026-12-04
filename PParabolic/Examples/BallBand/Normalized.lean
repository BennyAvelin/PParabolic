/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.LowerBound
public import PParabolic.Capacity.IntrinsicCapacity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open MeasureTheory Set Wiener.Sufficiency
open scoped ENNReal Topology
namespace Wiener.Examples.BallBand

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile` and the ball inclusion `hball`,
the intrinsic normalization gives the ball-band capacity lower bound. The
corresponding theorem in `BallBand.Final` supplies this profile using
`ball_band_radial_profile` from `BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.g_normalized_ball_band
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 1 ≤ j)
    (q : ℝ) (hq : 0 < q) (_hqa : q ≤ a) (y : PParabolic.Space n)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
      PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) :
    let r := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.intrinsicTime j
    let hJ : Icc (-4*s) (-2*s) ⊆ Ioo (-5*s) s := by
      intro t ht
      have hs := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
      constructor <;> linarith [ht.1,ht.2]
    let d := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData T.scale r s sigma a y (-4*s) (-2*s)
      T.four_lt_scale (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1 ha hball hJ
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal / (q*r^n) ≥
      2 * PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpUpper hsigma hsigma1 *
        (a/q) ^ (p.val-1) := by
  dsimp only
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.intrinsicTime j
  let c := PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  obtain ⟨hs,hr,hidentity⟩ := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hJ : Icc (-4*s) (-2*s) ⊆ Ioo (-5*s) s := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hcap := (PParabolic.Examples.Internal.Examples.BallBand.g_ball_band staged_radial_profile hn p hpc hpUpper hneq2 sigma hsigma hsigma1).2
    T.scale r s a y (-4*s) (-2*s) T.four_lt_scale hr hs ha (by dsimp [s]; linarith) hJ hball
  have hqr : q ^ (2-p.val) * q ^ (p.val-1) = q := by
    rw [← Real.rpow_add hq, show 2-p.val+(p.val-1) = 1 by ring, Real.rpow_one]
  have hrr : r ^ p.val * r ^ ((n:ℝ)-p.val) = r^n := by
    rw [← Real.rpow_add hr, show p.val+((n:ℝ)-p.val) = (n:ℝ) by ring, Real.rpow_natCast]
  have haux : s * r ^ ((n:ℝ)-p.val) * q ^ (p.val-1) = q * r^n := by
    calc
      _ = (q ^ (2-p.val) * q ^ (p.val-1)) *
          (r ^ p.val * r ^ ((n:ℝ)-p.val)) := by
            change PParabolic.intrinsicTime j * _ * _ = _
            rw [← hidentity]
            dsimp only [r]
            ring
      _ = _ := by rw [hqr,hrr]
  have halgebra :
      c * a ^ (p.val-1) * ((-2*s)-(-4*s)) * r ^ ((n:ℝ)-p.val) / (q*r^n) =
        2*c*(a/q) ^ (p.val-1) := by
    rw [Real.div_rpow ha.le hq.le]
    apply (div_eq_iff (mul_pos hq (pow_pos hr n)).ne').mpr
    change c * a ^ (p.val-1) * ((-2*s)-(-4*s)) * r ^ ((n:ℝ)-p.val) =
      2*c*(a ^ (p.val-1) / q ^ (p.val-1))*(q*r^n)
    field_simp [(Real.rpow_pos_of_pos hq (p.val-1)).ne']
    linear_combination 2*c * haux
  rw [← halgebra]
  exact div_le_div_of_nonneg_right hcap (mul_pos hq (pow_pos hr n)).le

end Wiener.Examples.BallBand

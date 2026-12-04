/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Examples.PowerDomain.SingularPowerLowerBound
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Set

/- A proposition asserting ratio admissibility uniformly for every intrinsic
datum on the power domain. It is assumed by `singular_power_terms`. -/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) : Prop :=
  ∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.powerDomain (n := n) C beta →
  ∀ (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j),
    let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
      (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
      (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
      T.threshold_pos
    let s := PParabolic.intrinsicTime j
    let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    let q := min (eta * a) (c₁ * s ^ ((1 - p.val * beta) / (2 - p.val)))
    let hq : 0 < q := by
      have heta : 0 < eta :=
        (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
          (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
          T.threshold_pos).2.1
      have hc₁ : 0 < c₁ := by
        dsimp [c₁]
        exact Real.rpow_pos_of_pos
          (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)) _
      have hs : 0 < s := by dsimp [s, PParabolic.intrinsicTime]; positivity
      exact lt_min (mul_pos heta ha) (mul_pos hc₁ (Real.rpow_pos_of_pos hs _))
    let r := PParabolic.intrinsicRadius p j q hq
    let y := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
    let hj₁ : 1 ≤ j := by omega
    (q ≤ eta * a →
      PParabolic.Examples.Internal.Examples.singularPowerRatioAdmissibilityClaim hn p hp T a ha j hj₁ q hq r y)

/-- The two-sided singular power estimate with explicit constants. Its lower
bound assumes `singularPowerTermAdmissibilityInput`. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_terms
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta) :
    let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    let c₂ : ℝ := (C ^ p.val * 2 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    0 < c₁ ∧ 0 < c₂ ∧
    (PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput hn p hp C beta hC →
    ∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.powerDomain (n := n) C beta →
    ∀ (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j),
      let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
        (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
        (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
        T.threshold_pos
      let s := PParabolic.intrinsicTime j
      min (eta * a) (c₁ * s ^ ((1 - p.val * beta) / (2 - p.val))) ≤
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j ≤
          min a (c₂ * s ^ ((1 - p.val * beta) / (2 - p.val)))) := by
  dsimp only
  have hc₁ : 0 < (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val)) := by
    apply Real.rpow_pos_of_pos
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hc₂ : 0 < (C ^ p.val * 2 ^ (p.val * beta)) ^ (-1 / (2 - p.val)) := by
    apply Real.rpow_pos_of_pos
    exact mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨hc₁, hc₂, ?_⟩
  intro hstage T hT a ha j hj
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
    (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
    T.threshold_pos
  let s : ℝ := PParabolic.intrinsicTime j
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
  let c₂ : ℝ := (C ^ p.val * 2 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
  let q : ℝ := min (eta * a) (c₁ * s ^ ((1 - p.val * beta) / (2 - p.val)))
  have hq : 0 < q := by
    have heta : 0 < eta :=
      (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
        (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
        T.threshold_pos).2.1
    have hs : 0 < s := by dsimp [s, PParabolic.intrinsicTime]; positivity
    have hc₁' : 0 < c₁ := by dsimp [c₁]; exact hc₁
    exact lt_min (mul_pos heta ha) (mul_pos hc₁' (Real.rpow_pos_of_pos hs _))
  have hrstage := hstage T hT a ha j hj
  have hqEta : q ≤ eta * a := min_le_left _ _
  have hrstage' : PParabolic.Examples.Internal.Examples.singularPowerRatioAdmissibilityClaim hn p hp T a ha j
      (by omega) q hq (PParabolic.intrinsicRadius p j q hq)
      ((PParabolic.intrinsicRadius p j q hq / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) := by
    simpa [eta, s, c₁, q] using hrstage (by simpa [eta, q] using hqEta)
  have hlower := PParabolic.Examples.Internal.Examples.singular_power_lower_bound hn p hp C beta hC hbeta T hT a ha j hj hrstage'
  rcases hlower with ⟨_hq', _hqeta, _hradius, _hK, ⟨_hqIoc, _hcap, _hadm, hlow⟩⟩
  have hupper := PParabolic.Examples.Internal.Examples.singular_power_upper_bound hn p hp C beta hC hbeta T hT a ha j hj
  simpa [eta, s, c₁, c₂, q] using And.intro hlow hupper.2.2

end Wiener.Examples

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.CriticalRadiusGeometry
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection Set Filter
open scoped Topology

private theorem exists_tail_4_intrinsicTime_lt (t₀ : ℝ) (ht₀ : 0 < t₀) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → 4 * PParabolic.intrinsicTime j < t₀ := by
  have hlim : Tendsto (fun j : ℕ => 4 * PParabolic.intrinsicTime j) atTop (𝓝 0) := by
    simpa [PParabolic.intrinsicTime] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 4
  have hev : ∀ᶠ j : ℕ in atTop, 4 * PParabolic.intrinsicTime j < t₀ :=
    hlim.eventually (Iio_mem_nhds ht₀)
  obtain ⟨j₁, hj₁⟩ := (eventually_atTop.1 hev)
  refine ⟨max j₁ 1, by omega, ?_⟩
  intro j hj
  exact hj₁ j (le_trans (le_max_left _ _) hj)

/-
Full fixed-q divergence claim at the critical witness q.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (C _t₀ : ℝ) (hC : 0 < C)
    (T : PParabolic.IntrinsicData n p) (_hT : T.theta = Θ) (a : ℝ) (ha : 0 < a) : Prop :=
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
    (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
    (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
    T.threshold_pos
  let c₁ := (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))
  let q := min (eta * a) c₁
  let hq : 0 < q := by
    have heta : 0 < eta :=
      (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
        (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
        T.threshold_pos).2.1
    have hc₁ : 0 < c₁ := by
      dsimp [c₁]
      exact Real.rpow_pos_of_pos
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos hC _)) (by norm_num)) _
    exact lt_min (mul_pos heta ha) hc₁
  q ≤ eta * a →
  ∀ (j₀ : ℕ), 1 ≤ j₀ →
    (∀ j : ℕ, j₀ ≤ j →
      ∃ y : PParabolic.Space n,
        closure (PParabolic.Examples.euclideanBallAt y ((1 / 8 : ℝ) * PParabolic.intrinsicRadius p j q hq)) ⊆
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
        closure (PParabolic.Examples.euclideanBallAt y ((1 / 8 : ℝ) * PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq) →
    (∀ j : ℕ, j₀ ≤ j → q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j) ∧
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha)

/-- For sections inside the critical parabolic radius, the offset ball gives
a fixed positive Wiener increment on a tail. The conclusion assumes the
fixed-q divergence statement `singularPowerCriticalRadiusFixedQInput`. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_critical_radius_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘopen : IsOpen Θ)
    (hΘbounded : Bornology.IsBounded Θ)
    (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (C t₀ : ℝ) (hC : 0 < C) (ht₀ : 0 < t₀)
    (hsections : ∀ t : ℝ, -t₀ < t → t < 0 → ∀ x : PParabolic.Space n,
      (x,t) ∈ Θ → PParabolic.spatialLength x ≤ C * (-t) ^ (1 / p.val))
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = Θ) :
    ∀ (a : ℝ) (ha : 0 < a),
      PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput hn p hp Θ C t₀ hC T hT a ha →
      ∃ j₀ : ℕ,
        (∀ j : ℕ, j₀ ≤ j →
          min
            (PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
              (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
              (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
              T.threshold_pos * a)
            ((4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))) ≤
              PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j) ∧
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha) := by
  dsimp only [PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput]
  intro a ha staged_eq_g_singular_ratio_fixed_q_divergence
  have hpUpper : p.val < n := lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  obtain ⟨j₀, hj₀, hjtail⟩ := Wiener.Examples.exists_tail_4_intrinsicTime_lt t₀ ht₀
  have hcritical := PParabolic.Examples.Internal.Examples.singular_power_critical_radius_ball_inclusion hn p hp Θ hΘopen
    hΘbounded hzero C t₀ hC ht₀ hsections T hT a ha
  dsimp only at hcritical
  rcases hcritical with ⟨hq, hqeta, hgeom⟩
  let eta₀ : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
    hpUpper (by norm_num) (by norm_num) T.threshold_pos
  let c₁₀ : ℝ := (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))
  let q₀ : ℝ := min (eta₀ * a) c₁₀
  have hq₀ : 0 < q₀ := by simpa [eta₀, c₁₀, q₀] using hq
  have hqeta₀ : q₀ ≤ eta₀ * a := by simpa [eta₀, q₀] using hqeta
  have hgeometry : ∀ j : ℕ, j₀ ≤ j →
      ∃ y : PParabolic.Space n,
        closure (PParabolic.Examples.euclideanBallAt y ((1 / 8 : ℝ) * PParabolic.intrinsicRadius p j q₀ hq₀)) ⊆
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q₀ hq₀) ∧
        closure (PParabolic.Examples.euclideanBallAt y ((1 / 8 : ℝ) * PParabolic.intrinsicRadius p j q₀ hq₀)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q₀ hq₀ := by
    intro j hj
    have hjtime := hjtail j hj
    have hgeom₀ := hgeom j hjtime
    have hgeom₀' :
        C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ PParabolic.intrinsicRadius p j q₀ hq₀ / 4 ∧
        (∀ x ∈ closure (PParabolic.Examples.euclideanBallAt
          ((PParabolic.intrinsicRadius p j q₀ hq₀ / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn)
          (PParabolic.intrinsicRadius p j q₀ hq₀ / 8)),
          3 * PParabolic.intrinsicRadius p j q₀ hq₀ / 8 ≤ PParabolic.spatialLength x ∧
            PParabolic.spatialLength x ≤ 5 * PParabolic.intrinsicRadius p j q₀ hq₀ / 8) ∧
        closure (PParabolic.Examples.euclideanBallAt
          ((PParabolic.intrinsicRadius p j q₀ hq₀ / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn)
          (PParabolic.intrinsicRadius p j q₀ hq₀ / 8)) ⊆ PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q₀ hq₀) ∧
        closure (PParabolic.Examples.euclideanBallAt
          ((PParabolic.intrinsicRadius p j q₀ hq₀ / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn)
          (PParabolic.intrinsicRadius p j q₀ hq₀ / 8)) ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
          PParabolic.intrinsicTestSet T j q₀ hq₀ := by
      simpa [eta₀, c₁₀, q₀] using hgeom₀
    obtain ⟨_hmargin, _hbounds, hball, hK⟩ := hgeom₀'
    refine ⟨(PParabolic.intrinsicRadius p j q₀ hq₀ / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn, ?_, ?_⟩
    · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hball
    · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hK
  have hresult := staged_eq_g_singular_ratio_fixed_q_divergence
    (by simpa [eta₀, c₁₀, q₀] using hqeta₀) j₀ hj₀ hgeometry
  refine ⟨j₀, ?_, hresult.2⟩
  intro j hj
  exact hresult.1 j hj

end Wiener.Examples

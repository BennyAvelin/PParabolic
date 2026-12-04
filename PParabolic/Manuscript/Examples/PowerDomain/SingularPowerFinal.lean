/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Examples.Lipschitz.Geometry
public import PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Perron.Perron
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import PParabolic.Examples.BallBand.Final
import PParabolic.Examples.PowerDomain.CriticalRadiusDivergence
import PParabolic.Examples.PowerDomain.SingularPowerAdmissibilityProvider
import PParabolic.Examples.PowerDomain.SingularPowerApplications
import PParabolic.Examples.PowerDomain.SingularPowerLowerBound
import PParabolic.Examples.PowerDomain.SingularPowerTerms
import Mathlib.Tactic.NormNum
public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection Wiener.PotentialTheory Set

/-- Unconditional singular lower bound, with the radial ratio-admissibility
statement established. -/
theorem singular_power_lower_bound_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C beta) :
    let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    ∀ (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j),
      let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
        (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
        (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
        T.threshold_pos
      let s := PParabolic.intrinsicTime j
      let q := min (eta * a) (c₁ * s ^ ((1 - p.val * beta) / (2 - p.val)))
      let hq : 0 < q := by
        have heta : 0 < eta :=
          (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
            (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
            (by norm_num) (by norm_num) T.threshold_pos).2.1
        have hc₁ : 0 < c₁ := by
          dsimp [c₁]
          exact Real.rpow_pos_of_pos
            (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)) _
        have hs : 0 < s := by
          dsimp [s, PParabolic.intrinsicTime]
          positivity
        exact lt_min (mul_pos heta ha) (mul_pos hc₁ (Real.rpow_pos_of_pos hs _))
      let r := PParabolic.intrinsicRadius p j q hq
      let y := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
      let _hj₁ : 1 ≤ j := by omega
      0 < q ∧
      q ≤ eta * a ∧
      C * (4 * s) ^ beta ≤ r / 4 ∧
      closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ Icc (-4 * s) (-2 * s) ⊆
        PParabolic.intrinsicTestSet T j q hq ∧
      q ∈ Ioc (0 : ℝ) a ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inl hp) T a ha j q hq > T.threshold * q * r ^ n ∧
        q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j ∧
        q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := by
  dsimp only
  intro a ha j hj
  apply PParabolic.Examples.Internal.Examples.singular_power_lower_bound hn p hp C beta hC hbeta T hT a ha j hj
  have hprovider := PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider hn p hp C beta hC
  dsimp only [PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput] at hprovider
  have hadm := hprovider T hT a ha j hj
  exact hadm (min_le_left _ _)

/-- Unconditional two-sided singular Wiener-term bounds.
-/
theorem singular_power_terms_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta) :
    let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    let c₂ : ℝ := (C ^ p.val * 2 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    0 < c₁ ∧ 0 < c₂ ∧
    (∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.powerDomain (n := n) C beta →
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
  have hterms := PParabolic.Examples.Internal.Examples.singular_power_terms hn p hp C beta hC hbeta
  dsimp only at hterms
  rcases hterms with ⟨hc₁, hc₂, hterms⟩
  exact ⟨hc₁, hc₂,
    hterms (PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider hn p hp C beta hC)⟩

/-- The irregular application of the singular Wiener criterion.
-/
theorem singular_power_irregular_application_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (hbeta_small : beta < 1 / p.val) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta)
      ⟨0, (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ := by
  exact PParabolic.Examples.Internal.Examples.singular_power_irregular_application hn p hp C beta hC hbeta hbeta_small
    (PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider hn p hp C beta hC)

/-- The regular application of the singular Wiener criterion.
-/
theorem singular_power_regular_application_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (hbeta_critical : 1 / p.val ≤ beta) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta)
      ⟨0, (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ := by
  exact PParabolic.Examples.Internal.Examples.singular_power_regular_application hn p hp C beta hC hbeta hbeta_critical
    (PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider hn p hp C beta hC)

/-- The singular power proposition, unconditionally, with the admissibility
hypothesis proved. -/
theorem singular_power_proposition_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta) :
    let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    let c₂ : ℝ := (C ^ p.val * 2 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    0 < c₁ ∧ 0 < c₂ ∧
      (∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.powerDomain (n := n) C beta →
        ∀ (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j),
          let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
            (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
            (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
            T.threshold_pos
          let s := PParabolic.intrinsicTime j
          min (eta * a) (c₁ * s ^ ((1 - p.val * beta) / (2 - p.val))) ≤
              PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j ∧
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j ≤
              min a (c₂ * s ^ ((1 - p.val * beta) / (2 - p.val)))) ∧
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta)
        ⟨0, (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ ↔
        1 / p.val ≤ beta) := by
  exact PParabolic.Examples.Internal.Examples.singular_power_proposition hn p hp C beta hC hbeta
    (PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider hn p hp C beta hC)

/-- Critical-radius divergence for domains satisfying the stated section bound,
with the ball-band radial profile properties established in the proof. -/
theorem singular_power_critical_radius_divergence_final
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
  intro a ha
  apply PParabolic.Examples.Internal.Examples.singular_power_critical_radius_divergence hn p hp Θ hΘopen hΘbounded
    hzero C t₀ hC ht₀ hsections T hT a ha
  dsimp only [PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput]
  intro hqeta j₀ hj₀ hgeometry
  have hpUpper : p.val < n := lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  have hneq2 : p.val ≠ 2 := ne_of_lt hp.2
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
    hpUpper (by norm_num) (by norm_num) T.threshold_pos
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))
  let q : ℝ := min (eta * a) c₁
  have hq : 0 < q := by
    dsimp [q, eta, c₁]
    have heta : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
        hpUpper (by norm_num) (by norm_num) T.threshold_pos :=
      (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt hpUpper
        (by norm_num) (by norm_num) T.threshold_pos).2.1
    have hc₁ : 0 < (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val)) := by
      apply Real.rpow_pos_of_pos
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hC _)) (by norm_num)
    exact lt_min (mul_pos heta ha) hc₁
  have hratio := PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_fixed_q_divergence
    hn p hp.1 hpUpper hneq2
    (1 / 8) (by norm_num) (by norm_num) T a ha q hq hqeta j₀ hj₀ hgeometry
  have hbranch :
      (lt_or_gt_of_ne hneq2).elim
        (fun h => Or.inl ⟨hp.1, h⟩) Or.inr = (Or.inl hp :
          (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) := by
    apply Subsingleton.elim
  simpa [eta, c₁, q, hbranch] using hratio

end Wiener.Examples

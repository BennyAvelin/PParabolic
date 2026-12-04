/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.CriticalRadiusDivergence
public import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
public import PParabolic.Perron.Perron
public import PParabolic.Analysis.Series.SeriesDivergence
import PParabolic.Examples.BallBand.Admissibility
import PParabolic.Examples.BallBand.RadialWeak
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Necessity Wiener.Selection Wiener.PotentialTheory Set

/-- Assuming the fixed-q divergence statement at every height (`hstage`), the
singular Wiener criterion turns the critical-radius ball construction into
regularity for any domain satisfying the stated section bound. -/
private theorem singular_power_critical_radius_regular_of_fixed_q_stage
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘopen : IsOpen Θ)
    (hΘbounded : Bornology.IsBounded Θ)
    (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (C t₀ : ℝ) (hC : 0 < C) (ht₀ : 0 < t₀)
    (hsections : ∀ t : ℝ, -t₀ < t → t < 0 → ∀ x : PParabolic.Space n,
      (x,t) ∈ Θ → PParabolic.spatialLength x ≤ C * (-t) ^ (1 / p.val))
    (hstage : ∀ (T : PParabolic.IntrinsicData n p) (hT : T.theta = Θ),
      ∀ (a : ℝ) (ha : 0 < a),
        PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput hn p hp Θ C t₀ hC T hT a ha) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
  obtain ⟨L, Cstar, c₀, eta, hL, hCstar, hLs, _hc₀, _hc₀le, _heta,
      _heta4, _hrec, hcriterion⟩ := PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inl hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, hΘopen, hΘbounded, hzero, hL, hCstar, hLs⟩
  have hT : T.theta = Θ := rfl
  have hcrit := hcriterion Θ hΘopen hΘbounded hzero
  have hdiv : ∀ (a : ℝ) (ha : 0 < a),
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha) := by
    intro a ha
    have htail := PParabolic.Examples.Internal.Examples.singular_power_critical_radius_divergence hn p hp Θ hΘopen
      hΘbounded hzero C t₀ hC ht₀ hsections T hT a ha (hstage T hT a ha)
    exact htail.choose_spec.2
  exact hcrit.1.mpr hdiv

private theorem singular_power_diverges_of_positive_tail (c : ℕ → ℝ) (q : ℝ)
    (hq : 0 < q) (hc : ∀ j : ℕ, 1 ≤ j → 0 ≤ c j) (j₀ : ℕ)
    (hbound : ∀ j : ℕ, j₀ ≤ j → 1 ≤ j → q ≤ c j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c := by
  apply (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff c hc j₀).mpr
  rintro ⟨B, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (B / q)
  have hBq : B < (m : ℝ) * q := (div_lt_iff₀ hq).mp hm
  have hcard : (Finset.Icc (j₀ + 1) (j₀ + m)).card = m := by
    rw [Nat.card_Icc]
    omega
  have hsum : (m : ℝ) * q ≤
      ∑ j ∈ Finset.Icc (j₀ + 1) (j₀ + m), c j := by
    calc
      (m : ℝ) * q = ∑ _j ∈ Finset.Icc (j₀ + 1) (j₀ + m), q := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
        hbound j (by have := (Finset.mem_Icc.mp hj).1; omega)
          (by have := (Finset.mem_Icc.mp hj).1; omega))
  exact (not_lt_of_ge (hsum.trans (hB ⟨j₀ + m, rfl⟩))) hBq

private theorem singular_power_critical_radius_fixed_q_provider
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (C t₀ : ℝ) (hC : 0 < C)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = Θ) (a : ℝ) (ha : 0 < a) :
    PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput hn p hp Θ C t₀ hC T hT a ha := by
  dsimp only [PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput]
  intro hqeta j₀ hj₀ hgeometry
  have hpUpper : p.val < n := lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  have hneq2 : p.val ≠ 2 := ne_of_lt hp.2
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
    hpUpper (by norm_num) (by norm_num) T.threshold_pos
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))
  let q : ℝ := min (eta * a) c₁
  have hq : 0 < q := by
    have heta : 0 < eta :=
      (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt hpUpper
        (by norm_num) (by norm_num) T.threshold_pos).2.1
    have hc₁ : 0 < c₁ := by
      dsimp [c₁]
      exact Real.rpow_pos_of_pos
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos hC _)) (by norm_num)) _
    dsimp [q]
    exact lt_min (mul_pos heta ha) hc₁
  have hqeta' : q ≤ eta * a := by simpa [q, eta] using hqeta
  let hprofile := fun {m : ℕ} (hm : 2 ≤ m) (pp : PParabolic.Exponent)
      (hpp : 1 < pp.val) (hpm : pp.val < m)
      (rr ss gg : ℝ) (hrr : 0 < rr) (hss : 0 < ss) (hss1 : ss < 1)
      (hgg : 0 < gg) (yy : PParabolic.Space m) =>
    PParabolic.Examples.Internal.Examples.ball_band_radial_profile hm pp hpm rr ss gg hrr hss hss1 hgg yy
  have htail : ∀ j : ℕ, j₀ ≤ j → q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := by
    intro j hj
    obtain ⟨y, hball, hK⟩ := hgeometry j hj
    have hratio := PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_admissibility hprofile hn p hp.1
      hpUpper hneq2 (1 / 8) (by norm_num) (by norm_num) T a ha j (by omega)
      q hq (by simpa [eta, q] using hqeta) y hball hK
    exact hratio.2.2.2
  have hnonneg : ∀ j : ℕ, 1 ≤ j →
      0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := by
    intro j hj
    exact (PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds hn p (Or.inl hp) T a ha j).1
  have hbound : ∀ j : ℕ, j₀ ≤ j → 1 ≤ j →
      q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := by
    intro j hj _hj
    exact htail j hj
  exact ⟨htail, singular_power_diverges_of_positive_tail _ q hq hnonneg j₀ hbound⟩

/-- The singular critical-radius sections imply regularity through the
intrinsic Wiener criterion. 
-/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_critical_radius_regular
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘopen : IsOpen Θ)
    (hΘbounded : Bornology.IsBounded Θ)
    (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (C t₀ : ℝ) (hC : 0 < C) (ht₀ : 0 < t₀)
    (hsections : ∀ t : ℝ, t ∈ Ioo (-t₀) 0 →
      {x : PParabolic.Space n | (x,t) ∈ Θ} ⊆
        closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (C * (-t) ^ (1 / p.val)))) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
  have hsections' : ∀ t : ℝ, -t₀ < t → t < 0 → ∀ x : PParabolic.Space n,
      (x,t) ∈ Θ → PParabolic.spatialLength x ≤ C * (-t) ^ (1 / p.val) := by
    intro t ht₀t ht0 x hx
    have hball := hsections t ⟨ht₀t, ht0⟩ hx
    have hr : 0 < C * (-t) ^ (1 / p.val) := by
      exact mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
    rw [PParabolic.Examples.closure_euclideanBallAt_eq (0 : PParabolic.Space n) hr] at hball
    change PParabolic.spatialLength (x - 0) ≤ C * (-t) ^ (1 / p.val) at hball
    simpa using hball
  have hstage : ∀ (T : PParabolic.IntrinsicData n p) (hT : T.theta = Θ),
      ∀ (a : ℝ) (ha : 0 < a),
        PParabolic.Examples.Internal.Examples.singularPowerCriticalRadiusFixedQInput hn p ⟨hpc, hp2⟩ Θ C t₀ hC T hT a ha := by
    intro T hT a ha
    exact Wiener.Examples.singular_power_critical_radius_fixed_q_provider hn p ⟨hpc, hp2⟩
      Θ C t₀ hC T hT a ha
  exact Wiener.Examples.singular_power_critical_radius_regular_of_fixed_q_stage hn p ⟨hpc, hp2⟩
    Θ hΘopen hΘbounded hzero C t₀ hC ht₀ hsections' hstage

end Wiener.Examples

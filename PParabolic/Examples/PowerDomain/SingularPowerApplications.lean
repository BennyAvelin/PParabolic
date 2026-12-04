/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Examples.PowerDomain.SingularPowerTerms
public import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Perron.Perron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Necessity Wiener.Selection Wiener.PotentialTheory Set Filter
open scoped BigOperators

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

private theorem singular_power_time_le_one (j : ℕ) : PParabolic.intrinsicTime j ≤ 1 := by
  rw [PParabolic.intrinsicTime]
  exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ ≤ 1)

private theorem singular_power_omega_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
  by_cases hj : 1 ≤ j
  · have h := PParabolic.Capacity.Internal.Sufficiency.wiener_necessity_since_is_open_e_is_closed_each_k_j_q_is_closed
      hn p hp T a ha ⟨j, hj⟩
    rcases h with ⟨_, _, _, _, _, hω, _⟩
    exact hω
  · have hj0 : j = 0 := by omega
    subst j
    simp [PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a, PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet]

/-- When beta is below the critical exponent, the upper term bound is
geometric and the singular Wiener criterion rules out regularity. Assumes the
admissibility statement `singularPowerTermAdmissibilityInput` (`hstage`); see
`SingularPowerFinal` for the unconditional version. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_irregular_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (hbeta_small : beta < 1 / p.val)
    (hstage : PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput hn p hp C beta hC) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta)
      ⟨0, (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ := by
  classical
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Examples.powerDomain (n := n) C beta
  have hdom := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta
  have hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by simpa [Θ] using hdom.2.2
  obtain ⟨L, Cstar, c₀, η, hL, hCstar, hLs, _hc₀, _hc₀le, _hη, _hη4,
      _hrec, hcriterion⟩ := PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inl hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, hdom.1, hdom.2.1, hzero, hL, hCstar, hLs⟩
  have hT : T.theta = PParabolic.Examples.powerDomain (n := n) C beta := rfl
  have hcrit := hcriterion Θ hdom.1 hdom.2.1 hzero
  have hterms := PParabolic.Examples.Internal.Examples.singular_power_terms hn p hp C beta hC hbeta
  dsimp only at hterms
  rcases hterms with ⟨_hc₁, hc₂, hterms⟩
  have htermsT := hterms hstage T hT
  let alpha : ℝ := (1 - p.val * beta) / (2 - p.val)
  have hpβ : p.val * beta < 1 := by
    have hm := mul_lt_mul_of_pos_left hbeta_small p.pos
    have hright : p.val * (1 / p.val) = 1 := by field_simp [ne_of_gt p.pos]
    rw [hright] at hm
    exact hm
  have halpha : 0 < alpha := by
    dsimp [alpha]
    exact div_pos (sub_pos.mpr hpβ) (sub_pos.mpr hp.2)
  let rho : ℝ := ((2 : ℝ)⁻¹) ^ alpha
  have hrho : 0 < rho := Real.rpow_pos_of_pos (by norm_num) _
  have hrholt : rho < 1 := by
    dsimp [rho]
    simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1) halpha
  have hgeo : Summable (fun k : ℕ => rho ^ k) :=
    summable_geometric_of_lt_one hrho.le hrholt
  have htimepow (j : ℕ) : PParabolic.intrinsicTime j ^ alpha = rho ^ j := by
    dsimp [PParabolic.intrinsicTime, rho]
    calc
      ((2 : ℝ)⁻¹ ^ j) ^ alpha = ((2 : ℝ)⁻¹ ^ (j : ℝ)) ^ alpha := by
        rw [Real.rpow_natCast]
      _ = (2 : ℝ)⁻¹ ^ ((j : ℝ) * alpha) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (j : ℝ) alpha).symm
      _ = (2 : ℝ)⁻¹ ^ (alpha * (j : ℝ)) := by rw [mul_comm]
      _ = ((2 : ℝ)⁻¹ ^ alpha) ^ j :=
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) alpha j
  let c₂ : ℝ := (C ^ p.val * 2 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
  have hc₂pos : 0 < c₂ := by
    dsimp [c₂]
    apply Real.rpow_pos_of_pos
    exact mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hupper (j : ℕ) (hj : 3 ≤ j) :
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num) j ≤ c₂ * PParabolic.intrinsicTime j ^ alpha := by
    have h := htermsT 1 (by norm_num) j hj
    exact h.2.trans (min_le_right _ _)
  have hnonneg (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num) j :=
    Wiener.Examples.singular_power_omega_nonneg hn p (Or.inl hp) T 1 (by norm_num) j
  have htail : Summable (fun k : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num) (k + 3)) := by
    apply Summable.of_nonneg_of_le (fun k => hnonneg (k + 3))
    intro k
    calc
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num) (k + 3) ≤
          c₂ * PParabolic.intrinsicTime (k + 3) ^ alpha := hupper (k + 3) (by omega)
      _ = c₂ * rho ^ (k + 3) := by rw [htimepow]
      _ = (c₂ * rho ^ 3) * rho ^ k := by
        rw [show k + 3 = 3 + k by omega, pow_add]
        ring
    exact hgeo.mul_left (c₂ * rho ^ 3)
  have hsum : Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num)) :=
    (summable_nat_add_iff 3).1 htail
  have hnotdiv : ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num)) := by
    intro hdiv
    unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv
    apply hdiv
    refine ⟨∑' j : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T 1 (by norm_num) j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsum.sum_le_tsum _ (fun j _ => hnonneg j)
  intro hregular
  exact hnotdiv ((hcrit.1.mp hregular) 1 (by norm_num))

/-- When beta reaches the critical exponent, every positive height has a
positive constant tail, so the singular Wiener criterion gives regularity.
Assumes the admissibility statement `singularPowerTermAdmissibilityInput`
(`hstage`); see `SingularPowerFinal` for the unconditional version. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_regular_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (hbeta_critical : 1 / p.val ≤ beta)
    (hstage : PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput hn p hp C beta hC) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta)
      ⟨0, (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ := by
  classical
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Examples.powerDomain (n := n) C beta
  have hdom := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta
  have hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by simpa [Θ] using hdom.2.2
  obtain ⟨L, Cstar, c₀, η, hL, hCstar, hLs, _hc₀, _hc₀le, _hη, _hη4,
      _hrec, hcriterion⟩ := PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inl hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, hdom.1, hdom.2.1, hzero, hL, hCstar, hLs⟩
  have hT : T.theta = PParabolic.Examples.powerDomain (n := n) C beta := rfl
  have hcrit := hcriterion Θ hdom.1 hdom.2.1 hzero
  have hterms := PParabolic.Examples.Internal.Examples.singular_power_terms hn p hp C beta hC hbeta
  dsimp only at hterms
  rcases hterms with ⟨hc₁, _hc₂, hterms⟩
  have htermsT := hterms hstage T hT
  have heta : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
      (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
      T.threshold_pos :=
    (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
      (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
      T.threshold_pos).2.1
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
  have hc₁pos : 0 < c₁ := by dsimp [c₁]; exact hc₁
  have hdivall : ∀ (a : ℝ) (ha : 0 < a),
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha) := by
    intro a ha
    let m : ℝ := min
      (PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
        (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
        T.threshold_pos * a) c₁
    have hm : 0 < m := by
      dsimp [m]
      exact lt_min (mul_pos heta ha) hc₁pos
    have htail (j : ℕ) (hj : 3 ≤ j) :
        m ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := by
      have htermsj := htermsT a ha j hj
      have htime : PParabolic.intrinsicTime j ≤ 1 := Wiener.Examples.singular_power_time_le_one j
      have htimepos : 0 < PParabolic.intrinsicTime j := by
        dsimp [PParabolic.intrinsicTime]
        positivity
      have halpha : (1 - p.val * beta) / (2 - p.val) ≤ 0 := by
        have hpβ : 1 ≤ p.val * beta := by
          have hm := mul_le_mul_of_nonneg_left hbeta_critical p.pos.le
          have hcancel : p.val * (1 / p.val) = 1 := by field_simp [ne_of_gt p.pos]
          rw [hcancel] at hm
          exact hm
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpβ)
          (le_of_lt (sub_pos.mpr hp.2))
      have hpow : 1 ≤ PParabolic.intrinsicTime j ^ ((1 - p.val * beta) / (2 - p.val)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos htimepos htime halpha
      have hcbound : c₁ ≤ c₁ * PParabolic.intrinsicTime j ^ ((1 - p.val * beta) / (2 - p.val)) :=
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hc₁pos.le
      calc
        m ≤ min
            (PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
              (lt_of_lt_of_le hp.2 (by exact_mod_cast hn)) (by norm_num) (by norm_num)
              T.threshold_pos * a)
            (c₁ * PParabolic.intrinsicTime j ^ ((1 - p.val * beta) / (2 - p.val))) :=
          min_le_min le_rfl hcbound
        _ ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := htermsj.1
    exact Wiener.Examples.singular_power_diverges_of_positive_tail
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha) m hm
      (fun j hj => Wiener.Examples.singular_power_omega_nonneg hn p (Or.inl hp) T a ha j)
      3 (fun j hj hjpos => htail j hj)
  exact (hcrit.1.mpr hdivall)

/-- The singular power theorem packages the two-sided terms and the
regularity threshold. Assumes the admissibility statement
`singularPowerTermAdmissibilityInput` (`hstage`); see `SingularPowerFinal` for
the unconditional version. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_proposition
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (hstage : PParabolic.Examples.Internal.Examples.singularPowerTermAdmissibilityInput hn p hp C beta hC) :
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
  dsimp only
  have hterms := PParabolic.Examples.Internal.Examples.singular_power_terms hn p hp C beta hC hbeta
  dsimp only at hterms
  rcases hterms with ⟨hc₁, hc₂, hterms⟩
  have htermClaim := hterms hstage
  have hregular :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta)
        ⟨0, (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ ↔
        1 / p.val ≤ beta := by
    constructor
    · intro hreg
      by_contra hnot
      have hsmall : beta < 1 / p.val := lt_of_not_ge hnot
      exact (PParabolic.Examples.Internal.Examples.singular_power_irregular_application hn p hp C beta hC hbeta hsmall hstage) hreg
    · intro hcritical
      exact PParabolic.Examples.Internal.Examples.singular_power_regular_application hn p hp C beta hC hbeta hcritical hstage
  exact ⟨hc₁, hc₂, htermClaim, hregular⟩

end Wiener.Examples

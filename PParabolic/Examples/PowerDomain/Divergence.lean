/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

-- MODULE: PParabolic.Examples.PowerDomain.Divergence
public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Examples.BallBand.FixedIncrement
public import PParabolic.Examples.BallBand.RadialProfile
public import PParabolic.Examples.BallBand.ComparisonBounds
import PParabolic.Examples.Geometry.ClosedBall
import PParabolic.Examples.PowerDomain.RadiusRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection Wiener.Examples.BallBand
open Set Filter MeasureTheory
open scoped Topology

private theorem power_domain_offset_closed_ball_eq {n : ℕ} (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) :
    closure (PParabolic.Examples.euclideanBallAt
      ((r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) (r / 8)) =
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
  rw [PParabolic.Examples.closure_euclideanBallAt_eq _ (by positivity)]
  rfl

private theorem power_domain_intrinsic_radius_factorization (p : PParabolic.Exponent)
    (j : ℕ) (q : ℝ) (hq : 0 < q) :
    PParabolic.intrinsicRadius p j q hq =
      q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
  have ht : 0 ≤ PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1.le
  have hexp : (p.val - 2) * (1 / p.val) = (p.val - 2) / p.val := by
    field_simp [p.pos.ne']
  dsimp [PParabolic.intrinsicRadius]
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) ht,
    ← Real.rpow_mul hq.le]
  rw [hexp]

private theorem power_domain_critical_offset_radius_bound
    (p : PParabolic.Exponent) (_hp : 2 < p.val) (C : ℝ) (_hC : 0 < C)
    (j : ℕ) (qs : ℝ) (hqs : 0 < qs)
    (hlarge : 4 * C * 4 ^ (1 / p.val) ≤ qs ^ ((p.val - 2) / p.val)) :
    C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
      PParabolic.intrinsicRadius p j qs hqs / 4 := by
  have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j qs hqs).1
  have hfac := power_domain_intrinsic_radius_factorization p j qs hqs
  have hfour : (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) =
      4 ^ (1 / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) :=
    Real.mul_rpow (by norm_num) hs.le
  have hscale : C * 4 ^ (1 / p.val) ≤
      qs ^ ((p.val - 2) / p.val) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    nlinarith [hlarge]
  rw [hfour, hfac]
  calc
    C * (4 ^ (1 / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val)) =
        (C * 4 ^ (1 / p.val)) * PParabolic.intrinsicTime j ^ (1 / p.val) := by ring
    _ ≤
        (qs ^ ((p.val - 2) / p.val) / 4) *
          PParabolic.intrinsicTime j ^ (1 / p.val) :=
      mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hs.le _)
    _ = qs ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) / 4 := by ring

private theorem power_domain_critical_eta_props {n : ℕ} (p : PParabolic.Exponent)
    (hn : 2 ≤ n) (_hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ)
    (hCstar : 0 < Cstar) :
    0 < PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar ∧
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar < 1 := by
  have hη := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) Cstar hn p.one_lt hpn
    (by norm_num) (by norm_num) hCstar
  exact ⟨hη.2.1, lt_of_le_of_lt hη.2.2 (by norm_num)⟩

/-- Part (i) of Proposition `g-power-divergence`: the fixed ratio
`eta_{1/8}` depends only on `n`, `p`, and the threshold. The radius estimate
and series divergence hold uniformly for every intrinsic data set on the power
domain, assuming the ball-band radial profile properties `staged_radial_profile`. -/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_divergence_supercritical
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma * r))
        (Set.Ioi (PParabolic.spatialLength (x - y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x - y) ≤ PParabolic.spatialLength (x' - y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g
        (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) :
    ∀ Cstar : ℝ, 0 < Cstar →
      ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      ∀ C : ℝ, 0 < C →
      ∀ beta : ℝ, 1 / p.val < beta →
      ∀ a : ℝ, (ha : 0 < a) →
      ∃ N : ℕ, 3 ≤ N ∧
        ∀ T : PParabolic.IntrinsicData n p,
          T.theta = PParabolic.Examples.powerDomain (n := n) C beta → T.threshold = Cstar →
          (∀ j : ℕ, N ≤ j →
            eta * a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j) ∧
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  intro Cstar hCstar
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) Cstar hn p.one_lt hpn
    (by norm_num) (by norm_num) hCstar
  have heta := Wiener.Examples.power_domain_critical_eta_props p hn hp hpn Cstar hCstar
  refine ⟨eta, heta.1, heta.2, ?_⟩
  intro C hC beta hbeta a ha
  let q : ℝ := eta * a
  have hq : 0 < q := mul_pos heta.1 ha
  have hratio := PParabolic.Examples.Internal.Examples.power_radius_ratio_vanishes (n := n) p hp hpn C hC
    beta hbeta q hq
  have hev : ∀ᶠ j : ℕ in atTop,
      C * (4 * PParabolic.intrinsicTime j) ^ beta /
        PParabolic.intrinsicRadius p j q hq < 1 / 4 := by
    exact hratio.2.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  let N : ℕ := max N₀ 3
  have hN3 : 3 ≤ N := le_max_right _ _
  refine ⟨N, hN3, ?_⟩
  intro T hT hTstar
  let hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inr hp
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      nlinarith
    exact hfrac.trans hp
  have hgeometry : ∀ j : ℕ, N ≤ j → ∃ y : PParabolic.Space n,
      closure (PParabolic.Examples.euclideanBallAt y
        ((1 / 8) * PParabolic.intrinsicRadius p j q hq)) ⊆
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
      closure (PParabolic.Examples.euclideanBallAt y
        ((1 / 8) * PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
            PParabolic.intrinsicTestSet T j q hq := by
    intro j hj
    let r := PParabolic.intrinsicRadius p j q hq
    let y : PParabolic.Space n := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
    have hj₀ : N₀ ≤ j := le_trans (le_max_left _ _) hj
    have hrpos : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hrsmall : C * (4 * PParabolic.intrinsicTime j) ^ beta < r / 4 := by
      have h := hN₀ j hj₀
      have h' := (div_lt_iff₀ hrpos).mp h
      nlinarith
    have hgeom := PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set hn p C beta hC
      (lt_trans (one_div_pos.mpr p.pos) hbeta) j
      (by omega) q hq (le_of_lt hrsmall)
    have hclosed : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) =
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      dsimp [y, r]
      exact Wiener.Examples.power_domain_offset_closed_ball_eq hn _
        (by exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1)
    have hclosed' : closure (PParabolic.Examples.euclideanBallAt y ((1 / 8) * r)) =
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      rw [show (1 / 8 : ℝ) * r = r / 8 by ring]
      exact hclosed
    refine ⟨y, ?_, ?_⟩
    · have hball := hgeom.2.1
      rw [hclosed']
      exact hball
    · have hset := hgeom.2.2
      rw [hclosed']
      calc
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
            (PParabolic.Examples.powerDomain (n := n) C beta)ᶜ ∩
              (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) := hset
        _ = PParabolic.intrinsicTestSet T j q hq := by
          rw [← hT]
          rfl
  have hqeta : q ≤
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt hpn
        (by norm_num) (by norm_num) T.threshold_pos * a := by
    have hηT : PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt hpn
        (by norm_num) (by norm_num) T.threshold_pos = eta := by
      dsimp [eta, PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma]
      rw [hTstar]
    rw [hηT]
  have hfixed := PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_fixed_q_divergence staged_radial_profile
    hn p hpc hpn (ne_of_gt hp) (1 / 8) (by norm_num)
    (by norm_num) T a ha q hq hqeta N (by omega) hgeometry
  have htail : ∀ j : ℕ, N ≤ j → eta * a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
    intro j hj
    have := hfixed.1 j hj
    simpa [q] using this
  exact ⟨htail, by simpa [hpStanding] using hfixed.2⟩

/-- At the critical exponent, every sufficiently large fixed increment gives a
closed offset ball in the intrinsic test set at every scale, and is admissible
at heights at least `q_*/eta_{1/8}`. The estimate is uniform over intrinsic data
with the specified threshold, assuming `staged_radial_profile`. -/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_critical_large_height
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma * r))
        (Set.Ioi (PParabolic.spatialLength (x - y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x - y) ≤ PParabolic.spatialLength (x' - y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g
        (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) :
    ∀ Cstar : ℝ, 0 < Cstar →
      ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      ∀ C : ℝ, 0 < C →
      ∀ T : PParabolic.IntrinsicData n p,
        T.theta = PParabolic.Examples.powerDomain (n := n) C (1 / p.val) → T.threshold = Cstar →
      ∀ qs : ℝ, (hqs : 0 < qs) →
        4 * C * 4 ^ (1 / p.val) ≤ qs ^ ((p.val - 2) / p.val) →
      ∀ a : ℝ, (ha : 0 < a) → qs / eta ≤ a →
      ∀ j : ℕ, 3 ≤ j →
        let r := PParabolic.intrinsicRadius p j qs hqs
        C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ r / 4 ∧
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
            PParabolic.intrinsicTestSet T j qs hqs ∧
        qs ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∧
        qs ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
  intro Cstar hCstar
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) Cstar hn p.one_lt hpn
    (by norm_num) (by norm_num) hCstar
  have heta := Wiener.Examples.power_domain_critical_eta_props p hn hp hpn Cstar hCstar
  refine ⟨eta, heta.1, heta.2, ?_⟩
  intro C hC T hT hTstar qs hqs hlarge a ha hheight j hj
  dsimp only
  let r := PParabolic.intrinsicRadius p j qs hqs
  let y : PParabolic.Space n := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
  have hrpos : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j qs hqs).2.1
  have hrbound := Wiener.Examples.power_domain_critical_offset_radius_bound p hp C hC j qs hqs hlarge
  have hgeom := PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set hn p C (1 / p.val) hC
    (one_div_pos.mpr p.pos) j (by omega) qs hqs hrbound
  have hclosed : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) =
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
    dsimp [y, r]
    exact Wiener.Examples.power_domain_offset_closed_ball_eq hn _ hrpos
  have hK : PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ
      Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
        PParabolic.intrinsicTestSet T j qs hqs := by
    calc
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
          (PParabolic.Examples.powerDomain (n := n) C (1 / p.val))ᶜ ∩
            (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) := hgeom.2.2
      _ = PParabolic.intrinsicTestSet T j qs hqs := by rw [← hT]; rfl
  have hball : closure (PParabolic.Examples.euclideanBallAt y ((1 / 8) * r)) ⊆ PParabolic.euclideanBall r := by
    have hclosed' : closure (PParabolic.Examples.euclideanBallAt y ((1 / 8) * r)) =
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      rw [show (1 / 8 : ℝ) * r = r / 8 by ring]
      exact hclosed
    rw [hclosed']
    exact hgeom.2.1
  have hqeta : qs ≤
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt hpn
        (by norm_num) (by norm_num) T.threshold_pos * a := by
    have hheight' : qs ≤ eta * a := by
      have h := (div_le_iff₀ heta.1).mp hheight
      simpa [eta, mul_comm] using h
    have hηT : PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt hpn
        (by norm_num) (by norm_num) T.threshold_pos = eta := by
      dsimp [eta, PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma]
      rw [hTstar]
    rw [hηT]
    simpa [mul_comm] using hheight'
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      nlinarith
    exact hfrac.trans hp
  have hK' : closure (PParabolic.Examples.euclideanBallAt y ((1 / 8) * r)) ×ˢ
      Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
        PParabolic.intrinsicTestSet T j qs hqs := by
    rw [show closure (PParabolic.Examples.euclideanBallAt y ((1 / 8) * r)) =
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r by
        rw [show (1 / 8 : ℝ) * r = r / 8 by ring]
        exact hclosed]
    exact hK
  have hadd := PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_admissibility staged_radial_profile hn p hpc hpn
    (ne_of_gt hp) (1 / 8) (by norm_num) (by norm_num)
    T a ha j (by omega) qs hqs hqeta y hball hK'
  exact ⟨hrbound, hK, hadd.2.2.1, hadd.2.2.2⟩

end Wiener.Examples

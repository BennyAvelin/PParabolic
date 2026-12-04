/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.Final
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Examples.Lipschitz.Geometry
public import PParabolic.Examples.PowerDomain.GeometricBounds
import PParabolic.Examples.Flat.BottomInclusion
import PParabolic.Examples.Flat.Domains
import PParabolic.Examples.PowerDomain.PowerDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection MeasureTheory Set Filter
open Wiener.Examples.BallBand
open scoped BigOperators Topology

private theorem flat_range_parameters {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n)) :
    2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < n ∧ p.val ≠ 2 := by
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    nlinarith
  rcases hp with ⟨hpc, hp2⟩ | ⟨hp2, hpn⟩
  · exact ⟨hpc, lt_of_lt_of_le hp2 (by exact_mod_cast hn), ne_of_lt hp2⟩
  · exact ⟨hfrac.trans hp2, hpn, ne_of_gt hp2⟩

theorem _root_.PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds (alpha : ℝ) (halpha : 0 < alpha)
    (halpha2 : alpha ≤ Real.pi/2) :
    0 < Real.sin alpha / 4 ∧ Real.sin alpha / 4 < 1 := by
  have hs : 0 < Real.sin alpha :=
    Real.sin_pos_of_pos_of_lt_pi halpha (by nlinarith [Real.pi_pos])
  have hsle : Real.sin alpha ≤ 1 := (abs_le.mp (Real.abs_sin_le_one alpha)).2
  constructor <;> nlinarith

/-- The initial-bottom flat boundary gives a fixed positive admissible
increment at every index, uniformly for every intrinsic data on the domain.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.flat_bottom_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n))
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = PParabolic.euclideanBall (n := n) 1 ×ˢ Ioo (0 : ℝ) 1) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      hp.elim Or.inl (fun h => Or.inr h.1)
    let hpn : p.val < n := hp.elim
      (fun h => lt_of_lt_of_le h.2 (by exact_mod_cast hn)) (fun h => h.2)
    let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1/2) T.threshold hn p.one_lt hpn
      (by norm_num) (by norm_num) T.threshold_pos
    ∀ a : ℝ, ∀ ha : 0 < a,
      (∀ j : ℕ, 1 ≤ j → eta*a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j) ∧
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha) := by
  dsimp only
  obtain ⟨hpc, hpn, hneq2⟩ := Wiener.Examples.flat_range_parameters hn p hp
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    hp.elim Or.inl (fun h => Or.inr h.1)
  let sigma : ℝ := 1/2
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
    (by norm_num [sigma]) (by norm_num [sigma]) T.threshold_pos
  intro a ha
  let q : ℝ := eta*a
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma T.threshold hn p.one_lt hpn
    (by norm_num [sigma]) (by norm_num [sigma]) T.threshold_pos
  have hq : 0 < q := by dsimp [q]; exact mul_pos heta.2.1 ha
  have hgeometry : ∀ j : ℕ, 1 ≤ j → ∃ y : PParabolic.Space n,
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
        PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq := by
    intro j hj
    rcases PParabolic.Examples.Internal.Examples.flat_bottom_inclusion p T hT j hj q hq with ⟨_, _, hball, hK⟩
    refine ⟨0, ?_, ?_⟩
    · have hEq : PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (PParabolic.intrinsicRadius p j q hq / 2) =
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq / 2) := by
        ext x
        change PParabolic.spatialLength (x - (0 : PParabolic.Space n)) < PParabolic.intrinsicRadius p j q hq / 2 ↔
          PParabolic.spatialLength x < PParabolic.intrinsicRadius p j q hq / 2
        simp
      have hball' : closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n)
          (PParabolic.intrinsicRadius p j q hq / 2)) ⊆ PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) := by
        rw [hEq]
        exact hball
      have hradius : sigma * PParabolic.intrinsicRadius p j q hq = PParabolic.intrinsicRadius p j q hq / 2 := by
        dsimp [sigma]
        ring
      simpa only [hradius] using hball'
    · have hEq : PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) (PParabolic.intrinsicRadius p j q hq / 2) =
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq / 2) := by
        ext x
        change PParabolic.spatialLength (x - (0 : PParabolic.Space n)) < PParabolic.intrinsicRadius p j q hq / 2 ↔
          PParabolic.spatialLength x < PParabolic.intrinsicRadius p j q hq / 2
        simp
      have hK' : closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n)
          (PParabolic.intrinsicRadius p j q hq / 2)) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq := by
        rw [hEq]
        exact hK
      have hradius : sigma * PParabolic.intrinsicRadius p j q hq = PParabolic.intrinsicRadius p j q hq / 2 := by
        dsimp [sigma]
        ring
      simpa only [hradius] using hK'
  have hqeta : q ≤ eta*a := by rfl
  have hfixed := PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_fixed_q_divergence hn p hpc hpn
    hneq2 sigma (by norm_num [sigma]) (by norm_num [sigma]) T a ha q hq hqeta
    1 (by norm_num) hgeometry
  refine ⟨?_, hfixed.2⟩
  intro j hj
  exact hfixed.1 j (by simpa using hj)

/-- For an exterior cone, the fixed ball-band test is eventually contained in
both the open intrinsic ball and the complement cylinder.
-/
private theorem flat_cone_inclusion
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n))
    (D : Set (PParabolic.Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : PParabolic.Space n) ∈ frontier D)
    (e : PParabolic.Space n) (he : PParabolic.spatialLength e = 1) (alpha r0 : ℝ)
    (halpha : 0 < alpha) (halpha2 : alpha ≤ Real.pi/2) (hr0 : 0 < r0)
    (hcone : ∀ x : PParabolic.Space n, PParabolic.spatialLength x < r0 →
      Real.cos alpha * PParabolic.spatialLength x ≤ ∑ i, x i * e i → x ∉ D)
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = {z : PParabolic.Space n × ℝ | z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 1}) :
    let hpn : p.val < n := hp.elim
      (fun h => lt_of_lt_of_le h.2 (by exact_mod_cast hn)) (fun h => h.2)
    let sigma := Real.sin alpha / 4
    let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
      (PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds alpha halpha halpha2).1
      (PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds alpha halpha halpha2).2 T.threshold_pos
    ∀ a : ℝ, 0 < a → ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
      let q := eta*a
      ∃ hq : 0 < q,
        let r := PParabolic.intrinsicRadius p j q hq
        closure (PParabolic.Examples.euclideanBallAt ((r/2) • e) (sigma*r)) ⊆ PParabolic.euclideanBall r ∧
        closure (PParabolic.Examples.euclideanBallAt ((r/2) • e) (sigma*r)) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq := by
  dsimp only
  have hpn : p.val < n := hp.elim
    (fun h => lt_of_lt_of_le h.2 (by exact_mod_cast hn)) (fun h => h.2)
  let sigma : ℝ := Real.sin alpha / 4
  have hsigma := PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds alpha halpha halpha2
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
    hsigma.1 hsigma.2 T.threshold_pos
  intro a ha
  let q : ℝ := eta*a
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma T.threshold hn p.one_lt hpn
    hsigma.1 hsigma.2 T.threshold_pos
  have hq : 0 < q := by dsimp [q]; exact mul_pos heta.2.1 ha
  obtain ⟨r1, hr1, hconeBall⟩ := PParabolic.Examples.Internal.Examples.flat_cone_ball D hDo hDb hD0 e he alpha r0
    halpha halpha2 hr0 hcone
  have hradius : Tendsto (fun j : ℕ => PParabolic.intrinsicRadius p j q hq) atTop (𝓝 0) :=
    (PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity hn p hp).1 q hq
  have hsmall : ∀ᶠ j : ℕ in atTop, PParabolic.intrinsicRadius p j q hq < r1 :=
    hradius.eventually (Iio_mem_nhds hr1)
  obtain ⟨j0, hj0⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨j0, ?_⟩
  intro j hj
  let r := PParabolic.intrinsicRadius p j q hq
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hsmallr : r ≤ r1 := by
    dsimp [r]
    exact le_of_lt (hj0 j hj)
  have hset := hconeBall r hr hsmallr
  let center : PParabolic.Space n := (r/2) • e
  have hclosed : closure (PParabolic.Examples.euclideanBallAt center (sigma*r)) =
      {x | PParabolic.spatialLength (x-center) ≤ sigma*r} :=
    PParabolic.Examples.closure_euclideanBallAt_eq center (mul_pos hsigma.1 hr)
  have hspatial : closure (PParabolic.Examples.euclideanBallAt center (sigma*r)) ⊆
      PParabolic.euclideanBall r ∩ Dᶜ := by
    rw [hclosed]
    intro x hx
    have hxold : PParabolic.spatialLength (x - (r/2) • e) ≤ r*Real.sin alpha/4 := by
      simpa [sigma, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, center] using hx
    exact hset hxold
  refine ⟨hq, ?_, ?_⟩
  · exact hspatial.trans Set.inter_subset_left
  · intro z hz
    rcases hz with ⟨hx, ht⟩
    have hx' := hspatial hx
    have hnot : z ∉ T.theta := by
      intro hmem
      rw [hT] at hmem
      exact hx'.2 hmem.1
    exact ⟨hnot, ⟨subset_closure hx'.1, ht⟩⟩

/-- The exterior cone gives a fixed positive lower bound for the intrinsic
increments on every sufficiently late scale, hence divergence at each height.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.flat_cone_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n))
    (D : Set (PParabolic.Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : PParabolic.Space n) ∈ frontier D)
    (e : PParabolic.Space n) (he : PParabolic.spatialLength e = 1) (alpha r0 : ℝ)
    (halpha : 0 < alpha) (halpha2 : alpha ≤ Real.pi/2) (hr0 : 0 < r0)
    (hcone : ∀ x : PParabolic.Space n, PParabolic.spatialLength x < r0 →
      Real.cos alpha * PParabolic.spatialLength x ≤ ∑ i, x i * e i → x ∉ D)
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = {z : PParabolic.Space n × ℝ | z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 1}) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      hp.elim Or.inl (fun h => Or.inr h.1)
    let hpn : p.val < n := hp.elim
      (fun h => lt_of_lt_of_le h.2 (by exact_mod_cast hn)) (fun h => h.2)
    let sigma := Real.sin alpha / 4
    let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
      (PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds alpha halpha halpha2).1
      (PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds alpha halpha halpha2).2 T.threshold_pos
    ∀ (a : ℝ) (ha : 0 < a),
      (∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → eta*a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j) ∧
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha) := by
  dsimp only
  obtain ⟨hpc, hpn, hneq2⟩ := Wiener.Examples.flat_range_parameters hn p hp
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    hp.elim Or.inl (fun h => Or.inr h.1)
  let sigma : ℝ := Real.sin alpha / 4
  have hsigma := PParabolic.Examples.Internal.Examples.flat_cone_sigma_bounds alpha halpha halpha2
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
    hsigma.1 hsigma.2 T.threshold_pos
  intro a ha
  let q : ℝ := eta*a
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma T.threshold hn p.one_lt hpn
    hsigma.1 hsigma.2 T.threshold_pos
  have hq : 0 < q := by dsimp [q]; exact mul_pos heta.2.1 ha
  have hqeta : q ≤ eta*a := by rfl
  have hgeom := Wiener.Examples.flat_cone_inclusion hn p hp D hDo hDb hD0 e he alpha r0
    halpha halpha2 hr0 hcone T hT a ha
  obtain ⟨j0, htail⟩ := hgeom
  let J := max 1 j0
  have hJ : 1 ≤ J := le_max_left _ _
  have hgeometry : ∀ j : ℕ, J ≤ j → ∃ y : PParabolic.Space n,
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
        PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq := by
    intro j hj
    obtain ⟨hqj, hball, hK⟩ := htail j (le_trans (le_max_right _ _) hj)
    refine ⟨(PParabolic.intrinsicRadius p j q hq / 2) • e, ?_, ?_⟩
    · simpa [q, sigma] using hball
    · simpa [q, sigma] using hK
  have hfixed := PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_fixed_q_divergence hn p hpc hpn
    hneq2 sigma hsigma.1 hsigma.2 T a ha q hq hqeta J hJ hgeometry
  refine ⟨⟨J, ?_⟩, hfixed.2⟩
  · intro j hj
    simpa [q] using hfixed.1 j hj

end Wiener.Examples

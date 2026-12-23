/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.Lipschitz.Geometry
public import PParabolic.Examples.BallBand.SingularRatio
import PParabolic.Examples.PowerDomain.PowerDomain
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

open Filter Set Topology Wiener Wiener.Sufficiency
open scoped Topology

namespace Wiener.Examples

private theorem lipschitz_singular_exponent_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) :
    1 < p.val ∧ p.val < n := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hpc1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
    rw [lt_div_iff₀ hden]
    nlinarith [hn1]
  have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨lt_trans hpc1 hp.1, lt_of_lt_of_le hp.2 hnreal⟩

private theorem lipschitz_intrinsic_time_tendsto_zero_singular :
    Tendsto PParabolic.intrinsicTime atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)

/-- For `1 / p ≤ γ` the graph-displacement ratio `M (4 s_j)^γ / r_j(q)` is bounded by
`4^γ M q^((2 - p) / p)`, uniformly in `j`, because `s_j ≤ 1`; proof of
`prop:g-lipschitz-singular` (forthcoming revision of arXiv:2610.26466). -/
private theorem lipschitz_singular_displacement_ratio_le {n : ℕ}
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (M γ q : ℝ) (hM : 0 ≤ M) (hγ : 1 / p.val ≤ γ)
    (j : ℕ) (hj : 1 ≤ j) (hq : 0 < q) :
    M * (4 * PParabolic.intrinsicTime j) ^ γ / PParabolic.intrinsicRadius p j q hq ≤
      4 ^ γ * M * q ^ ((2 - p.val) / p.val) := by
  have hγpos : 0 < γ := (one_div_pos.mpr p.pos).trans_le hγ
  have hspos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hsle : PParabolic.intrinsicTime j ≤ 1 := by
    change (2 : ℝ)⁻¹ ^ j ≤ 1
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have htimePow : PParabolic.intrinsicTime j ^ (γ - 1 / p.val) ≤ 1 :=
    Real.rpow_le_one hspos.le hsle (sub_nonneg.mpr hγ)
  have hfactor : 0 ≤ 4 ^ γ * M * q ^ ((2 - p.val) / p.val) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) γ) hM) (Real.rpow_nonneg hq.le _)
  rw [PParabolic.Examples.Internal.Examples.lipschitz_displacement_ratio p (Or.inl hp)
    M γ q hM hγpos j hj hq, show -(p.val - 2) / p.val = (2 - p.val) / p.val by ring]
  exact mul_le_of_le_one_right hfactor htimePow

/-- For a fixed increment `q` with `4^γ M q^((2 - p) / p) ≤ 1 / 4`, every sufficiently late test
cylinder of a singular Lipschitz graph domain has its closure in the intrinsic test set
`K_{j,q}`; proof of `prop:g-lipschitz-singular` (forthcoming revision of arXiv:2610.26466). -/
theorem _root_.PParabolic.Examples.Internal.Lipschitz.lipschitz_singular_tail_conductor {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
    (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (ρ duration M γ : ℝ) (hρ : 0 < ρ) (hDuration : 0 < duration)
    (hM : 0 ≤ M) (hγ : 1 / p.val ≤ γ) (hγ1 : γ ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ duration M γ f)
    (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O ρ duration f)
    (q : ℝ) (hq : 0 < q)
    (hsmall : 4 ^ γ * M * q ^ ((2 - p.val) / p.val) ≤ 1 / 4) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      ∀ data : PParabolic.IntrinsicData n p, data.theta = Θ →
      ∀ j : ℕ, j₀ ≤ j → ∃ y : PParabolic.Space n,
        closure (PParabolic.Examples.euclideanBallAt y
            ((1 / (8 * (1 + M))) * PParabolic.intrinsicRadius p j q hq)) ⊆
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
        closure (PParabolic.Examples.euclideanBallAt y
            ((1 / (8 * (1 + M))) * PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
            PParabolic.intrinsicTestSet data j q hq := by
  have hradiusLimit :=
    (PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity hn p (Or.inl hp)).1 q hq
  have hradiusEventually : ∀ᶠ j : ℕ in atTop,
      PParabolic.intrinsicRadius p j q hq < ρ :=
    hradiusLimit.eventually (Iio_mem_nhds hρ)
  have htimeEventually : ∀ᶠ j : ℕ in atTop, 4 * PParabolic.intrinsicTime j < duration := by
    filter_upwards [lipschitz_intrinsic_time_tendsto_zero_singular.eventually
      (Iio_mem_nhds (show 0 < duration / 4 from div_pos hDuration (by norm_num)))] with j hj
    change PParabolic.intrinsicTime j < duration / 4 at hj
    exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 4)).1 hj
  obtain ⟨jbase, hjbase⟩ :=
    Filter.eventually_atTop.1 (hradiusEventually.and htimeEventually)
  refine ⟨max jbase 1, le_max_right _ _, ?_⟩
  intro data hdata j hj
  obtain ⟨hradius, htime⟩ := hjbase j ((le_max_left jbase 1).trans hj)
  have hjpositive : 1 ≤ j := (le_max_right jbase 1).trans hj
  have hratio :=
    (lipschitz_singular_displacement_ratio_le p hp M γ q hM hγ j hjpositive hq).trans hsmall
  have hradiusPos :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hdisplacement : M * (4 * PParabolic.intrinsicTime j) ^ γ ≤
      PParabolic.intrinsicRadius p j q hq / 4 := by
    simpa only [div_mul_eq_mul_div₀, one_mul] using (div_le_iff₀ hradiusPos).mp hratio
  have hgraph' : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation
      hn data.theta O ρ duration f := hdata.symm ▸ hgraph
  refine ⟨(-(PParabolic.intrinsicRadius p j q hq / 2)) •
    O (PParabolic.Examples.Internal.Examples.graphLastUnit hn), ?_⟩
  exact PParabolic.Examples.Internal.Examples.lipschitz_graph_conductor hn p (Or.inl hp) data O hO
    ρ duration M γ hρ hDuration hM hγ hγ1 f hf0 hmod hgraph' j q hq hradius htime hdisplacement

/-- In the singular range, a fixed multiple q = eta_sigma a gives the
rotated closed ball below every graph with gamma > 1/p, on a tail that works
for every intrinsic datum on the graph domain.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_singular_q_supercritical {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
    (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (ρ duration M γ : ℝ) (hρ : 0 < ρ) (hDuration : 0 < duration)
    (hM : 0 ≤ M) (hγ : 1 / p.val < γ) (hγ1 : γ ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ duration M γ f)
    (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O ρ duration f) :
    ∀ Cstar : ℝ, ∀ hC : 0 < Cstar, ∀ a : ℝ, 0 < a →
      let σ : ℝ := 1 / (8 * (1 + M))
      let η : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ Cstar hn
        (by exact (Wiener.Examples.lipschitz_singular_exponent_bounds hn p hp).1)
        (by exact (Wiener.Examples.lipschitz_singular_exponent_bounds hn p hp).2)
        (by dsimp [σ]; positivity)
        (by
          dsimp [σ]
          have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
          have hdenpos : 0 < 8 * (1 + M) := by positivity
          exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden]))
        hC
      let q : ℝ := η * a
      ∃ hq : 0 < q, ∃ j0 : ℕ,
        ∀ data : PParabolic.IntrinsicData n p, data.theta = Θ → data.threshold = Cstar →
        ∀ j ≥ j0,
          let r : ℝ := PParabolic.intrinsicRadius p j q hq
          let y : PParabolic.Space n := (-(r / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
          4 ^ γ * M * q ^ ((2 - p.val) / p.val) *
              PParabolic.intrinsicTime j ^ (γ - 1 / p.val) ≤ 1 / 4 ∧
          r < ρ ∧ 4 * PParabolic.intrinsicTime j < duration ∧
          closure (PParabolic.Examples.euclideanBallAt y ((1 / (8 * (1 + M))) * r)) ⊆
            PParabolic.euclideanBall r ∧
          closure (PParabolic.Examples.euclideanBallAt y ((1 / (8 * (1 + M))) * r)) ×ˢ
            Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
              PParabolic.intrinsicTestSet data j q hq := by
  intro Cstar hC a ha
  have hpBounds := Wiener.Examples.lipschitz_singular_exponent_bounds hn p hp
  let σ : ℝ := 1 / (8 * (1 + M))
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσlt : σ < 1 := by
    dsimp [σ]
    have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
    have hdenpos : 0 < 8 * (1 + M) := by positivity
    exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden])
  let η : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ Cstar hn
    hpBounds.1 hpBounds.2 hσpos hσlt hC
  have hη := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val σ Cstar hn
    hpBounds.1 hpBounds.2 hσpos hσlt hC
  have hηpos : 0 < η := by simpa [η] using hη.2.1
  let q : ℝ := η * a
  have hq : 0 < q := by dsimp [q]; exact mul_pos hηpos ha
  have hradius := (PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity hn p (Or.inl hp)).1 q hq
  have hradiusEventually : ∀ᶠ j : ℕ in atTop,
      PParabolic.intrinsicRadius p j q hq < ρ := hradius.eventually (Iio_mem_nhds hρ)
  let δ : ℝ := γ - 1 / p.val
  have hδ : 0 < δ := by dsimp [δ]; linarith [hγ]
  have htimePow : Tendsto (fun j : ℕ => PParabolic.intrinsicTime j ^ δ) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ δ) 0 :=
      Real.continuousAt_rpow_const 0 _ (.inr hδ.le)
    have h := hcont.tendsto.comp Wiener.Examples.lipschitz_intrinsic_time_tendsto_zero_singular
    have hzero : (0 : ℝ) ^ δ = 0 := Real.zero_rpow hδ.ne'
    rw [hzero] at h
    convert h using 1
    ext j
    rfl
  let A : ℝ := 4 ^ γ * M * q ^ ((2 - p.val) / p.val)
  have hratioEventually : ∀ᶠ j : ℕ in atTop,
      A * PParabolic.intrinsicTime j ^ δ < 1 / 4 := by
    have hlimit := htimePow.const_mul A
    have hzero : A * 0 = 0 := by ring
    rw [hzero] at hlimit
    exact hlimit.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have htimeEventually : ∀ᶠ j : ℕ in atTop,
      4 * PParabolic.intrinsicTime j < duration := by
    filter_upwards [Wiener.Examples.lipschitz_intrinsic_time_tendsto_zero_singular.eventually
      (Iio_mem_nhds (show 0 < duration / 4 by positivity))] with j hj
    change PParabolic.intrinsicTime j < duration / 4 at hj
    nlinarith
  obtain ⟨jbase, hjbase⟩ :=
    Filter.eventually_atTop.1 (hradiusEventually.and (hratioEventually.and htimeEventually))
  let j0 : ℕ := max jbase 1
  refine ⟨hq, j0, ?_⟩
  intro data hdata hthreshold j hj
  have hjbase' : jbase ≤ j := le_trans (le_max_left _ _) hj
  have hjpositive : 1 ≤ j := le_trans (le_max_right _ _) hj
  have hradius' : PParabolic.intrinsicRadius p j q hq < ρ := (hjbase j hjbase').1
  have hratio' : A * PParabolic.intrinsicTime j ^ δ < 1 / 4 := (hjbase j hjbase').2.1
  have htime' : 4 * PParabolic.intrinsicTime j < duration := (hjbase j hjbase').2.2
  have hgammaPos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr p.pos) (le_of_lt hγ)
  have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n) := Or.inl hp
  have hratio := PParabolic.Examples.Internal.Examples.lipschitz_displacement_ratio p hpRange M γ q hM hgammaPos j hjpositive hq
  have hqexp : -(p.val - 2) / p.val = (2 - p.val) / p.val := by ring
  have hratioFormula :
      M * (4 * PParabolic.intrinsicTime j) ^ γ / PParabolic.intrinsicRadius p j q hq =
        A * PParabolic.intrinsicTime j ^ δ := by
    rw [hqexp] at hratio
    dsimp [A, δ]
    exact hratio
  have hradiusPos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hdisplacementRatio :
      M * (4 * PParabolic.intrinsicTime j) ^ γ / PParabolic.intrinsicRadius p j q hq ≤ 1 / 4 := by
    rw [hratioFormula]
    exact hratio'.le
  have hdisplacementMul := (div_le_iff₀ hradiusPos).1 hdisplacementRatio
  have hdisplacement : M * (4 * PParabolic.intrinsicTime j) ^ γ ≤
      PParabolic.intrinsicRadius p j q hq / 4 := by
    calc
      M * (4 * PParabolic.intrinsicTime j) ^ γ ≤ (1 / 4) * PParabolic.intrinsicRadius p j q hq :=
        hdisplacementMul
      _ = PParabolic.intrinsicRadius p j q hq / 4 := by ring
  have hgraph' : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn data.theta O ρ duration f := by
    rw [hdata]
    exact hgraph
  have hp1 : 1 / p.val ≤ γ := le_of_lt hγ
  have hconductor := PParabolic.Examples.Internal.Examples.lipschitz_graph_conductor hn p hpRange data O hO
    ρ duration M γ hρ hDuration hM hp1 hγ1 f hf0 hmod hgraph'
    j q hq hradius' htime' hdisplacement
  dsimp only at hconductor ⊢
  exact ⟨hratio'.le, hradius', htime', hconductor.1, hconductor.2⟩

/-- One fixed increment `0 < q ≤ c` with `4^γ M q^((2 - p) / p) ≤ 1 / 4`, chosen independently of
`j` and of whether `γ = 1 / p`; proof of `prop:g-lipschitz-singular` (forthcoming revision of
arXiv:2610.26466). -/
theorem _root_.PParabolic.Examples.Internal.Lipschitz.lipschitz_singular_exists_fixed_q
    (p : PParabolic.Exponent) (hp2 : p.val < 2) (M γ c : ℝ) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ q : ℝ, 0 < q ∧ q ≤ c ∧ 4 ^ γ * M * q ^ ((2 - p.val) / p.val) ≤ 1 / 4 := by
  let κ : ℝ := 4 ^ γ * M
  have hκ : 0 ≤ κ := mul_nonneg (Real.rpow_nonneg (by norm_num) γ) hM
  have hgap : 0 < 2 - p.val := sub_pos.mpr hp2
  have hδ : 0 < (2 - p.val) / p.val := div_pos hgap p.pos
  let b : ℝ := 1 / (4 * (1 + κ))
  have hden : 0 < 4 * (1 + κ) := by positivity
  have hb : 0 < b := one_div_pos.mpr hden
  let q₀ : ℝ := b ^ (p.val / (2 - p.val))
  have hq₀ : 0 < q₀ := Real.rpow_pos_of_pos hb _
  have hexp : p.val / (2 - p.val) * ((2 - p.val) / p.val) = 1 := by
    field_simp [hgap.ne', p.pos.ne']
  have hq₀pow : q₀ ^ ((2 - p.val) / p.val) = b := by
    dsimp only [q₀]
    rw [← Real.rpow_mul hb.le, hexp, Real.rpow_one]
  let q := min c q₀
  have hq : 0 < q := lt_min hc hq₀
  have hqpow : q ^ ((2 - p.val) / p.val) ≤ b := by
    rw [← hq₀pow]
    exact Real.rpow_le_rpow hq.le (min_le_right c q₀) hδ.le
  have hκb : κ * b ≤ 1 / 4 := by
    change κ * (1 / (4 * (1 + κ))) ≤ 1 / 4
    rw [mul_one_div]
    apply (div_le_iff₀ hden).2
    linarith
  exact ⟨q, hq, min_le_left c q₀, (mul_le_mul_of_nonneg_left hqpow hκ).trans hκb⟩

/-- At the critical singular exponent, choose q using only a, n, p, M, and
C_*. For every graph with those parameters, the corresponding closed balls lie
below the graph on a tail.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_singular_q_critical {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (M : ℝ) (hM : 0 ≤ M) (Cstar : ℝ) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) :
    let σ : ℝ := 1 / (8 * (1 + M))
    let η : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ Cstar hn
      (by exact (Wiener.Examples.lipschitz_singular_exponent_bounds hn p hp).1)
      (by exact (Wiener.Examples.lipschitz_singular_exponent_bounds hn p hp).2)
      (by dsimp [σ]; positivity)
      (by
        dsimp [σ]
        have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
        have hdenpos : 0 < 8 * (1 + M) := by positivity
        exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden]))
      hC
    ∃ q : ℝ, ∃ hq : 0 < q,
      q ≤ η * a ∧
      4 ^ (1 / p.val) * M * q ^ ((2 - p.val) / p.val) ≤ 1 / 4 ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ)) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
        (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
        (ρ duration : ℝ) (hρ : 0 < ρ) (hDuration : 0 < duration)
        (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
        (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ duration M (1 / p.val) f)
        (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O ρ duration f),
        ∃ j0 : ℕ,
          ∀ data : PParabolic.IntrinsicData n p, data.theta = Θ → data.threshold = Cstar →
          ∀ j ≥ j0,
            let r : ℝ := PParabolic.intrinsicRadius p j q hq
            let y : PParabolic.Space n := (-(r / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
            closure (PParabolic.Examples.euclideanBallAt y ((1 / (8 * (1 + M))) * r)) ⊆
              PParabolic.euclideanBall r ∧
            closure (PParabolic.Examples.euclideanBallAt y ((1 / (8 * (1 + M))) * r)) ×ˢ
              Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
                PParabolic.intrinsicTestSet data j q hq := by
  have hpBounds := Wiener.Examples.lipschitz_singular_exponent_bounds hn p hp
  let σ : ℝ := 1 / (8 * (1 + M))
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσlt : σ < 1 := by
    dsimp [σ]
    have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
    have hdenpos : 0 < 8 * (1 + M) := by positivity
    exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden])
  let η : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ Cstar hn
    hpBounds.1 hpBounds.2 hσpos hσlt hC
  have hη := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val σ Cstar hn
    hpBounds.1 hpBounds.2 hσpos hσlt hC
  have hηpos : 0 < η := by simpa [η] using hη.2.1
  let κ : ℝ := 4 ^ (1 / p.val) * M
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  let δ : ℝ := (2 - p.val) / p.val
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (by linarith [hp.2]) p.pos
  let b : ℝ := 1 / (4 * (1 + κ))
  have hb : 0 < b := by dsimp [b]; positivity
  let q₀ : ℝ := b ^ (p.val / (2 - p.val))
  have hq₀ : 0 < q₀ := by dsimp [q₀]; exact Real.rpow_pos_of_pos hb _
  have hexp : p.val / (2 - p.val) * ((2 - p.val) / p.val) = 1 := by
    field_simp [ne_of_gt (show 0 < 2 - p.val by linarith [hp.2]), p.pos.ne']
  have hq₀formula : q₀ ^ δ = b := by
    dsimp [q₀, δ]
    rw [← Real.rpow_mul hb.le, hexp, Real.rpow_one]
  have haη : 0 < η * a := mul_pos hηpos ha
  let q : ℝ := min (η * a) q₀
  have hq : 0 < q := by dsimp [q]; exact lt_min haη hq₀
  have hqη : q ≤ η * a := min_le_left _ _
  have hqq₀ : q ≤ q₀ := min_le_right _ _
  have hqpow : q ^ δ ≤ b := by
    calc
      q ^ δ ≤ q₀ ^ δ := Real.rpow_le_rpow hq.le hqq₀ hδ.le
      _ = b := hq₀formula
  have hkb : κ * b ≤ 1 / 4 := by
    dsimp [b]
    have hden : 0 < 4 * (1 + κ) := by positivity
    rw [one_div]
    change κ / (4 * (1 + κ)) ≤ 1 / 4
    apply (div_le_iff₀ hden).2
    nlinarith [hκ]
  have hsmall : κ * q ^ δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hqpow hκ).trans hkb
  refine ⟨q, hq, hqη, ?_, ?_⟩
  · dsimp [κ, δ] at hsmall ⊢
    exact hsmall
  · intro Θ O hO ρ duration hρ hDuration f hf0 hmod hgraph
    have hradius := (PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity hn p (Or.inl hp)).1 q hq
    have hradiusEventually : ∀ᶠ j : ℕ in atTop,
        PParabolic.intrinsicRadius p j q hq < ρ := hradius.eventually (Iio_mem_nhds hρ)
    have htimeEventually : ∀ᶠ j : ℕ in atTop,
        4 * PParabolic.intrinsicTime j < duration := by
      filter_upwards [Wiener.Examples.lipschitz_intrinsic_time_tendsto_zero_singular.eventually
        (Iio_mem_nhds (show 0 < duration / 4 by positivity))] with j hj
      change PParabolic.intrinsicTime j < duration / 4 at hj
      nlinarith
    obtain ⟨jbase, hjbase⟩ :=
      Filter.eventually_atTop.1 (hradiusEventually.and htimeEventually)
    let j0 : ℕ := max jbase 1
    refine ⟨j0, ?_⟩
    intro data hdata hthreshold j hj
    have hjbase' : jbase ≤ j := le_trans (le_max_left _ _) hj
    have hjpositive : 1 ≤ j := le_trans (le_max_right _ _) hj
    have hradius' : PParabolic.intrinsicRadius p j q hq < ρ := (hjbase j hjbase').1
    have htime' : 4 * PParabolic.intrinsicTime j < duration := (hjbase j hjbase').2
    have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
        (2 < p.val ∧ p.val < n) := Or.inl hp
    have hgammaPos : 0 < 1 / p.val := one_div_pos.mpr p.pos
    have hgammaLe : 1 / p.val ≤ 1 := by
      rw [one_div]
      exact (inv_le_one₀ p.pos).2 hpBounds.1.le
    have hratio := PParabolic.Examples.Internal.Examples.lipschitz_displacement_ratio p hpRange M (1 / p.val)
      q hM hgammaPos j hjpositive hq
    have hqexp : -(p.val - 2) / p.val = δ := by
      dsimp [δ]
      ring
    have hratioFormula :
        M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) /
          PParabolic.intrinsicRadius p j q hq = κ * q ^ δ := by
      rw [hqexp] at hratio
      dsimp [κ, δ]
      simpa only [sub_self, Real.rpow_zero, mul_one] using hratio
    have hradiusPos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hdisplacementRatio :
        M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) /
          PParabolic.intrinsicRadius p j q hq ≤ 1 / 4 := by
      rw [hratioFormula]
      exact hsmall
    have hdisplacementMul := (div_le_iff₀ hradiusPos).1 hdisplacementRatio
    have hdisplacement : M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
        PParabolic.intrinsicRadius p j q hq / 4 := by
      calc
        M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
            (1 / 4) * PParabolic.intrinsicRadius p j q hq := hdisplacementMul
        _ = PParabolic.intrinsicRadius p j q hq / 4 := by ring
    have hgraph' : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn data.theta O ρ duration f := by
      rw [hdata]
      exact hgraph
    have hconductor := PParabolic.Examples.Internal.Examples.lipschitz_graph_conductor hn p hpRange data O hO
      ρ duration M (1 / p.val) hρ hDuration hM le_rfl hgammaLe
      f hf0 hmod hgraph' j q hq hradius' htime' hdisplacement
    dsimp only at hconductor ⊢
    exact ⟨hconductor.1, hconductor.2⟩

end Wiener.Examples

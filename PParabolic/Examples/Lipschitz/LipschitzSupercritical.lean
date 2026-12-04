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

private theorem lipschitz_intrinsic_time_tendsto_zero :
    Tendsto PParabolic.intrinsicTime atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)

/-- The critical displacement ratio is small at every intrinsic scale for a
choice qstar depending only on p and M. The graph cylinder then fits on a tail.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_series_qstar_choice (p : PParabolic.Exponent) (hp : 2 < p.val)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ qstar : ℝ, ∃ hqstar : 0 < qstar,
      4 ^ (1 + 1 / p.val) * M ≤ qstar ^ ((p.val - 2) / p.val) ∧
      ∀ {n : ℕ} (hn : 2 ≤ n) (hpn : p.val < n),
        (∀ j ≥ 1,
          M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
            PParabolic.intrinsicRadius p j qstar hqstar / 4) ∧
        ∀ (Θ : Set (PParabolic.Space n × ℝ)) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
          (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
          (ρ duration : ℝ) (hρ : 0 < ρ) (hDuration : 0 < duration)
          (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
          (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ duration M (1 / p.val) f)
          (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O ρ duration f),
          ∃ j0 : ℕ, ∀ data : PParabolic.IntrinsicData n p, data.theta = Θ →
            ∀ j ≥ j0,
              let σ : ℝ := 1 / (8 * (1 + M))
              let r : ℝ := PParabolic.intrinsicRadius p j qstar hqstar
              let y : PParabolic.Space n := (-(r / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
              r < ρ ∧ 4 * PParabolic.intrinsicTime j < duration ∧
              closure (PParabolic.Examples.euclideanBallAt y (σ * r)) ⊆ PParabolic.euclideanBall r ∧
              closure (PParabolic.Examples.euclideanBallAt y (σ * r)) ×ˢ
                Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
                  PParabolic.intrinsicTestSet data j qstar hqstar := by
  let A : ℝ := 1 + 4 ^ (1 + 1 / p.val) * M
  let qstar : ℝ := A ^ (p.val / (p.val - 2))
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hqstar : 0 < qstar := by
    dsimp [qstar]
    exact Real.rpow_pos_of_pos hA _
  have hexp : p.val / (p.val - 2) * ((p.val - 2) / p.val) = 1 := by
    field_simp [ne_of_gt (show 0 < p.val - 2 by linarith), p.pos.ne']
  have hqformula : qstar ^ ((p.val - 2) / p.val) = A := by
    dsimp [qstar]
    rw [← Real.rpow_mul hA.le, hexp, Real.rpow_one]
  have hqcondition : 4 ^ (1 + 1 / p.val) * M ≤
      qstar ^ ((p.val - 2) / p.val) := by
    rw [hqformula]
    dsimp [A]
    linarith
  have hqpow : 0 < qstar ^ ((p.val - 2) / p.val) :=
    Real.rpow_pos_of_pos hqstar _
  have h4pow : (4 : ℝ) ^ (1 + 1 / p.val) =
      4 * (4 : ℝ) ^ (1 / p.val) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < (4 : ℝ)), Real.rpow_one]
  have hcoef : 4 ^ (1 / p.val) * M * qstar ^ (-(p.val - 2) / p.val) ≤ 1 / 4 := by
    have hcrit : 4 * (4 ^ (1 / p.val) * M) ≤
        qstar ^ ((p.val - 2) / p.val) := by
      calc
        4 * (4 ^ (1 / p.val) * M) = 4 ^ (1 + 1 / p.val) * M := by rw [h4pow]; ring
        _ ≤ qstar ^ ((p.val - 2) / p.val) := hqcondition
    have hnegexp : -(p.val - 2) / p.val = -((p.val - 2) / p.val) := by ring
    rw [hnegexp, Real.rpow_neg hqstar.le ((p.val - 2) / p.val)]
    have hdiv : 4 ^ (1 / p.val) * M /
        qstar ^ ((p.val - 2) / p.val) ≤ 1 / 4 := by
      apply (div_le_iff₀ hqpow).2
      nlinarith [hcrit, h4pow]
    simpa only [div_eq_mul_inv] using hdiv
  have hdisplacementAll {n : ℕ} (hn : 2 ≤ n) (hpn : p.val < n) :
      ∀ j ≥ 1,
        M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
          PParabolic.intrinsicRadius p j qstar hqstar / 4 := by
    intro j hj
    have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
        (2 < p.val ∧ p.val < n) := Or.inr ⟨hp, hpn⟩
    have hgammaPos : 0 < 1 / p.val := one_div_pos.mpr p.pos
    have hratio := PParabolic.Examples.Internal.Examples.lipschitz_displacement_ratio p hpRange M (1 / p.val)
      qstar hM hgammaPos j hj hqstar
    have hratio' :
        M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) /
          PParabolic.intrinsicRadius p j qstar hqstar =
          4 ^ (1 / p.val) * M * qstar ^ (-(p.val - 2) / p.val) := by
      simpa only [sub_self, Real.rpow_zero, mul_one] using hratio
    have hratioBound :
        M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) /
          PParabolic.intrinsicRadius p j qstar hqstar ≤ 1 / 4 := by
      rw [hratio']
      exact hcoef
    have hradiusPos := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j qstar hqstar).2.1
    have hdisplacementMul := (div_le_iff₀ hradiusPos).1 hratioBound
    calc
      M * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤
          (1 / 4) * PParabolic.intrinsicRadius p j qstar hqstar := hdisplacementMul
      _ = PParabolic.intrinsicRadius p j qstar hqstar / 4 := by ring
  refine ⟨qstar, hqstar, hqcondition, ?_⟩
  intro n hn hpn
  refine ⟨hdisplacementAll hn hpn, ?_⟩
  intro Θ O hO ρ duration hρ hDuration f hf0 hmod hgraph
  have hradius :=
    (PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity hn p (Or.inr ⟨hp, hpn⟩)).1 qstar hqstar
  have hradiusEventually : ∀ᶠ j : ℕ in atTop,
      PParabolic.intrinsicRadius p j qstar hqstar < ρ :=
    hradius.eventually (Iio_mem_nhds hρ)
  have htimeEventually : ∀ᶠ j : ℕ in atTop,
      4 * PParabolic.intrinsicTime j < duration := by
    filter_upwards [Wiener.Examples.lipschitz_intrinsic_time_tendsto_zero.eventually
      (Iio_mem_nhds (show 0 < duration / 4 by positivity))] with j hj
    change PParabolic.intrinsicTime j < duration / 4 at hj
    nlinarith
  obtain ⟨jbase, hjbase⟩ :=
    Filter.eventually_atTop.1 (hradiusEventually.and htimeEventually)
  let j0 : ℕ := max jbase 1
  refine ⟨j0, ?_⟩
  intro data hdata j hj
  have hjbase' : jbase ≤ j := le_trans (le_max_left _ _) hj
  have hjpositive : 1 ≤ j := le_trans (le_max_right _ _) hj
  have hradius' : PParabolic.intrinsicRadius p j qstar hqstar < ρ := (hjbase j hjbase').1
  have htime' : 4 * PParabolic.intrinsicTime j < duration := (hjbase j hjbase').2
  have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n) := Or.inr ⟨hp, hpn⟩
  have hgammaPos : 0 < 1 / p.val := one_div_pos.mpr p.pos
  have hgammaLe : 1 / p.val ≤ 1 := by
    rw [one_div]
    exact (inv_le_one₀ p.pos).2 (by linarith)
  have hdisplacement := hdisplacementAll hn hpn j hjpositive
  have hgraph' : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn data.theta O ρ duration f := by
    rw [hdata]
    exact hgraph
  have hconductor := PParabolic.Examples.Internal.Examples.lipschitz_graph_conductor hn p hpRange data O hO
    ρ duration M (1 / p.val) hρ hDuration hM le_rfl hgammaLe
    f hf0 hmod hgraph' j qstar hqstar hradius' htime' hdisplacement
  dsimp only at hconductor ⊢
  exact ⟨hradius', htime', hconductor.1, hconductor.2⟩

/-- For every height and every threshold, a supercritical time modulus makes
the fixed admissible increment q = eta_sigma a fit below the graph on a tail;
the tail index is uniform in the intrinsic scale L.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_series_item_i_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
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
        (by linarith [hp]) hpn
        (by dsimp [σ]; positivity)
        (by
          dsimp [σ]
          have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
          have hdenpos : 0 < 8 * (1 + M) := by positivity
          exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden]))
        hC
      let q : ℝ := η * a
      ∃ hq : 0 < q, ∃ j0 : ℕ, ∀ data : PParabolic.IntrinsicData n p,
        data.theta = Θ → data.threshold = Cstar →
        ∀ j ≥ j0,
          let r : ℝ := PParabolic.intrinsicRadius p j q hq
          let y : PParabolic.Space n := (-(r / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
          M * (4 * PParabolic.intrinsicTime j) ^ γ ≤ r / 4 ∧
          r < ρ ∧ 4 * PParabolic.intrinsicTime j < duration ∧
          closure (PParabolic.Examples.euclideanBallAt y ((1 / (8 * (1 + M))) * r)) ⊆
            PParabolic.euclideanBall r ∧
          closure (PParabolic.Examples.euclideanBallAt y ((1 / (8 * (1 + M))) * r)) ×ˢ
            Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
              PParabolic.intrinsicTestSet data j q hq := by
  intro Cstar hC a ha
  let σ : ℝ := 1 / (8 * (1 + M))
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσlt : σ < 1 := by
    dsimp [σ]
    have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
    have hdenpos : 0 < 8 * (1 + M) := by positivity
    exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden])
  let η : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ Cstar hn
    (by linarith [hp]) hpn hσpos hσlt hC
  have hη := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val σ Cstar hn
    (by linarith [hp]) hpn hσpos hσlt hC
  have hηpos : 0 < η := by simpa [η] using hη.2.1
  have hηle : η ≤ 1 / 2 := by simpa [η] using hη.2.2
  let q : ℝ := η * a
  have hq : 0 < q := by dsimp [q]; exact mul_pos hηpos ha
  have hqa : η * a ≤ a := by
    calc
      η * a ≤ (1 / 2) * a := mul_le_mul_of_nonneg_right hηle ha.le
      _ ≤ a := by nlinarith [ha]
  have hradius := (PParabolic.Examples.Internal.Examples.power_domain_radius_monotonicity hn p (Or.inr ⟨hp, hpn⟩)).1 q hq
  have hradiusEventually : ∀ᶠ j : ℕ in atTop,
      PParabolic.intrinsicRadius p j q hq < ρ := hradius.eventually (Iio_mem_nhds hρ)
  let δ : ℝ := γ - 1 / p.val
  have hδ : 0 < δ := by dsimp [δ]; linarith [hγ]
  have htimePow : Tendsto (fun j : ℕ => PParabolic.intrinsicTime j ^ δ) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ δ) 0 :=
      Real.continuousAt_rpow_const 0 _ (.inr hδ.le)
    have h := hcont.tendsto.comp Wiener.Examples.lipschitz_intrinsic_time_tendsto_zero
    have hzero : (0 : ℝ) ^ δ = 0 := Real.zero_rpow hδ.ne'
    rw [hzero] at h
    convert h using 1
    ext j
    rfl
  let A : ℝ := 4 ^ γ * M * q ^ (-(p.val - 2) / p.val)
  have hratioEventually : ∀ᶠ j : ℕ in atTop,
      A * PParabolic.intrinsicTime j ^ δ < 1 / 4 := by
    have hlimit := htimePow.const_mul A
    have hzero : A * 0 = 0 := by ring
    rw [hzero] at hlimit
    exact hlimit.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have htimeEventually : ∀ᶠ j : ℕ in atTop,
      4 * PParabolic.intrinsicTime j < duration := by
    filter_upwards [Wiener.Examples.lipschitz_intrinsic_time_tendsto_zero.eventually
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
  have hpRange : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n) := Or.inr ⟨hp, hpn⟩
  have hgammaPos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr p.pos) (le_of_lt hγ)
  have hgammaLe : 1 / p.val ≤ γ := le_of_lt hγ
  have hratio := PParabolic.Examples.Internal.Examples.lipschitz_displacement_ratio p hpRange M γ q hM hgammaPos j hjpositive hq
  have hratioFormula :
      M * (4 * PParabolic.intrinsicTime j) ^ γ / PParabolic.intrinsicRadius p j q hq =
        A * PParabolic.intrinsicTime j ^ δ := by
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
  have hconductor := PParabolic.Examples.Internal.Examples.lipschitz_graph_conductor hn p hpRange data O hO
    ρ duration M γ hρ hDuration hM hgammaLe hγ1 f hf0 hmod hgraph'
    j q hq hradius' htime' hdisplacement
  dsimp only at hconductor ⊢
  exact ⟨hdisplacement, hradius', htime', hconductor.1, hconductor.2⟩


end Wiener.Examples

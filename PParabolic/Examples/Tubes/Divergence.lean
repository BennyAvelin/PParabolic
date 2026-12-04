/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.Final
public import PParabolic.Examples.Tubes.Domains
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import PParabolic.Examples.Tubes.LateBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection Set
open Wiener.Examples.BallBand
open Filter
open scoped Topology

private theorem small_tube_singular_range {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n) :
    2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < n ∧ p.val ≠ 2 := by
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    nlinarith
  exact ⟨hfrac.trans hp, hpn, ne_of_gt hp⟩

/-- Every positive height gives a divergent intrinsic series for a small tube,
uniformly over all intrinsic data on that domain. -/
theorem _root_.PParabolic.Examples.Internal.Examples.small_tube_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Ioo (-1 : ℝ) 0, 0 < ζ t)
    (hζc : ContinuousOn ζ (Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ))
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) :
    ∀ (a : ℝ) (ha : 0 < a),
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  intro a ha
  have _hdomain := PParabolic.Examples.Internal.Examples.small_tube_bounded_open_boundary hn p ζ hζpos hζc hζo hb
  have ⟨hpc, _hpn', hneq2⟩ := Wiener.Examples.small_tube_singular_range hn p hp hpn
  have hpc' : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := hpc
  have hpUpper : p.val < n := hpn
  let sigma : ℝ := 1/8
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpUpper
    (by norm_num [sigma]) (by norm_num [sigma]) T.threshold_pos
  let q : ℝ := eta*a
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma T.threshold hn p.one_lt hpUpper
    (by norm_num [sigma]) (by norm_num [sigma]) T.threshold_pos
  have hq : 0 < q := by dsimp [q]; exact mul_pos heta.2.1 ha
  obtain ⟨_huniform, hlate⟩ := PParabolic.Examples.Internal.Examples.small_tube_late_ball_in_complement
    hn p hp hpUpper ζ hζpos hζc hζo hb T hT
  obtain ⟨j0, htail⟩ := hlate a ha
  let J : ℕ := max 1 j0
  have hJ : 1 ≤ J := le_max_left _ _
  have hgeometry : ∀ j : ℕ, J ≤ j →
      ∃ y : PParabolic.Space n,
        closure (PParabolic.Examples.euclideanBallAt y (sigma * PParabolic.intrinsicRadius p j q hq)) ⊆
          PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
        closure (PParabolic.Examples.euclideanBallAt y (sigma * PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq := by
    intro j hj
    have hj0 : j0 ≤ j := le_trans (le_max_right _ _) hj
    obtain ⟨hqj, _hzet, hball, hK⟩ := htail j hj0
    let center : PParabolic.Space n :=
      (PParabolic.intrinsicRadius p j q hq / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
    have hrad : sigma * PParabolic.intrinsicRadius p j q hq =
        PParabolic.intrinsicRadius p j q hq / 8 := by dsimp [sigma]; ring
    refine ⟨center, ?_, ?_⟩
    · rw [hrad]
      exact hball
    · rw [hrad]
      exact hK
  have hfixed := PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_fixed_q_divergence hn p hpc'
    hpUpper hneq2 sigma (by norm_num [sigma]) (by norm_num [sigma]) T a ha q hq
    (by dsimp [q]; exact le_of_eq rfl) J hJ hgeometry
  exact hfixed.2

end Wiener.Examples

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Examples.Lipschitz.Geometry
public import PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Examples.Tubes.Domains
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import PParabolic.Examples.PowerDomain.PowerDomain
import Mathlib.Tactic.FieldSimp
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
open Wiener Wiener.Sufficiency Set Filter
open scoped Topology

private theorem small_tube_uniform_little_o {p : PParabolic.Exponent} (ζ : ℝ → ℝ)
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ t ∈ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j),
      ζ t ≤ ε * PParabolic.intrinsicTime j ^ (1 / p.val) := by
  have hk : 0 < 1 / p.val := one_div_pos.mpr p.pos
  have hd : 0 < (4 : ℝ) ^ (1 / p.val) := Real.rpow_pos_of_pos (by norm_num) _
  let δ : ℝ := ε / (2 * (4 : ℝ) ^ (1 / p.val))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hd)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), ζ t / (-t) ^ (1 / p.val) < δ :=
    hζo.eventually (Iio_mem_nhds hδ)
  have hev' := eventually_nhdsWithin_iff.mp hev
  obtain ⟨R, hR, hRprop⟩ := Metric.eventually_nhds_iff.mp hev'
  have htime : Tendsto PParabolic.intrinsicTime atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hevtime : ∀ᶠ j : ℕ in atTop, PParabolic.intrinsicTime j < R/4 :=
    htime.eventually (Iio_mem_nhds (div_pos hR (by norm_num)))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hevtime
  refine ⟨J, ?_⟩
  intro j hj t ht
  have hs : 0 < PParabolic.intrinsicTime j := by
    dsimp [PParabolic.intrinsicTime]
    positivity
  have htneg : t < 0 := by
    have : -2*PParabolic.intrinsicTime j < 0 := by nlinarith [hs]
    linarith [ht.2]
  have hminus : 0 < -t := by linarith
  have hminusle : -t ≤ 4*PParabolic.intrinsicTime j := by linarith [ht.1]
  have htimeR : 4*PParabolic.intrinsicTime j < R := by nlinarith [hJ j hj]
  have hdist : dist t 0 < R := by
    have hdistEq : dist t 0 = -t := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (le_of_lt htneg)]
    rw [hdistEq]
    linarith [htimeR, hminusle]
  have hratio : ζ t / (-t) ^ (1/p.val) < δ := hRprop (y := t) hdist htneg
  have hpowpos : 0 < (-t) ^ (1/p.val) := Real.rpow_pos_of_pos hminus _
  have hratioEq : ζ t = (ζ t / (-t) ^ (1/p.val)) * (-t) ^ (1/p.val) := by
    field_simp [ne_of_gt hpowpos]
  have hpowle : (-t) ^ (1/p.val) ≤ (4*PParabolic.intrinsicTime j) ^ (1/p.val) :=
    Real.rpow_le_rpow hminus.le hminusle hk.le
  have hfac : (4*PParabolic.intrinsicTime j) ^ (1/p.val) =
      4 ^ (1/p.val) * PParabolic.intrinsicTime j ^ (1/p.val) :=
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le
  have hcoef : δ * (4 : ℝ) ^ (1/p.val) ≤ ε := by
    calc
      δ * (4 : ℝ) ^ (1/p.val) = ε/2 := by
        dsimp [δ]
        field_simp [ne_of_gt hd]
      _ ≤ ε := by linarith
  have hfinal : ζ t < ε * PParabolic.intrinsicTime j ^ (1/p.val) := by
    calc
      ζ t = (ζ t / (-t) ^ (1/p.val)) * (-t) ^ (1/p.val) := hratioEq
      _ < δ * (-t) ^ (1/p.val) := mul_lt_mul_of_pos_right hratio hpowpos
      _ ≤ δ * (4*PParabolic.intrinsicTime j) ^ (1/p.val) :=
        mul_le_mul_of_nonneg_left hpowle hδ.le
      _ = (δ * (4 : ℝ) ^ (1/p.val)) * PParabolic.intrinsicTime j ^ (1/p.val) := by rw [hfac]; ring
      _ ≤ ε * PParabolic.intrinsicTime j ^ (1/p.val) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hs.le _)
  exact le_of_lt hfinal

private theorem logarithmic_radius_exponent_pos (p : PParabolic.Exponent) (hp : 2 < p.val) :
    0 < (p.val - 2) / p.val := div_pos (sub_pos.mpr hp) p.pos

/-- A fixed increment for a sufficiently small tube yields an offset ball in
its complement cylinder on every late intrinsic band. The first conjunct is
the uniform little-o estimate on the whole band. -/
theorem _root_.PParabolic.Examples.Internal.Examples.small_tube_late_ball_in_complement
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (ζ : ℝ → ℝ)
    (_hζpos : ∀ t ∈ Ioo (-1 : ℝ) 0, 0 < ζ t)
    (_hζc : ContinuousOn ζ (Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (_hb : Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ))
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ t ∈ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j),
        ζ t ≤ ε * PParabolic.intrinsicTime j ^ (1/p.val)) ∧
    let sigma : ℝ := 1/8
    let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
      (by norm_num) (by norm_num) T.threshold_pos
    ∀ a : ℝ, 0 < a → ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
      let q := eta*a
      ∃ hq : 0 < q,
        let r := PParabolic.intrinsicRadius p j q hq
        (∀ t ∈ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j), ζ t ≤ r/4) ∧
        closure (PParabolic.Examples.euclideanBallAt ((r/2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) (r/8)) ⊆
          PParabolic.euclideanBall r ∧
        closure (PParabolic.Examples.euclideanBallAt ((r/2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) (r/8)) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro ε hε
    exact Wiener.Examples.small_tube_uniform_little_o (p := p) ζ hζo ε hε
  · let sigma : ℝ := 1/8
    let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
      (by norm_num [sigma]) (by norm_num [sigma]) T.threshold_pos
    intro a ha
    let q : ℝ := eta*a
    have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma T.threshold hn p.one_lt hpn
      (by norm_num [sigma]) (by norm_num [sigma]) T.threshold_pos
    have hq : 0 < q := by dsimp [q]; exact mul_pos heta.2.1 ha
    let alpha : ℝ := (p.val-2)/p.val
    have halpha : 0 < alpha := Wiener.Examples.logarithmic_radius_exponent_pos p hp
    let eps : ℝ := q^alpha/4
    have heps : 0 < eps := by dsimp [eps]; positivity
    obtain ⟨J, hlittle⟩ := Wiener.Examples.small_tube_uniform_little_o (p := p) ζ hζo eps heps
    let j0 := max 1 J
    refine ⟨j0, ?_⟩
    intro j hj
    have hj1 : 1 ≤ j := le_trans (le_max_left 1 J) hj
    have hJ : J ≤ j := le_trans (le_max_right 1 J) hj
    let r : ℝ := PParabolic.intrinsicRadius p j q hq
    have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
    have hradFactor : r = q^alpha * PParabolic.intrinsicTime j^(1/p.val) := by
      dsimp [r, alpha, PParabolic.intrinsicRadius]
      rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) hs.le]
      have hexp : (p.val-2) * (1/p.val) = (p.val-2)/p.val := by
        field_simp [p.pos.ne']
      rw [← Real.rpow_mul hq.le, hexp]
    have hzet (t : ℝ) (ht : t ∈ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) :
        ζ t ≤ r/4 := by
      have hsmall := hlittle j hJ t ht
      rw [hradFactor]
      dsimp [eps, alpha] at hsmall ⊢
      nlinarith [hsmall]
    have hC : 0 < r / (16*PParabolic.intrinsicTime j) := div_pos hr (by positivity)
    have hCcond : (r/(16*PParabolic.intrinsicTime j)) * (4*PParabolic.intrinsicTime j)^ (1:ℝ) ≤ r/4 := by
      have hsne : PParabolic.intrinsicTime j ≠ 0 := ne_of_gt hs
      rw [Real.rpow_one]
      field_simp [hsne]
      ring_nf
      linarith
    have hgeom := PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set hn p
      (r/(16*PParabolic.intrinsicTime j)) 1 hC (by norm_num)
      j hj1 q hq hCcond
    let center : PParabolic.Space n := (r/2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
    have hclosed : closure (PParabolic.Examples.euclideanBallAt center (r/8)) = PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      rw [PParabolic.Examples.closure_euclideanBallAt_eq center (by positivity)]
      rfl
    have hball : closure (PParabolic.Examples.euclideanBallAt center (r/8)) ⊆ PParabolic.euclideanBall r := by
      rw [hclosed]
      exact hgeom.2.1
    refine ⟨hq, hzet, hball, ?_⟩
    intro z hz
    rcases hz with ⟨hx, ht⟩
    have hx' : z.1 ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      rw [← hclosed]
      exact hx
    have hlower := (hgeom.1 z.1 hx').1
    have hnot : z ∉ T.theta := by
      intro hmem
      rw [hT] at hmem
      have htube := hmem.1
      have hupper := hzet z.2 ht
      have hgap : r/4 < 3*r/8 := by nlinarith [hr]
      change PParabolic.spatialLength z.1 < ζ z.2 at htube
      linarith
    exact ⟨hnot, ⟨subset_closure (hball hx), ht⟩⟩

end Wiener.Examples

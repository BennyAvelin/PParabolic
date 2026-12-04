/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.Classes

import PParabolic.Obstacle.Capacity.SuperToWeak
import Mathlib.Tactic

/-! Obstacle selection and flattening in the proof that locally bounded superparabolic functions are weak supersolutions.-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-- on the fixed outer
working-box closure, shift by its lower bound and use one infimal-convolution
sequence of continuous minorants. The same shift and height are retained for
every index, and the shifted input remains superparabolic on the original open
set.-/
theorem exists_continuous_minorants_on_outer_box {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun y => (u y : EReal)))
    (hloc : ∀ y ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ K : ℝ, ∀ w ∈ V ∩ U, |u w| ≤ K)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    let B := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z hz
    let m := B.lowerBound
    let M := B.upperBound
    let w : PParabolic.Space n × ℝ → ℝ := fun y => u y + (-m)
    PParabolic.IsSuperparabolic p U (fun y => (w y : EReal)) ∧
      ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, Continuous (ψ j) ∧
          ∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
            0 ≤ ψ j y ∧ ψ j y ≤ w y ∧ w y ≤ M - m) ∧
        (∀ y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
          Monotone (fun j => ψ j y) ∧
            Tendsto (fun j => ψ j y) atTop (𝓝 (w y))) ∧
        (∀ j x, ψ j x = sInf (Set.range fun y :
          PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B =>
            w y.1 + (j : ℝ) * dist x y.1)) := by
  classical
  dsimp only
  let B := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.localBoxFrame hn U hU u hloc z hz
  let m := B.lowerBound
  let M := B.upperBound
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y + (-m)
  let K : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B
  have hK : IsCompact K := by
    simpa [K] using PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_isCompact B
  have hKU : K ⊆ U := by
    change PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B ⊆ U
    exact B.outerClosed_subset_U
  have hwLSC : LowerSemicontinuousOn w K := by
    have huLSC : LowerSemicontinuousOn (fun y => (u y : EReal)) K :=
      hu.1.mono hKU
    have huReal : LowerSemicontinuousOn u K := by
      intro y hy a ha
      have hh := huLSC y hy (a : EReal) (EReal.coe_lt_coe_iff.mpr ha)
      filter_upwards [hh] with y' hy'
      exact EReal.coe_lt_coe_iff.mp hy'
    dsimp [w]
    exact huReal.add lowerSemicontinuousOn_const
  have hKnonempty : K.Nonempty := by
    have hzInnerClosed :
        z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerClosed B :=
      subset_closure B.point_mem_inner
    have hzOuter :
        z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.innerClosed_subset_outerOpen B hzInnerClosed
    exact ⟨z, by
      change z ∈ closure (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
      exact subset_closure hzOuter⟩
  have hwBounds : ∀ y ∈ K, 0 ≤ w y ∧ w y ≤ M - m := by
    intro y hy
    have hy' : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox
        B.outerLo B.outerHi B.bottomTime B.topTime) := by
      change y ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B at hy
      exact hy
    have huy := B.bounds_on_outerClosed y hy'
    constructor <;> dsimp [w, M, m] <;> linarith
  have hshift : PParabolic.IsSuperparabolic p U (fun y => (w y : EReal)) := by
    simpa [w] using
      PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
        p U u hu (-m)
  obtain ⟨ψ, hψ, hlim, hform⟩ :=
    Wiener.Comparison.exists_increasing_continuous_infimal_convolution_minorants_on_compact
      K hK hKnonempty w hwLSC (M - m) hwBounds
  refine ⟨hshift, ⟨ψ, ?_, ?_, ?_⟩⟩
  · intro j
    refine ⟨(hψ j).1, ?_⟩
    intro y hy
    have hb := (hψ j).2 y (by simpa [K] using hy)
    have hwy := hwBounds y (by simpa [K] using hy)
    exact ⟨hb.1, hb.2, hwy.2⟩
  · intro y hy
    exact hlim y (by simpa [K] using hy)
  · intro j x
    simpa [K] using hform j x


set_option autoImplicit false


/-- A fixed uniformly close continuous obstacle and a fixed compactly contained open
neighborhood on which it is constant.
-/
structure FlattenedObstacle {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z₀ : Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (ψ : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ) (z : Space n × ℝ)
    (ε : ℝ) where
  /-- the one modified obstacle passed to the recurrent iteration. -/
  modified : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ
  /-- the one open set on which `modified` is constant. -/
  neighborhood : Set (Space n × ℝ)
  /-- the value taken by `modified` throughout `neighborhood`. -/
  flatValue : ℝ
  /-- the selected interior point lies in the flat neighborhood. -/
  point_mem_neighborhood : z ∈ neighborhood
  /-- the selected flat neighborhood is open in space-time. -/
  neighborhood_isOpen : IsOpen neighborhood
  /-- the closure of the exact selected neighborhood is compact. -/
  neighborhood_closure_isCompact : IsCompact (closure neighborhood)
  /-- the closure of the exact selected neighborhood stays in the outer interior. -/
  neighborhood_closure_subset_outer :
    closure neighborhood ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B
  /-- the modified obstacle is constant on the exact selected neighborhood. -/
  constant_on_neighborhood : ∀ y : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
    y.1 ∈ neighborhood → modified y = flatValue
  /-- uniform, hence sup-norm, distance from the original obstacle is at most `ε`. -/
  uniform_distance_le : ∀ y : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
    dist (modified y) (ψ y) ≤ ε
  /-- the modified obstacle remains bounded on the closed outer cylinder. -/
  modified_bounded : ∃ M : ℝ, ∀ y : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B,
    |modified y| ≤ M

/-- the radial cutoff
used to interpolate the obstacle takes values in `[0,1]`.-/
theorem flatten_cutoff_bounds {d r : ℝ} :
    0 ≤ min 1 (max 0 ((d - r / 2) / (r / 2))) ∧
      min 1 (max 0 ((d - r / 2) / (r / 2))) ≤ 1 := by
  constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _

/-- the radial cutoff
vanishes on the inner half-ball.-/
theorem flatten_cutoff_zero {d r : ℝ} (hr : 0 < r)
    (hd : d ≤ r / 2) : min 1 (max 0 ((d - r / 2) / (r / 2))) = 0 := by
  have hr2 : 0 < r / 2 := by positivity
  have hq : (d - r / 2) / (r / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (le_of_lt hr2)
  calc
    min 1 (max 0 ((d - r / 2) / (r / 2))) = min 1 0 := by
      exact congrArg (min 1) (max_eq_left hq)
    _ = 0 := min_eq_right (by norm_num)

/-- the radial cutoff
equals one outside the transition ball.-/
theorem flatten_cutoff_one {d r : ℝ} (hr : 0 < r)
    (hd : r ≤ d) : min 1 (max 0 ((d - r / 2) / (r / 2))) = 1 := by
  have hr2 : 0 < r / 2 := by positivity
  have hq : 1 ≤ (d - r / 2) / (r / 2) := by
    apply (le_div_iff₀ hr2).2
    nlinarith
  have hq0 : 0 ≤ (d - r / 2) / (r / 2) := le_trans (by norm_num) hq
  calc
    min 1 (max 0 ((d - r / 2) / (r / 2))) = min 1 ((d - r / 2) / (r / 2)) := by
      exact congrArg (min 1) (max_eq_right hq0)
    _ = 1 := min_eq_left hq

/-- select one bounded
continuous obstacle perturbation, flat near the chosen point, for the already
selected working box. The returned obstacle and neighborhood are fixed data
for consumers of the common recurrent iteration.-/
noncomputable def flattenedObstacle {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z₀ : Space n × ℝ}
    (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z₀)
    (ψ : ContinuousMap (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B) ℝ)
    (hψBound : ∃ M : ℝ, ∀ y : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B, |ψ y| ≤ M)
    (z : Space n × ℝ) (hz : z ∈ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    (ε : ℝ) (hε : 0 < ε) : FlattenedObstacle B ψ z ε := by
  classical
  let X := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B
  have hzClosed : z ∈ X := by
    change z ∈ closure (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
    exact subset_closure hz
  let zX : X := ⟨z, hzClosed⟩
  let hρdata := Metric.isOpen_iff.mp (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen_isOpen B) z hz
  let ρ : ℝ := Classical.choose hρdata
  have hρ : 0 < ρ := (Classical.choose_spec hρdata).1
  have hρball : Metric.ball z ρ ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B :=
    (Classical.choose_spec hρdata).2
  let hδdata :=
    (Metric.continuousAt_iff (f := ψ) (a := zX)).mp ψ.continuous.continuousAt ε hε
  let δ : ℝ := Classical.choose hδdata
  have hδ : 0 < δ := (Classical.choose_spec hδdata).1
  have hψclose : ∀ y : X, dist y zX < δ → dist (ψ y) (ψ zX) < ε := by
    intro y hy
    exact (Classical.choose_spec hδdata).2 hy
  let r : ℝ := min ρ δ / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrρ : r / 2 < ρ := by
    dsimp [r]
    have := min_le_left ρ δ
    nlinarith
  have hrδ : r < δ := by
    dsimp [r]
    have := min_le_right ρ δ
    nlinarith
  let cut : ContinuousMap X ℝ := ⟨fun y =>
      min 1 (max 0 ((dist y.1 z - r / 2) / (r / 2))), by
    have hd : Continuous (fun y : X => dist y.1 z) :=
      (LipschitzWith.dist_left z).continuous.comp continuous_subtype_val
    exact continuous_const.min <|
      continuous_const.max <|
        (hd.sub continuous_const).div_const (r / 2)
    ⟩
  let c : ℝ := ψ zX
  let flat : ContinuousMap X ℝ := ⟨fun y => c + cut y * (ψ y - c), by
      exact continuous_const.add (cut.continuous.mul
        (ψ.continuous.sub continuous_const))⟩
  let N : Set (Space n × ℝ) := Metric.ball z (r / 2)
  have hNopen : IsOpen N := Metric.isOpen_ball
  have hzN : z ∈ N := by
    simp only [N, Metric.mem_ball, dist_self]
    exact half_pos hr
  have hNclosure : closure N ⊆ PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
    intro y hy
    apply hρball
    have hy' : y ∈ Metric.closedBall z (r / 2) :=
      Metric.closure_ball_subset_closedBall hy
    exact Metric.closedBall_subset_ball hrρ hy'
  have hNcompact : IsCompact (closure N) :=
    (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_isCompact B).of_isClosed_subset isClosed_closure
      (by
        intro y hy
        change y ∈ closure (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B)
        exact subset_closure (hNclosure hy))
  have hflat : ∀ y : X, y.1 ∈ N → flat y = c := by
    intro y hy
    have hyDist : dist y.1 z < r / 2 := by
      simpa only [N, Metric.mem_ball] using hy
    have hcut : cut y = 0 := by
      change min 1 (max 0 ((dist y.1 z - r / 2) / (r / 2))) = 0
      exact flatten_cutoff_zero hr (le_of_lt hyDist)
    change c + cut y * (ψ y - c) = c
    rw [hcut]
    ring
  have hdist : ∀ y : X, dist (flat y) (ψ y) ≤ ε := by
    intro y
    by_cases hy : dist y.1 z < r
    · have hnear : dist (ψ y) (ψ zX) < ε := by
        apply hψclose y
        have hxy : dist y zX < δ := by
          change dist y.1 z < δ
          exact lt_of_lt_of_le hy (le_of_lt hrδ)
        exact hxy
      have hcNear : |c - ψ y| < ε := by
        change |ψ zX - ψ y| < ε
        have habs : |ψ zX - ψ y| = |ψ y - ψ zX| := abs_sub_comm _ _
        rw [habs]
        rw [Real.dist_eq] at hnear
        exact hnear
      have hcutBounds : 0 ≤ cut y ∧ cut y ≤ 1 := by
        change 0 ≤ min 1 (max 0 ((dist y.1 z - r / 2) / (r / 2))) ∧
          min 1 (max 0 ((dist y.1 z - r / 2) / (r / 2))) ≤ 1
        exact flatten_cutoff_bounds (d := dist y.1 z) (r := r)
      have hfactor0 : 0 ≤ 1 - cut y := sub_nonneg.mpr hcutBounds.2
      have hfactor1 : 1 - cut y ≤ 1 := by linarith [hcutBounds.1]
      have hformula : flat y - ψ y = (1 - cut y) * (c - ψ y) := by
        change c + cut y * (ψ y - c) - ψ y = (1 - cut y) * (c - ψ y)
        ring
      rw [Real.dist_eq]
      change |flat y - ψ y| ≤ ε
      rw [hformula, abs_mul, abs_of_nonneg hfactor0]
      have hprod : (1 - cut y) * |c - ψ y| ≤ ε := by
        calc
          (1 - cut y) * |c - ψ y| ≤ 1 * ε :=
            mul_le_mul hfactor1 (le_of_lt hcNear) (abs_nonneg _) (by norm_num)
          _ = ε := by ring
      exact hprod
    · have hy' : r ≤ dist y.1 z := le_of_not_gt hy
      have hcut : cut y = 1 := by
        change min 1 (max 0 ((dist y.1 z - r / 2) / (r / 2))) = 1
        exact flatten_cutoff_one hr hy'
      have hflatEq : flat y = ψ y := by
        change c + cut y * (ψ y - c) = ψ y
        rw [hcut]
        ring
      rw [hflatEq, dist_self]
      exact le_of_lt hε
  let M : ℝ := Classical.choose hψBound
  have hM : ∀ y : X, |ψ y| ≤ M := Classical.choose_spec hψBound
  refine ⟨flat, N, c, hzN, hNopen, hNcompact, hNclosure, hflat, hdist, ?_⟩
  refine ⟨M + ε, fun y => ?_⟩
  have htri : |flat y| ≤ |ψ y| + |flat y - ψ y| := by
    calc
      |flat y| = |(flat y - ψ y) + ψ y| := by congr 1; ring
      _ ≤ |flat y - ψ y| + |ψ y| := abs_add_le _ _
      _ = |ψ y| + |flat y - ψ y| := add_comm _ _
  have hdist' : |flat y - ψ y| ≤ ε := by
    have hdistY := hdist y
    rw [Real.dist_eq] at hdistY
    exact hdistY
  linarith [hM y]


end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Equation.Weak.RawCoherentAdapters
import Mathlib.Tactic

/-! Local box frames selected around points of locally bounded functions.-/

@[expose] public section
noncomputable section

open Set
open scoped Topology

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-- (manuscript, “Superparabolic functions”):
One fixed pair of nested spatial cubes and spacetime boxes, with a strictly
interior inner time interval and the bounds used on the outer closed cylinder.-/
structure LocalBoxFrame {n : ℕ} (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (z : Space n × ℝ) where
  /-- Lower spatial corner of the inner testing box. -/
  innerLo : Space n
  /-- Upper spatial corner of the inner testing box. -/
  innerHi : Space n
  /-- Lower spatial corner of the outer working box. -/
  outerLo : Space n
  /-- Upper spatial corner of the outer working box. -/
  outerHi : Space n
  /-- Lower time of the inner testing box. -/
  innerBottomTime : ℝ
  /-- Top time of the inner testing box. -/
  innerTopTime : ℝ
  /-- Lower time of the outer working box. -/
  bottomTime : ℝ
  /-- Fixed top time of the outer working box. -/
  topTime : ℝ
  /-- The one local boundedness neighborhood selected at `z`. -/
  boundNeighborhood : Set (Space n × ℝ)
  /-- The common lower endpoint for `u` on the outer closed cylinder. -/
  lowerBound : ℝ
  /-- The common upper endpoint for `u` on the outer closed cylinder. -/
  upperBound : ℝ
  /-- Every coordinate interval of the inner spatial box has positive width. -/
  innerPositiveWidth : ∀ i, innerLo i < innerHi i
  /-- Every coordinate interval of the outer spatial box has positive width. -/
  outerPositiveWidth : ∀ i, outerLo i < outerHi i
  /-- The inner time interval has positive length. -/
  innerTimePositive : innerBottomTime < innerTopTime
  /-- The outer time interval has positive length. -/
  timePositive : bottomTime < topTime
  /-- The inner coordinate box has one common positive side length. -/
  inner_isCube : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ i, innerHi i - innerLo i = ℓ
  /-- The outer coordinate box has one common positive side length. -/
  outer_isCube : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ i, outerHi i - outerLo i = ℓ
  /-- The selected point belongs to the inner open spacetime box. -/
  point_mem_inner : z ∈ Analysis.Comparison.comparisonBox innerLo innerHi
    innerBottomTime innerTopTime
  /-- The inner spatial closure lies strictly inside the outer open spatial box. -/
  innerClosure_subset_outer :
    closure (Analysis.Comparison.spatialBox innerLo innerHi) ⊆
      Analysis.Comparison.spatialBox outerLo outerHi
  /-- The entire inner closed spacetime box lies inside the outer open box. -/
  innerClosed_subset_outerOpen :
    closure (Analysis.Comparison.comparisonBox innerLo innerHi
      innerBottomTime innerTopTime) ⊆
        Analysis.Comparison.comparisonBox outerLo outerHi bottomTime topTime
  /-- The selected neighborhood is a neighborhood of the selected point. -/
  boundNeighborhood_mem : boundNeighborhood ∈ 𝓝 z
  /-- The outer closed cylinder lies in the selected bound neighborhood. -/
  outerClosed_subset_neighborhood :
    closure (Analysis.Comparison.comparisonBox outerLo outerHi bottomTime topTime) ⊆
      boundNeighborhood
  /-- The outer closed cylinder lies in the source open set. -/
  outerClosed_subset_U :
    closure (Analysis.Comparison.comparisonBox outerLo outerHi bottomTime topTime) ⊆ U
  /-- One numerical interval bounds `u` throughout the selected neighborhood in `U`. -/
  bounds_on_neighborhood : ∀ y ∈ boundNeighborhood ∩ U,
    lowerBound ≤ u y ∧ u y ≤ upperBound
  /-- The same numerical interval bounds `u` on the entire outer closed cylinder. -/
  bounds_on_outerClosed : ∀ y ∈ closure
    (Analysis.Comparison.comparisonBox outerLo outerHi bottomTime topTime),
      lowerBound ≤ u y ∧ u y ≤ upperBound
  /-- The common lower and upper endpoints are ordered. -/
  lower_le_upper : lowerBound ≤ upperBound

/-- (manuscript, “Superparabolic functions”):
The actual open inner comparison box determined by the selected frame.-/
def innerOpen {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) : Set (Space n × ℝ) :=
  Analysis.Comparison.comparisonBox B.innerLo B.innerHi B.innerBottomTime B.innerTopTime

/-- (manuscript, “Superparabolic functions”):
The literal closure of the selected inner spacetime box.-/
def innerClosed {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) : Set (Space n × ℝ) :=
  closure (innerOpen B)

/-- (manuscript, “Superparabolic functions”):
The actual open outer comparison box determined by the selected frame.-/
def outerOpen {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) : Set (Space n × ℝ) :=
  Analysis.Comparison.comparisonBox B.outerLo B.outerHi B.bottomTime B.topTime

/-- (manuscript, “Superparabolic functions”):
The literal closed outer spacetime cylinder.-/
def outerClosed {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) : Set (Space n × ℝ) :=
  closure (outerOpen B)

/-- (manuscript, “Superparabolic functions”):
The top-inclusive carrier with open spatial interior and time interval `(s,T]`.-/
def outerTopInclusive {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) : Set (Space n × ℝ) :=
  Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ Ioc B.bottomTime B.topTime

/-- (manuscript, “Superparabolic functions”):
The literal bottom-and-lateral parabolic face, including its corners.-/
def outerParabolicFace {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) : Set (Space n × ℝ) :=
  Analysis.Comparison.comparisonBoundary B.outerLo B.outerHi B.bottomTime B.topTime

/-- (manuscript, “Superparabolic functions”):
The open outer box truncated at the supplied time `τ`, retaining the frame's same
spatial endpoints and bottom time.-/
def outerTruncated {n : ℕ} {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {z : Space n × ℝ} (B : LocalBoxFrame U u z) (τ : ℝ) : Set (Space n × ℝ) :=
  Analysis.Comparison.comparisonBox B.outerLo B.outerHi B.bottomTime τ

private theorem centeredCube_subset_closedBall {n : ℕ} (x₀ : Space n) (r : ℝ)
    (hr : 0 ≤ r) :
    Analysis.Comparison.spatialBox (fun i => x₀ i - r) (fun i => x₀ i + r) ⊆
      Metric.closedBall x₀ r := by
  intro x hx
  have hnorm : ‖x - x₀‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).2
    intro i
    have hi := hx i
    change x₀ i - r < x i ∧ x i < x₀ i + r at hi
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hnorm

private theorem closedBall_subset_centeredCube {n : ℕ} (x₀ : Space n)
    (r R : ℝ) (hrR : r < R) :
    Metric.closedBall x₀ r ⊆
      Analysis.Comparison.spatialBox (fun i => x₀ i - R) (fun i => x₀ i + R) := by
  intro x hx
  have hnorm : ‖x - x₀‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  intro i
  have hcoord : ‖(x - x₀) i‖ ≤ ‖x - x₀‖ := norm_le_pi_norm (x - x₀) i
  rw [Real.norm_eq_abs, Pi.sub_apply] at hcoord
  have habs : |x i - x₀ i| < R := lt_of_le_of_lt (hcoord.trans hnorm) hrR
  rw [abs_lt] at habs
  constructor <;> dsimp <;> linarith

private theorem centeredCube_subset_closedSpacetimeBall {n : ℕ}
    (z : Space n × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    Analysis.Comparison.comparisonBox (fun i => z.1 i - r) (fun i => z.1 i + r)
        (z.2 - r) (z.2 + r) ⊆ Metric.closedBall z r := by
  rintro ⟨x, t⟩ hx
  change (∀ i, z.1 i - r < x i ∧ x i < z.1 i + r) ∧
      z.2 - r < t ∧ t < z.2 + r at hx
  have hspace : dist x z.1 ≤ r := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hr).2
    intro i
    have hi := hx.1 i
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    exact ⟨by linarith, by linarith⟩
  have htime : dist t z.2 ≤ r := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  exact max_le hspace htime

/-- (manuscript, “Superparabolic functions”):
Existence of one frame with the common local bounds and nested carriers.-/
theorem nonempty_local_box_frame {n : ℕ} (_hn : 1 ≤ n) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hloc : ∀ y ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ K : ℝ, ∀ w ∈ V ∩ U, |u w| ≤ K)
    (z : Space n × ℝ) (hz : z ∈ U) : Nonempty (LocalBoxFrame U u z) := by
  classical
  obtain ⟨V, hV, K, hK⟩ := hloc z hz
  have hnear : V ∩ U ∈ 𝓝 z := Filter.inter_mem hV (hU.mem_nhds hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let R : ℝ := ε / 2
  let r : ℝ := R / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  let outerLo : Space n := fun i => z.1 i - R
  let outerHi : Space n := fun i => z.1 i + R
  let innerLo : Space n := fun i => z.1 i - r
  let innerHi : Space n := fun i => z.1 i + r
  let innerS : ℝ := z.2 - r
  let innerT : ℝ := z.2 + r
  let s : ℝ := z.2 - R
  let T : ℝ := z.2 + R
  have hinnerTime : innerS < innerT := by dsimp [innerS, innerT]; linarith
  have htime : s < T := by dsimp [s, T]; linarith
  have hboxClosedBall : Analysis.Comparison.comparisonBox outerLo outerHi s T ⊆
      Metric.closedBall z R := by
    simpa only [outerLo, outerHi, s, T] using
      centeredCube_subset_closedSpacetimeBall z R hR.le
  have houterClosedBall :
      closure (Analysis.Comparison.comparisonBox outerLo outerHi s T) ⊆
        Metric.closedBall z R :=
    closure_minimal hboxClosedBall Metric.isClosed_closedBall
  have hclosedBallOpen : Metric.closedBall z R ⊆ Metric.ball z ε :=
    Metric.closedBall_subset_ball (by dsimp [R]; linarith)
  have houterNear :
      closure (Analysis.Comparison.comparisonBox outerLo outerHi s T) ⊆ V ∩ U :=
    houterClosedBall.trans (hclosedBallOpen.trans hball)
  have hinnerNest : closure (Analysis.Comparison.spatialBox innerLo innerHi) ⊆
      Analysis.Comparison.spatialBox outerLo outerHi := by
    have hinnerClosedBall :
        closure (Analysis.Comparison.spatialBox innerLo innerHi) ⊆ Metric.closedBall z.1 r := by
      apply closure_minimal ?_ Metric.isClosed_closedBall
      simpa only [innerLo, innerHi] using
        centeredCube_subset_closedBall z.1 r hr.le
    have houterCube := closedBall_subset_centeredCube z.1 r R hrR
    simpa only [innerLo, innerHi, outerLo, outerHi] using hinnerClosedBall.trans houterCube
  have hinnerTimeInOuter : Icc innerS innerT ⊆ Ioo s T := by
    intro t ht
    rcases ht with ⟨ht₀, ht₁⟩
    constructor <;> dsimp [innerS, innerT, s, T] at * <;> linarith
  have hinnerClosedInOuter :
      closure (Analysis.Comparison.comparisonBox innerLo innerHi innerS innerT) ⊆
        Analysis.Comparison.comparisonBox outerLo outerHi s T := by
    rw [Equation.Internal.Comparison.comparisonBox_closure innerLo innerHi hinnerTime]
    change closure (Analysis.Comparison.spatialBox innerLo innerHi) ×ˢ Icc innerS innerT ⊆
      Analysis.Comparison.spatialBox outerLo outerHi ×ˢ Ioo s T
    exact Set.prod_mono hinnerNest hinnerTimeInOuter
  have hpointInner :
      z ∈ Analysis.Comparison.comparisonBox innerLo innerHi innerS innerT := by
    change (∀ i, innerLo i < z.1 i ∧ z.1 i < innerHi i) ∧
      innerS < z.2 ∧ z.2 < innerT
    constructor
    · intro i
      dsimp [innerLo, innerHi]
      exact ⟨by linarith, by linarith⟩
    · dsimp [innerS, innerT]
      exact ⟨by linarith, by linarith⟩
  have houterPositive : ∀ i, outerLo i < outerHi i := by
    intro i
    dsimp [outerLo, outerHi]
    linarith
  have hinnerPositive : ∀ i, innerLo i < innerHi i := by
    intro i
    dsimp [innerLo, innerHi]
    linarith
  have hinnerCube : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ i, innerHi i - innerLo i = ℓ := by
    refine ⟨2 * r, by positivity, ?_⟩
    intro i
    dsimp [innerHi, innerLo]
    ring
  have houterCube : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ i, outerHi i - outerLo i = ℓ := by
    refine ⟨2 * R, by positivity, ?_⟩
    intro i
    dsimp [outerHi, outerLo]
    ring
  have houterBound (y : Space n × ℝ)
      (hy : y ∈ closure (Analysis.Comparison.comparisonBox outerLo outerHi s T)) :
      -K ≤ u y ∧ u y ≤ K := by
    have hynear := hK y (houterNear hy)
    exact abs_le.mp hynear
  have houterNonempty :
      (z : Space n × ℝ) ∈ closure (Analysis.Comparison.comparisonBox outerLo outerHi s T) := by
    exact subset_closure (by
      change (∀ i, outerLo i < z.1 i ∧ z.1 i < outerHi i) ∧ s < z.2 ∧ z.2 < T
      constructor
      · intro i
        dsimp [outerLo, outerHi]
        exact ⟨by linarith, by linarith⟩
      · dsimp [s, T]
        exact ⟨by linarith, by linarith⟩)
  have hlowUp : -K ≤ K := (houterBound z houterNonempty).1.trans
      (houterBound z houterNonempty).2
  refine ⟨{
    innerLo := innerLo
    innerHi := innerHi
    outerLo := outerLo
    outerHi := outerHi
    innerBottomTime := innerS
    innerTopTime := innerT
    bottomTime := s
    topTime := T
    boundNeighborhood := V
    lowerBound := -K
    upperBound := K
    innerPositiveWidth := hinnerPositive
    outerPositiveWidth := houterPositive
    innerTimePositive := hinnerTime
    timePositive := htime
    inner_isCube := hinnerCube
    outer_isCube := houterCube
    point_mem_inner := hpointInner
    innerClosure_subset_outer := hinnerNest
    innerClosed_subset_outerOpen := hinnerClosedInOuter
    boundNeighborhood_mem := hV
    outerClosed_subset_neighborhood := ?_
    outerClosed_subset_U := ?_
    bounds_on_neighborhood := ?_
    bounds_on_outerClosed := houterBound
    lower_le_upper := hlowUp
  }⟩
  · exact fun y hy => (houterNear hy).1
  · exact fun y hy => (houterNear hy).2
  · intro y hy
    exact abs_le.mp (hK y hy)

/-- (manuscript, “Superparabolic functions”):
Select once the nested local Riesz working boxes and retain their common endpoints,
positive common side lengths, closed carriers, bound neighborhood, and numerical
bounds for all consumers.-/
noncomputable def localBoxFrame {n : ℕ} (hn : 1 ≤ n) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hloc : ∀ y ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ K : ℝ, ∀ w ∈ V ∩ U, |u w| ≤ K)
    (z : Space n × ℝ) (hz : z ∈ U) : LocalBoxFrame U u z :=
  Classical.choice (nonempty_local_box_frame hn U hU u hloc z hz)

/-- (manuscript, “Superparabolic functions”):
The closure of the selected open outer box is the closed spatial box times the
closed common time interval.-/
theorem outerClosed_eq_closedCylinder {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z : Space n × ℝ} (B : LocalBoxFrame U u z) :
    outerClosed B =
      closure (Analysis.Comparison.spatialBox B.outerLo B.outerHi) ×ˢ
        Icc B.bottomTime B.topTime := by
  simp only [outerClosed, outerOpen]
  exact Equation.Internal.Comparison.comparisonBox_closure B.outerLo B.outerHi B.timePositive

/-- (manuscript, “Superparabolic functions”):
The selected inner closed spacetime box lies strictly inside the selected outer
open box, including the time margins.-/
theorem innerClosed_subset_outerOpen {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z : Space n × ℝ} (B : LocalBoxFrame U u z) :
    innerClosed B ⊆ outerOpen B := by
  simpa only [innerClosed, innerOpen, outerOpen] using
    B.innerClosed_subset_outerOpen

/-- (manuscript, “Superparabolic functions”):
The selected inner open comparison box is open.-/
theorem innerOpen_isOpen {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z : Space n × ℝ} (B : LocalBoxFrame U u z) :
    IsOpen (innerOpen B) := by
  change IsOpen (Analysis.Comparison.spatialBox B.innerLo B.innerHi ×ˢ
    Ioo B.innerBottomTime B.innerTopTime)
  exact (Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo

/-- (manuscript, “Superparabolic functions”):
The selected outer open comparison box is open.-/
theorem outerOpen_isOpen {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z : Space n × ℝ} (B : LocalBoxFrame U u z) :
    IsOpen (outerOpen B) := by
  change IsOpen (Analysis.Comparison.spatialBox B.outerLo B.outerHi ×ˢ
    Ioo B.bottomTime B.topTime)
  exact (Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo

/-- (manuscript, “Superparabolic functions”):
The selected closed spatial outer box is compact.-/
theorem outerSpatialClosure_isCompact {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z : Space n × ℝ} (B : LocalBoxFrame U u z) :
    IsCompact (closure (Analysis.Comparison.spatialBox B.outerLo B.outerHi)) :=
  Equation.Internal.Comparison.spatialBox_closure_isCompact B.outerLo B.outerHi

/-- (manuscript, “Superparabolic functions”):
The closed outer spacetime cylinder is compact.-/
theorem outerClosed_isCompact {n : ℕ} {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {z : Space n × ℝ} (B : LocalBoxFrame U u z) :
    IsCompact (outerClosed B) := by
  rw [outerClosed_eq_closedCylinder]
  exact (outerSpatialClosure_isCompact B).prod isCompact_Icc

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

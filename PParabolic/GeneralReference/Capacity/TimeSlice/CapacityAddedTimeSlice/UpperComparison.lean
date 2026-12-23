/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.Supersolutions.Majorants
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.EarlierLargerSlice
public import PParabolic.Analysis.EssentialLowerLimit

import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.Analysis.Topology.ZeroExtension
import PParabolic.Supersolutions.Comparison.Locality
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.DegenerateMajorants
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.LowerComparison
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.SingularMajorants

/-! Proof-specific upper comparison for capacity added-time slices. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology NNReal

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

local instance instUpperComparisonDecidableCarrierMem {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) :
    DecidablePred (fun x : Space n => x ∈ D.carrier) :=
  fun _ => Classical.propDecidable _

/-- The mixed old-obstacle and terminal-slice datum for 
(arXiv:2610.26466v1, `lem:capacity-time-slice`). -/

private def upperMixedDatum {n : ℕ} (D : GeneralReference.ReferenceDomain n)
    (b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b) (hψa : ∀ z, ψ.function z ≤ a)
    (x₀ : Space n) (ρ : ℝ)
    (hF : earlierJumpBall x₀ ρ ⊆ D.carrier) :
    GeneralReference.ObstacleDatum D b := by
  classical
  let F : Set (Space n) := earlierJumpBall x₀ ρ
  let S : Set (Space n × ℝ) := F ×ˢ ({T} : Set ℝ)
  let mixed : Space n × ℝ → ℝ := fun z =>
    max (ψ.function z) (a * S.indicator (fun _ => (1 : ℝ)) z)
  let K : Set (Space n × ℝ) := tsupport ψ.function ∪ S
  have hFcompact : IsCompact F := by
    dsimp [F, earlierJumpBall]
    exact (isCompact_closedBall (HilbertVec.ofVec x₀) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact ψ.compactSupport.union (hFcompact.prod isCompact_singleton)
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hFdomain : F ⊆ D.carrier := by
    dsimp [F]
    exact fun z hz => by
      rcases hz with ⟨y, hy, rfl⟩
      exact hF ⟨y, hy, rfl⟩
  have hSdomain : S ⊆ D.carrier ×ˢ Ioi b := by
    rintro z ⟨hx, ht⟩
    have ht' : z.2 = T := by simpa using ht
    exact ⟨hFdomain hx, by rw [ht']; exact hbT⟩
  have hKdomain : K ⊆ GeneralReference.continuation D b := by
    intro z hz
    rcases hz with hz | hz
    · exact ψ.support_subset hz
    · exact hSdomain hz
  have hsupport : Function.support mixed ⊆ K := by
    intro z hz
    by_contra hzK
    have hzψ : ψ.function z = 0 := by
      by_contra hne
      have hmem : z ∈ Function.support ψ.function := by
        simpa [Function.mem_support] using hne
      exact hzK (Or.inl (subset_closure hmem))
    have hzS : z ∉ S := by
      intro hmem
      exact hzK (Or.inr hmem)
    have hzslice : S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) z = 0 :=
      Set.indicator_of_notMem hzS _
    simp [mixed, hzψ, hzslice] at hz
  have htsupport : tsupport mixed ⊆ K := by
    change closure (Function.support mixed) ⊆ K
    exact closure_minimal hsupport hKclosed
  have hnonneg : ∀ z, 0 ≤ mixed z := by
    intro z
    apply le_max_of_le_left
    exact ψ.nonneg z
  have hbound : ∀ z, mixed z ≤ a := by
    intro z
    have hslice : a * S.indicator (fun _ : Space n × ℝ => (1 : ℝ)) z ≤ a := by
      by_cases hz : z ∈ S
      · simp [hz]
      · simp [hz]
        exact ha
    exact max_le (hψa z) hslice
  refine ⟨mixed, hnonneg, ?_, ?_, ?_⟩
  · refine ⟨a, ?_⟩
    rintro y ⟨z, rfl⟩
    exact hbound z
  · exact HasCompactSupport.of_support_subset_isCompact hKcompact hsupport
  · intro z hz
    exact hKdomain (htsupport hz)

private structure UpperJumpDatum {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b)
    (v : Space n × ℝ → ℝ) (x₀ : Space n) (ρ ε τ : ℝ) where
  old : Space n × ℝ → ℝ
  old_matches_obstacle : ∀ z : GeneralReference.continuation D b,
    old z.val = GeneralReference.obstaclePotential hn p hp D b ψ z
  old_continuous : ContinuousOn old (GeneralReference.continuation D b)
  raised : FunctionSpaces.ValueLp D.carrier
  raised_eq : (raised : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
    (fun x => if _hx : x ∈ D.carrier then
      let vT := old (x, T - τ)
      vT + (a - vT) * (earlierJumpBall x₀ (ρ + ε)).indicator
        (fun _ => (1 : ℝ)) x
      else 0)
  future : Space n × ℝ → ℝ
  future_sections : ∀ t : ℝ, (ht : T - τ < t) →
    (fun x => future (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T - τ)
        ⟨t - (T - τ), sub_nonneg.mpr (le_of_lt ht)⟩ raised
  value : Space n × ℝ → ℝ
  value_eq : ∀ z, value z = if T - τ < z.2 then future z else old z
  value_bounds : ∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ value z ∧ value z ≤ a
  majorant : Space n × ℝ → ℝ
  majorant_superparabolic : IsSuperparabolic p (D.carrier ×ˢ Ioi b)
    (fun z => (majorant z : EReal))
  majorant_bounds : ∀ z ∈ D.carrier ×ˢ Ioi b,
    0 ≤ majorant z ∧ majorant z ≤ a
  majorizes_mixed : ∀ z ∈ GeneralReference.continuation D b,
    max (ψ.function z)
      (a * ((earlierJumpBall x₀ ρ ×ˢ ({T} : Set ℝ)).indicator
        (fun _ => (1 : ℝ)) z)) ≤ majorant z
  uniform_close : ∀ z ∈ D.carrier ×ˢ Ioi b,
    |majorant z - value z| ≤ ε

private def upperItemOfEarlierJump {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b)
    (v : Space n × ℝ → ℝ) (x₀ : Space n) (ρ ε τ : ℝ)
    (d : EarlierLargerJumpData hn p hp D b T a ψ x₀ ρ ε τ)
    (hmajorizes : ∀ z ∈ GeneralReference.continuation D b,
      max (ψ.function z)
        (a * ((earlierJumpBall x₀ ρ ×ˢ ({T} : Set ℝ)).indicator
          (fun _ => (1 : ℝ)) z)) ≤ d.value z)
    (hε : 0 < ε) : UpperJumpDatum hn p hp D b T a ψ v x₀ ρ ε τ where
  old := d.old
  old_matches_obstacle := d.old_matches_obstacle
  old_continuous := d.old_continuous
  raised := d.raised
  raised_eq := d.raised_eq
  future := d.future
  future_sections := d.future_sections
  value := d.value
  value_eq := d.value_eq
  value_bounds := d.bounds
  majorant := d.value
  majorant_superparabolic := d.superparabolic
  majorant_bounds := d.bounds
  majorizes_mixed := hmajorizes
  uniform_close := by
    intro z hz
    simp
    exact le_of_lt hε

private def upperItemOfSingular {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b)
    (v : Space n × ℝ → ℝ) (x₀ : Space n) (ρ ε τ : ℝ)
    (d : SingularMajorantData hn p hp D b T a ψ x₀ ρ ε τ) :
    UpperJumpDatum hn p hp D b T a ψ v x₀ ρ ε τ := by
  classical
  refine ⟨d.old, d.old_matches_obstacle, d.old_continuous, d.raised, d.raised_eq,
    d.future, d.future_sections, d.value, d.value_eq, d.value_bounds,
    (fun z => min a (d.value z + ε)), d.majorant_superparabolic,
    d.majorant_bounds, ?_, d.uniform_close⟩
  intro z hz
  have h := d.majorizes_jump_obstacle z hz
  by_cases hmem : z ∈ earlierJumpBall x₀ ρ ×ˢ ({T} : Set ℝ)
  · have hIF : z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T := by
      simpa using hmem
    have hind : (earlierJumpBall x₀ ρ ×ˢ ({T} : Set ℝ)).indicator
        (fun _ : Space n × ℝ => (1 : ℝ)) z = 1 := Set.indicator_of_mem hmem _
    simpa [hIF, hind] using h
  · have hind : (earlierJumpBall x₀ ρ ×ˢ ({T} : Set ℝ)).indicator
        (fun _ : Space n × ℝ => (1 : ℝ)) z = 0 := Set.indicator_of_notMem hmem _
    have hIF : ¬(z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T) := by
      simpa using hmem
    simpa [hIF, hind, mul_zero] using h

private theorem upper_degenerate_family {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp2 : 2 < p.val)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 < a)
    (ψ : GeneralReference.ObstacleDatum D b) (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : earlierJumpBall x₀ ρ ⊆ D.carrier)
    (v : Space n × ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧
        Nonempty (UpperJumpDatum hn p hp D b T a ψ v x₀ ρ ε τ) := by
  obtain ⟨κ, _hκ, hmajorants⟩ := PParabolic.Internal.TierC.CapacityAddedTimeSlice.degenerate_majorants hn p hp2
  obtain ⟨ε₀, hε₀, hsmall⟩ := hmajorants hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀'
  obtain ⟨_hcompact, _hFε, τ, hτ, hτε, _hpersistence, d, _hplateau, hmajorizes⟩ :=
    hsmall ε hε hε₀'
  refine ⟨τ, hτ, hτε, ?_⟩
  exact ⟨upperItemOfEarlierJump hn p hp D b T a ψ v x₀ ρ ε τ d
    hmajorizes hε⟩

private theorem upper_singular_family {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hpc : p.val < 2)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b) (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : earlierJumpBall x₀ ρ ⊆ D.carrier)
    (v : Space n × ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧
        Nonempty (UpperJumpDatum hn p hp D b T a ψ v x₀ ρ ε τ) := by
  obtain ⟨_C, _hC, hmajorants⟩ := PParabolic.Internal.TierC.CapacityAddedTimeSlice.singular_majorants hn p hp hpc
  obtain ⟨ε₀, hε₀, hsmall⟩ := hmajorants D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀'
  obtain ⟨_hcompact, _hFε, τ, hτ, hτε, _hτbottom, _hψshift, _hloss, ⟨d⟩⟩ :=
    hsmall ε hε hε₀'
  exact ⟨τ, hτ, hτε, ⟨upperItemOfSingular hn p hp D b T a ψ v x₀ ρ ε τ d⟩⟩

private theorem upper_ball_mem_iff {n : ℕ} (x₀ x : Space n) (r : ℝ) :
    x ∈ earlierJumpBall x₀ r ↔
      dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) ≤ r := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hcoord : y = HilbertVec.ofVec x := by
      calc
        y = HilbertVec.ofVec (HilbertVec.toVec y) := (HilbertVec.ofVec_toVec y).symm
        _ = HilbertVec.ofVec x := congrArg HilbertVec.ofVec hxy
    simpa [hcoord] using (Metric.mem_closedBall.mp hy)
  · intro hx
    exact ⟨HilbertVec.ofVec x, Metric.mem_closedBall.mpr hx,
      HilbertVec.toVec_ofVec x⟩

private theorem upper_ball_indicator_tendsto {n : ℕ}
    (x₀ x : Space n) (ρ : ℝ) (ε : ℕ → ℝ)
    (hεpos : ∀ m, 0 < ε m) (hεlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => (earlierJumpBall x₀ (ρ + ε m)).indicator
      (fun _ => (1 : ℝ)) x) atTop
      (𝓝 ((earlierJumpBall x₀ ρ).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ earlierJumpBall x₀ ρ
  · have hsubset (m : ℕ) : earlierJumpBall x₀ ρ ⊆
        earlierJumpBall x₀ (ρ + ε m) := by
      intro y hy
      exact (upper_ball_mem_iff x₀ y (ρ + ε m)).2
        ((upper_ball_mem_iff x₀ y ρ).1 hy |>.trans
          (le_add_of_nonneg_right (le_of_lt (hεpos m))))
    have hval (m : ℕ) :
        (earlierJumpBall x₀ (ρ + ε m)).indicator
          (fun _ => (1 : ℝ)) x = 1 := by
      exact Set.indicator_of_mem (hsubset m hx) _
    simpa [Set.indicator_of_mem hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
        (Filter.Eventually.of_forall fun m => (hval m).symm)
  · have hdist : ρ < dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) := by
      exact lt_of_not_ge (fun hd => hx ((upper_ball_mem_iff x₀ x ρ).2 hd))
    have hgap : 0 < dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) - ρ :=
      sub_pos.mpr hdist
    have hevent : ∀ᶠ m : ℕ in atTop,
        ε m < dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) - ρ :=
      hεlim.eventually (Iio_mem_nhds hgap)
    have hval (m : ℕ) (hm : ε m < dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) - ρ) :
        (earlierJumpBall x₀ (ρ + ε m)).indicator
          (fun _ => (1 : ℝ)) x = 0 := by
      have hout : x ∉ earlierJumpBall x₀ (ρ + ε m) := by
        intro hin
        have hle := (upper_ball_mem_iff x₀ x (ρ + ε m)).1 hin
        linarith
      exact Set.indicator_of_notMem hout _
    have hseq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
        fun m => (earlierJumpBall x₀ (ρ + ε m)).indicator
          (fun _ => (1 : ℝ)) x := by
      filter_upwards [hevent] with m hm
      exact (hval m hm).symm
    simpa [Set.indicator_of_notMem hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' hseq

private theorem upper_old_eq {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : GeneralReference.ReferenceDomain n)
    (b : ℝ) (ψ : GeneralReference.ObstacleDatum D b)
    (v old : Space n × ℝ → ℝ)
    (hv : ∀ z : GeneralReference.continuation D b,
      v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z)
    (hold : ∀ z : GeneralReference.continuation D b,
      old z.val = GeneralReference.obstaclePotential hn p hp D b ψ z) :
    ∀ z ∈ D.carrier ×ˢ Ioi b, old z = v z := by
  intro z hz
  exact (hold ⟨z,hz⟩).trans (hv ⟨z,hz⟩).symm

private theorem upper_raised_converges {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (x₀ : Space n) (ρ : ℝ)
    (v : Space n × ℝ → ℝ)
    (hvMatch : ∀ z : GeneralReference.continuation D b,
      v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z)
    (hvCont : ContinuousOn v (GeneralReference.continuation D b))
    (hvBounds : ∀ z ∈ GeneralReference.continuation D b,
      0 ≤ v z ∧ v z ≤ a)
    (g : FunctionSpaces.ValueLp D.carrier)
    (hg : (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      PParabolic.FunctionSpaces.heightReplacedSlice D v T a (earlierJumpBall x₀ ρ))
    (ε τ : ℕ → ℝ)
    (hεpos : ∀ m, 0 < ε m)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hεbottom : ∀ m, ε m < T - b)
    (hτ : ∀ m, 0 < τ m ∧ τ m < ε m)
    (items : ∀ m, UpperJumpDatum hn p hp D b T a ψ v x₀ ρ (ε m) (τ m)) :
    Tendsto (fun m => items m |>.raised) atTop (𝓝 g) := by
  classical
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10sUpperFiniteSpatial : IsFiniteMeasure μ := hμfinite
  let F : Set (Space n) := earlierJumpBall x₀ ρ
  let raw : ℕ → Space n → ℝ := fun m x =>
    if hx : x ∈ D.carrier then
      let vT := (items m).old (x, T - τ m)
      vT + (a - vT) *
        (earlierJumpBall x₀ (ρ + ε m)).indicator (fun _ => (1 : ℝ)) x
    else 0
  have hrawAE (m : ℕ) : raw m =ᵐ[μ] (items m).raised := by
    simpa [raw, μ] using (items m).raised_eq.symm
  have hrawBound (m : ℕ) (x : Space n) : ‖raw m x‖ ≤ a := by
    by_cases hx : x ∈ D.carrier
    · have htime : b < T - τ m := by
        have hτm := (hτ m).2
        have hεm := hεbottom m
        linarith
      have hbase := hvBounds (x, T - τ m) ⟨hx, htime⟩
      have hOld : (items m).old (x, T - τ m) = v (x, T - τ m) := by
        exact upper_old_eq hn p hp D b ψ v (items m).old hvMatch
          (items m).old_matches_obstacle (x, T - τ m) ⟨hx, htime⟩
      have hind : 0 ≤ (earlierJumpBall x₀ (ρ + ε m)).indicator
          (fun _ : Space n => (1 : ℝ)) x ∧
          (earlierJumpBall x₀ (ρ + ε m)).indicator
          (fun _ : Space n => (1 : ℝ)) x ≤ 1 := by
        by_cases hmem : x ∈ earlierJumpBall x₀ (ρ + ε m)
        · simp [hmem]
        · simp [hmem]
      have hval : 0 ≤ raw m x ∧ raw m x ≤ a := by
        simp only [raw, hx, ↓reduceDIte]
        rw [hOld]
        constructor
        · exact add_nonneg hbase.1
            (mul_nonneg (sub_nonneg.mpr hbase.2) hind.1)
        · calc
            v (x, T - τ m) + (a - v (x, T - τ m)) *
                (earlierJumpBall x₀ (ρ + ε m)).indicator
                  (fun _ => (1 : ℝ)) x ≤
              v (x, T - τ m) + (a - v (x, T - τ m)) * 1 :=
                add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left hind.2 (sub_nonneg.mpr hbase.2))
            _ = a := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg hval.1]
      exact hval.2
    · simp [raw, hx, ha]
  have hrawStrong (m : ℕ) : AEStronglyMeasurable (raw m) μ := by
    have hmem : MemLp ((items m).raised : Space n → ℝ) 2 μ := by
      exact Lp.memLp (items m).raised
    exact hmem.aestronglyMeasurable.congr (hrawAE m).symm
  have hrawMem (m : ℕ) : MemLp (raw m) 2 μ :=
    (memLp_congr_ae (hrawAE m)).2 (Lp.memLp (items m).raised)
  have hrawUniform : UnifIntegrable raw 2 μ := by
    apply MeasureTheory.unifIntegrable_of (by norm_num) (by norm_num) hrawStrong
    intro δ hδ
    let C : ℝ≥0 := ⟨a + 1, by positivity⟩
    refine ⟨C, ?_⟩
    intro m
    have hempty : {x : Space n | C ≤ ‖raw m x‖₊} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : a + 1 ≤ ‖raw m x‖ := by exact_mod_cast hx
      linarith [hrawBound m x]
    rw [hempty]
    simp
  have hlimPoint (x : Space n) (hx : spatialLength (x - x₀) ≠ ρ) :
      Tendsto (fun m => raw m x)
        atTop (𝓝 (PParabolic.FunctionSpaces.heightReplacedSlice D v T a F x)) := by
    by_cases hxD : x ∈ D.carrier
    · have htime (m : ℕ) : b < T - τ m := by
        have hτm := (hτ m).2
        have hεm := hεbottom m
        linarith
      have hvtime : Tendsto (fun m => v (x, T - τ m)) atTop
          (𝓝 (v (x,T))) := by
        have hτlim : Tendsto τ atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
            (fun m => (hτ m).1.le) (fun m => (hτ m).2.le)
        have hpair : Tendsto (fun m : ℕ => (x, T - τ m)) atTop (𝓝 (x,T)) := by
          have hscalar : Tendsto (fun m : ℕ => T - τ m) atTop (𝓝 T) := by
            simpa using (tendsto_const_nhds.sub hτlim)
          exact tendsto_const_nhds.prodMk_nhds hscalar
        have hz : (x,T) ∈ GeneralReference.continuation D b := ⟨hxD, hbT⟩
        exact (hvCont (x,T) hz).continuousAt
          ((D.geometry.1.prod isOpen_Ioi).mem_nhds hz) |>.tendsto.comp hpair
      have hball := upper_ball_indicator_tendsto x₀ x ρ ε hεpos hεlim
      have hbase : Tendsto (fun m => v (x, T - τ m)) atTop (𝓝 (v (x,T))) := hvtime
      have hcoeff : Tendsto (fun m => a - v (x, T - τ m)) atTop
          (𝓝 (a - v (x,T))) := tendsto_const_nhds.sub hvtime
      have hsum := hbase.add (hcoeff.mul hball)
      have hOld (m : ℕ) : (items m).old (x, T - τ m) = v (x, T - τ m) := by
        exact upper_old_eq hn p hp D b ψ v (items m).old hvMatch
          (items m).old_matches_obstacle (x, T - τ m) ⟨hxD, htime m⟩
      have hformula (m : ℕ) : raw m x =
          v (x, T - τ m) + (a - v (x, T - τ m)) *
            (earlierJumpBall x₀ (ρ + ε m)).indicator
              (fun _ => (1 : ℝ)) x := by
        simp [raw, hxD, hOld m]
      have htarget : PParabolic.FunctionSpaces.heightReplacedSlice D v T a F x =
          v (x,T) + (a - v (x,T)) * F.indicator (fun _ => (1 : ℝ)) x := by
        simp [PParabolic.FunctionSpaces.heightReplacedSlice, hxD, F]
      simpa only [hformula, htarget] using hsum
    · have hzero (m : ℕ) : raw m x = 0 := by simp [raw, hxD]
      have htarget : PParabolic.FunctionSpaces.heightReplacedSlice D v T a F x = 0 := by
        simp [PParabolic.FunctionSpaces.heightReplacedSlice, hxD]
      simpa [htarget] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
          (Filter.Eventually.of_forall fun m => (hzero m).symm)
  have hnotVolume : ∀ᵐ x ∂(volume : Measure (Space n)),
      spatialLength (x - x₀) ≠ ρ := by
    apply ae_iff.mpr
    simpa only [not_not] using
      PParabolic.Analysis.volume_spatialLength_levelSet_eq_zero hn x₀ ρ
  have hlimAE : ∀ᵐ x ∂μ, Tendsto (fun m => raw m x) atTop (𝓝 ((g : Space n → ℝ) x)) := by
    have hnot : ∀ᵐ x ∂μ, spatialLength (x - x₀) ≠ ρ := ae_restrict_of_ae hnotVolume
    filter_upwards [hnot, hg] with x hx hEqg
    simpa [hEqg] using hlimPoint x hx
  have hnorm : Tendsto (fun m => eLpNorm (raw m - (g : Space n → ℝ)) 2 μ)
      atTop (𝓝 0) :=
    MeasureTheory.tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      hrawStrong (Lp.memLp g) hrawUniform hlimAE
  letI c10sUpperLpFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hLp := (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    raw hrawMem (g : Space n → ℝ) (Lp.memLp g)).2 hnorm
  have hrawClass (m : ℕ) : (hrawMem m).toLp (raw m) = (items m).raised := by
    apply Lp.ext
    filter_upwards [(hrawMem m).coeFn_toLp,
      (Lp.memLp (items m).raised).coeFn_toLp, hrawAE m] with x hleft hright hEq
    exact hleft.trans hEq
  have htargetClass : (Lp.memLp g).toLp (g : Space n → ℝ) = g := by
    apply Lp.ext
    exact (Lp.memLp g).coeFn_toLp
  have hseq : Tendsto (fun m => (items m).raised) atTop
      (𝓝 ((Lp.memLp g).toLp (g : Space n → ℝ))) := by
    simpa only [hrawClass] using hLp
  simpa only [htargetClass] using hseq

private theorem upper_section_aemeasurable {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b t : ℝ)
    (ht : b < t) (f : Space n × ℝ → ℝ)
    (hf : LowerSemicontinuousOn (fun z => (f z : EReal))
      (D.carrier ×ˢ Ioi b)) :
    AEStronglyMeasurable (fun x => f (x,t))
      (FunctionSpaces.spatialMeasure D.carrier) := by
  classical
  let U : Set (Space n × ℝ) := D.carrier ×ˢ Ioi b
  have hUopen : IsOpen U := D.geometry.1.prod isOpen_Ioi
  let ext : Space n × ℝ → EReal := fun z => if z ∈ U then (f z : EReal) else ⊥
  have hext : LowerSemicontinuous ext := by
    exact PParabolic.Analysis.lowerSemicontinuous_piecewise_bot_of_isOpen
      hUopen (fun z => (f z : EReal)) hf
  have hmeas : Measurable (fun z => (ext z).toReal) :=
    measurable_ereal_toReal.comp hext.measurable
  have hsec : Measurable (fun x : Space n => (ext (x,t)).toReal) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hEq : (fun x => f (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      fun x => (ext (x,t)).toReal := by
    filter_upwards [MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hx
    simp [ext, U, hx, ht]
  exact hsec.aestronglyMeasurable.congr hEq.symm

private theorem upper_section_memLp {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b t a : ℝ)
    (hb : b < t) (_ha : 0 ≤ a) (f : Space n × ℝ → ℝ)
    (hf : LowerSemicontinuousOn (fun z => (f z : EReal))
      (D.carrier ×ˢ Ioi b))
    (hbound : ∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ f z ∧ f z ≤ a) :
    MemLp (fun x => f (x,t)) 2 (FunctionSpaces.spatialMeasure D.carrier) := by
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10sUpperSectionFinite : IsFiniteMeasure μ := hμfinite
  have hstrong := upper_section_aemeasurable D b t hb f hf
  apply MemLp.of_bound hstrong a
  filter_upwards [MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hx
  have h := hbound (x,t) ⟨hx,hb⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

private theorem upper_value_section_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a t : ℝ)
    (ht : b < t) (_ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b) (v : Space n × ℝ → ℝ)
    (x₀ : Space n) (ρ ε τ : ℝ)
    (item : UpperJumpDatum hn p hp D b T a ψ v x₀ ρ ε τ) :
    MemLp (fun x => item.value (x,t)) 2 (FunctionSpaces.spatialMeasure D.carrier) := by
  classical
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10sUpperValueFinite : IsFiniteMeasure μ := hμfinite
  have hstrong : AEStronglyMeasurable (fun x => item.value (x,t)) μ := by
    by_cases hseam : T - τ < t
    · let sem := PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T - τ)
        ⟨t - (T - τ), sub_nonneg.mpr (le_of_lt hseam)⟩ item.raised
      have hsem : AEStronglyMeasurable sem μ := (Lp.memLp sem).aestronglyMeasurable
      have hval : (fun x => item.value (x,t)) =ᵐ[μ] (fun x => sem x) := by
        filter_upwards [item.future_sections t hseam] with x hx
        simpa [item.value_eq, hseam] using hx
      exact hsem.congr hval.symm
    · have holdCont : ContinuousOn (fun x => item.old (x,t)) D.carrier := by
        apply item.old_continuous.comp (continuousOn_id.prodMk continuousOn_const)
        intro x hx
        exact ⟨hx, ht⟩
      have holdStrong : AEStronglyMeasurable (fun x => item.old (x,t)) μ :=
        holdCont.aestronglyMeasurable D.geometry.1.measurableSet
      have hval : (fun x => item.value (x,t)) =ᵐ[μ] (fun x => item.old (x,t)) := by
        filter_upwards [] with x
        simp [item.value_eq, hseam]
      exact holdStrong.congr hval.symm
  apply MemLp.of_bound hstrong a
  filter_upwards [MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hx
  have h := item.value_bounds (x,t) ⟨hx,ht⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

private theorem upper_section_close_norm {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b t ε : ℝ)
    (ht : b < t) (hε : 0 ≤ ε)
    (f g : Space n × ℝ → ℝ)
    (hf : MemLp (fun x => f (x,t)) 2
      (FunctionSpaces.spatialMeasure D.carrier))
    (hg : MemLp (fun x => g (x,t)) 2
      (FunctionSpaces.spatialMeasure D.carrier))
    (hclose : ∀ z ∈ D.carrier ×ˢ Ioi b, |f z - g z| ≤ ε) :
    ‖hf.toLp (fun x => f (x,t)) - hg.toLp (fun x => g (x,t))‖ ≤
      ((MeasureTheory.measureUnivNNReal
        (FunctionSpaces.spatialMeasure D.carrier) : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹) * ε := by
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10sUpperCloseFinite : IsFiniteMeasure μ := hμfinite
  have hAE : ∀ᵐ x ∂FunctionSpaces.spatialMeasure D.carrier,
      ‖(hf.toLp (fun x => f (x,t)) - hg.toLp (fun x => g (x,t))) x‖ ≤ ε := by
    filter_upwards [Lp.coeFn_sub (hf.toLp (fun x => f (x,t)))
      (hg.toLp (fun x => g (x,t))), hf.coeFn_toLp, hg.coeFn_toLp,
      MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hsub hfx hgx hx
    have h := hclose (x,t) ⟨hx,ht⟩
    calc
      ‖(hf.toLp (fun x => f (x,t)) - hg.toLp (fun x => g (x,t))) x‖ =
          |f (x,t) - g (x,t)| := by
        rw [hsub, Real.norm_eq_abs]
        change |(hf.toLp (fun x => f (x,t)) x) -
          (hg.toLp (fun x => g (x,t)) x)| = _
        rw [hfx, hgx]
      _ ≤ ε := h
  have hbound := Lp.norm_le_of_ae_bound
    (μ := FunctionSpaces.spatialMeasure D.carrier) (p := (2 : ℝ≥0∞))
    (f := hf.toLp (fun x => f (x,t)) - hg.toLp (fun x => g (x,t))) hε hAE
  exact hbound

private theorem upper_zero_reaction_bounded {n : ℕ} {D : Set (Space n)}
    {b S : ℝ} :
    Equation.Evolution.IsBoundedNonincreasingReaction D b S 0
      (PParabolic.Equation.Evolution.zeroReaction D b S) := by
  refine ⟨⟨fun _ => measurable_const.nullMeasurable,
    Filter.Eventually.of_forall fun _ => continuous_const⟩,
    Filter.Eventually.of_forall fun _ => ?_⟩
  exact ⟨fun _ => by simp [PParabolic.Equation.Evolution.zeroReaction], antitone_const⟩

private def upperShiftTimeHomeomorph (a H : ℝ) :
    FunctionSpaces.Evolution.Time 0 H ≃ₜ FunctionSpaces.Evolution.Time a (a + H) where
  toFun := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
  invFun := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a
  left_inv := by
    intro t
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  right_inv := by
    intro t
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  continuous_toFun := PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a
  continuous_invFun := PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a

private def upperUnshiftPath {n : ℕ} {D : Set (Space n)}
    {a H : ℝ} (u : FunctionSpaces.Evolution.HPath D a (a + H)) :
    FunctionSpaces.Evolution.HPath D 0 H :=
  ⟨fun t => u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
    u.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

private theorem upper_unshift_solution {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (a H : ℝ) (hH : 0 < H)
    (g0 : FunctionSpaces.ValueLp D)
    (u : FunctionSpaces.Evolution.HPath D a (a + H))
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp
      (lt_add_of_pos_right a hH) g0 (fun _ _ _ => (0 : ℝ)) u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hH g0
      (fun _ _ _ => (0 : ℝ)) (upperUnshiftPath u) := by
  let v := upperUnshiftPath u
  obtain ⟨hu0, z, d, hw⟩ := hu
  let f : FunctionSpaces.Evolution.Time 0 H → FunctionSpaces.Evolution.Time a (a + H) :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
  let z0 := fun t : FunctionSpaces.Evolution.Time 0 H => z (f t)
  let d0 := fun t : FunctionSpaces.Evolution.Time 0 H => d (f t)
  let hmp : MeasurePreserving f (FunctionSpaces.Evolution.timeMeasure 0 H)
      (FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  have hinit : v (FunctionSpaces.Evolution.initialTime hH) = g0 := by
    change u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
      (FunctionSpaces.Evolution.initialTime hH)) = g0
    have he : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a
        (FunctionSpaces.Evolution.initialTime hH) =
        FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH) := by
      apply Subtype.ext
      simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime,
        FunctionSpaces.Evolution.initialTime]
    rw [he]
    exact hu0
  have hmemz : MemLp z0 p.q (FunctionSpaces.Evolution.timeMeasure 0 H) := by
    have hz : MemLp z p.q (Measure.map f (FunctionSpaces.Evolution.timeMeasure 0 H)) := by
      simpa [hmp.map_eq] using hw.1
    simpa [z0, Function.comp_def] using hz.comp_of_map hmp.measurable.aemeasurable
  have hmemd : MemLp d0 (ENNReal.ofReal p.conjugate)
      (FunctionSpaces.Evolution.timeMeasure 0 H) := by
    have hd : MemLp d (ENNReal.ofReal p.conjugate)
        (Measure.map f (FunctionSpaces.Evolution.timeMeasure 0 H)) := by
      simpa [hmp.map_eq] using hw.2.1
    simpa [d0, Function.comp_def] using hd.comp_of_map hmp.measurable.aemeasurable
  have hrep : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure 0 H,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z0 t) =
        FunctionSpaces.Evolution.HPath.interior v t := by
    exact hmp.quasiMeasurePreserving.ae hw.2.2.1
  have hderiv : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp v d0 := by
    intro w φ hφ hc hs
    let ψ : ℝ → ℝ := fun t => φ (t - a)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.sub contDiff_const)
    have heq : ψ = φ ∘ Homeomorph.subRight a := rfl
    have hcψ : HasCompactSupport ψ := by
      rw [heq]
      exact hc.comp_homeomorph _
    have hsψ : tsupport ψ ⊆ Ioo a (a + H) := by
      rw [heq, tsupport_comp_eq_preimage]
      intro x hx
      have hx' : x - a ∈ Ioo 0 H := hs hx
      rcases hx' with ⟨hx₁, hx₂⟩
      exact ⟨by linarith, by linarith⟩
    have hder (t : ℝ) : deriv ψ t = deriv φ (t - a) := by
      dsimp [ψ]
      rw [deriv_comp_sub_const]
    have hleft :
        (∫ t : FunctionSpaces.Evolution.Time 0 H,
          inner ℝ (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z0 t))
            (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
          ∂FunctionSpaces.Evolution.timeMeasure 0 H) =
        ∫ t : FunctionSpaces.Evolution.Time a (a + H),
          inner ℝ (FunctionSpaces.Evolution.HPath.interior u t)
            (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ t.val
          ∂FunctionSpaces.Evolution.timeMeasure a (a + H) := by
      calc
        _ = ∫ t : FunctionSpaces.Evolution.Time 0 H,
            inner ℝ (FunctionSpaces.Evolution.HPath.interior u (f t))
              (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ (f t).val
            ∂FunctionSpaces.Evolution.timeMeasure 0 H := by
          apply integral_congr_ae
          filter_upwards [hrep] with t ht
          rw [ht]
          have hvint : v.interior t = FunctionSpaces.Evolution.HPath.interior u (f t) := rfl
          rw [hvint]
          calc
            _ = inner ℝ (FunctionSpaces.Evolution.HPath.interior u (f t))
                  (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) *
                  deriv ψ (f t).val := by
                    rw [hder]
                    congr 1
                    simp [f, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
            _ = _ := rfl
        _ = _ := hmp.integral_comp (upperShiftTimeHomeomorph a H).measurableEmbedding
          (fun t => inner ℝ (FunctionSpaces.Evolution.HPath.interior u t)
            (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ t.val)
    have hright :
        (∫ t : FunctionSpaces.Evolution.Time 0 H, d0 t w * φ t.val
          ∂FunctionSpaces.Evolution.timeMeasure 0 H) =
        ∫ t : FunctionSpaces.Evolution.Time a (a + H), d t w * ψ t.val
          ∂FunctionSpaces.Evolution.timeMeasure a (a + H) := by
      calc
        _ = ∫ t : FunctionSpaces.Evolution.Time 0 H, d (f t) w * ψ (f t).val
            ∂FunctionSpaces.Evolution.timeMeasure 0 H := by
          apply integral_congr_ae
          filter_upwards [] with t
          change d (f t) w * φ t.val = d (f t) w * ψ (f t).val
          simp [ψ, f, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
        _ = _ := hmp.integral_comp (upperShiftTimeHomeomorph a H).measurableEmbedding
          (fun t => d t w * ψ t.val)
    calc
      _ = ∫ t : FunctionSpaces.Evolution.Time 0 H,
          inner ℝ (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z0 t))
            (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv φ t.val
          ∂FunctionSpaces.Evolution.timeMeasure 0 H := by
            apply integral_congr_ae
            filter_upwards [hrep] with t ht
            rw [ht]
      _ = ∫ t : FunctionSpaces.Evolution.Time a (a + H),
          inner ℝ (FunctionSpaces.Evolution.HPath.interior u t)
            (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) * deriv ψ t.val
          ∂FunctionSpaces.Evolution.timeMeasure a (a + H) := hleft
      _ = -(∫ t : FunctionSpaces.Evolution.Time a (a + H), d t w * ψ t.val
          ∂FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
            hw.2.2.2.1 w ψ hψ hcψ hsψ
      _ = _ := by rw [hright]
  have hPDE : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure 0 H,
      ∀ w : FunctionSpaces.DirichletSpace hn p ho hb,
        d0 t w +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z0 t).gradientLp x))
            (w.gradientLp x) ∂FunctionSpaces.spatialMeasure D) = 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hw.2.2.2.2] with t ht
    intro w
    have h := ht w
    simpa [z0, d0, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime] using h
  refine ⟨hinit, z0, d0, ?_⟩
  have hPDE' : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure 0 H,
      ∀ w : FunctionSpaces.DirichletSpace hn p ho hb,
        d0 t w +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z0 t).gradientLp x))
            (w.gradientLp x) ∂FunctionSpaces.spatialMeasure D) =
          ∫ x, PParabolic.Equation.Evolution.zeroReaction D 0 H x t ((upperUnshiftPath u).interior t x) *
            (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x
            ∂FunctionSpaces.spatialMeasure D := by
    filter_upwards [hPDE] with t ht
    intro w
    simpa [PParabolic.Equation.Evolution.zeroReaction] using ht w
  exact ⟨hmemz, hmemd, hrep, hderiv, hPDE'⟩

private theorem upper_semigroup_base_shift {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (T δ : ℝ) (_hδ : 0 ≤ δ)
    (τ : Set.Ici (0 : ℝ)) (g : FunctionSpaces.ValueLp D.carrier) :
    PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T + δ) τ g := by
  let H : ℝ := τ.val + 1
  have hτ : 0 ≤ τ.val := τ.property
  have hH : 0 < H := by dsimp [H]; linarith [hτ]
  let S : ℝ := T + H
  have hTS : T < S := by dsimp [S]; linarith [hH]
  let u := PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g S hTS
  have hu := (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D T g S hTS).1
  have hNorm := upper_unshift_solution hn p D.geometry.1 D.geometry.2.2.1
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) T H hH g u hu
  let u0 := upperUnshiftPath u
  have hShift := PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution
    (H := H) hH hNorm (T + δ)
  let vAbs := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath (T + δ) u0
  let S' := (T + δ) + H
  have hT'S' : T + δ < S' := by dsimp [S']; linarith [hH]
  let u' := PParabolic.Equation.Evolution.homogeneousPath hn p hp D (T + δ) g S' hT'S'
  have hu' := (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D (T + δ) g S' hT'S').1
  have hEq := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq
    (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) hT'S'
    (upper_zero_reaction_bounded (D := D.carrier) (b := T + δ) (S := S')) hu' hShift
  let Scan : ℝ := T + τ.val + 1
  have hTScan : T < Scan := by dsimp [Scan]; linarith [hτ]
  have hSle : S ≤ Scan := by dsimp [S, H, Scan]; linarith
  let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H :=
    ⟨τ.val, hτ, by dsimp [H]; linarith⟩
  let tOld : PParabolic.FunctionSpaces.Evolution.ClosedTime T S :=
    ⟨T + τ.val, le_add_of_nonneg_right hτ, by dsimp [S, H]; linarith⟩
  let tOldCan : PParabolic.FunctionSpaces.Evolution.ClosedTime T Scan :=
    ⟨T + τ.val, le_add_of_nonneg_right hτ, by dsimp [Scan]; linarith⟩
  have hOldCompat := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D T S Scan hTS hSle g tOld
  have hOldCompat' : u tOld =
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g Scan hTScan tOldCan := by
    simpa [u, tOldCan, tOld, Scan] using hOldCompat
  let tNew : PParabolic.FunctionSpaces.Evolution.ClosedTime (T + δ) S' :=
    ⟨T + δ + τ.val, le_add_of_nonneg_right hτ,
      by dsimp [S', H]; linarith⟩
  let SCan' : ℝ := T + δ + τ.val + 1
  have hT'SCan' : T + δ < SCan' := by dsimp [SCan']; linarith [hτ]
  have hS'le : S' ≤ SCan' := by dsimp [S', H, SCan']; linarith
  let tNewCan : PParabolic.FunctionSpaces.Evolution.ClosedTime (T + δ) SCan' :=
    ⟨T + δ + τ.val, le_add_of_nonneg_right hτ, by dsimp [SCan']; linarith⟩
  have hNewCompat := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D (T + δ) S' SCan'
    hT'S' hS'le g tNew
  have hNewCompat' : u' tNew =
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D (T + δ) g SCan' hT'SCan' tNewCan := by
    simpa [u', tNewCan, tNew, SCan'] using hNewCompat
  have hOldEval : PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g = u tOld := by
    calc
      _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g Scan hTScan tOldCan := by
        rfl
      _ = u tOld := hOldCompat'.symm
  have hNewEval : PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T + δ) τ g = u' tNew := by
    calc
      _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D (T + δ) g SCan' hT'SCan' tNewCan := by
        rfl
      _ = u' tNew := hNewCompat'.symm
  have hshiftEval : vAbs tNew = u tOld := by
    change u0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime
      (T + δ) tNew) = u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime T t0)
    have htUnshift : PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime
        (T + δ) tNew = t0 := by
      apply Subtype.ext
      simp [tNew, t0, PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime]
    rw [htUnshift]
    change u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime T t0) = _
    rfl
  have hEval := congrArg (fun w : PParabolic.FunctionSpaces.Evolution.HPath
      D.carrier (T + δ) S' => w tNew) hEq
  rw [hNewEval, hOldEval]
  exact (hEval.trans hshiftEval).symm

private theorem upper_majorant_section_converges {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (x₀ : Space n) (ρ : ℝ)
    (v : Space n × ℝ → ℝ)
    (hvMatch : ∀ z : GeneralReference.continuation D b,
      v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z)
    (hvCont : ContinuousOn v (GeneralReference.continuation D b))
    (hvBounds : ∀ z ∈ GeneralReference.continuation D b,
      0 ≤ v z ∧ v z ≤ a)
    (g : FunctionSpaces.ValueLp D.carrier)
    (hg : (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      PParabolic.FunctionSpaces.heightReplacedSlice D v T a (earlierJumpBall x₀ ρ))
    (q Ureal : Space n × ℝ → ℝ)
    (hqSections : ∀ t (ht : T < t),
      (fun x => q (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t - T, sub_nonneg.mpr ht.le⟩ g)
    (hUpaste : Ureal = fun z => if T < z.2 then q z else v z)
    (hUsuper : IsSuperparabolic p (D.carrier ×ˢ Ioi b)
      (fun z => (Ureal z : EReal)))
    (hUrange : ∀ z ∈ D.carrier ×ˢ Ioi b,
      0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a)
    (ε τ : ℕ → ℝ)
    (hεpos : ∀ m, 0 < ε m)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hεbottom : ∀ m, ε m < T - b)
    (hτ : ∀ m, 0 < τ m ∧ τ m < ε m)
    (items : ∀ m, UpperJumpDatum hn p hp D b T a ψ v x₀ ρ (ε m) (τ m))
    (t : ℝ) (ht : b < t) (hneqT : t ≠ T) :
    Tendsto (fun m =>
      ((upper_section_memLp D b t a ht ha (items m).majorant
        ((items m).majorant_superparabolic.1) (items m).majorant_bounds).toLp
        (fun x => (items m).majorant (x,t)))) atTop
      (𝓝 ((upper_section_memLp D b t a ht ha Ureal hUsuper.1
        (fun z hz =>
          ⟨(hUrange z hz).1.trans (hUrange z hz).2.1, (hUrange z hz).2.2⟩)).toLp
        (fun x => Ureal (x,t)))) := by
  classical
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10sUpperSectionFinite : IsFiniteMeasure μ := hμfinite
  let Mmem (m : ℕ) : MemLp (fun x => (items m).majorant (x,t)) 2 μ :=
    upper_section_memLp D b t a ht ha (items m).majorant
      ((items m).majorant_superparabolic.1) (items m).majorant_bounds
  let Vmem (m : ℕ) : MemLp (fun x => (items m).value (x,t)) 2 μ :=
    upper_value_section_memLp hn p hp D b T a t ht ha ψ v x₀ ρ (ε m) (τ m) (items m)
  let Umem : MemLp (fun x => Ureal (x,t)) 2 μ :=
    upper_section_memLp D b t a ht ha Ureal hUsuper.1
      (fun z hz => ⟨(hUrange z hz).1.trans (hUrange z hz).2.1,
        (hUrange z hz).2.2⟩)
  let Mclass (m : ℕ) : FunctionSpaces.ValueLp D.carrier :=
    (Mmem m).toLp (fun x => (items m).majorant (x,t))
  let Vclass (m : ℕ) : FunctionSpaces.ValueLp D.carrier :=
    (Vmem m).toLp (fun x => (items m).value (x,t))
  let Uclass : FunctionSpaces.ValueLp D.carrier :=
    Umem.toLp (fun x => Ureal (x,t))
  let K : ℝ :=
    (MeasureTheory.measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hcloseNorm (m : ℕ) :
      dist (Mclass m) (Vclass m) ≤ K * ε m := by
    rw [dist_eq_norm]
    exact upper_section_close_norm D b t (ε m) ht (le_of_lt (hεpos m))
      (items m).majorant (items m).value (Mmem m) (Vmem m)
      (items m).uniform_close
  have hcloseLimit : Tendsto (fun m => K * ε m) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hεlim
  have hvalueLimit : Tendsto Vclass atTop (𝓝 Uclass) := by
    rcases lt_or_gt_of_ne hneqT with htT | hTt
    · have hgap : 0 < T - t := sub_pos.mpr htT
      have hsmall : ∀ᶠ m : ℕ in atTop, ε m < T - t :=
        hεlim.eventually (Iio_mem_nhds hgap)
      have hEq (m : ℕ) (hm : ε m < T - t) : Vclass m = Uclass := by
        apply Lp.ext
        filter_upwards [(Vmem m).coeFn_toLp, Umem.coeFn_toLp,
          MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hV hU hx
        have hseam : ¬ T - τ m < t := by
          have hτm := (hτ m).2
          linarith
        have hOld : (items m).old (x,t) = v (x,t) := by
          exact upper_old_eq hn p hp D b ψ v (items m).old hvMatch
            (items m).old_matches_obstacle (x,t) ⟨hx,ht⟩
        have hvalue : (items m).value (x,t) = v (x,t) := by
          rw [(items m).value_eq]
          simp [hseam, hOld]
        have hUvalue : Ureal (x,t) = v (x,t) := by
          rw [hUpaste]
          by_cases h : T < t
          · linarith
          · simp [h]
        rw [hV, hU, hvalue, hUvalue]
      have hconst : Tendsto (fun _ : ℕ => Uclass) atTop (𝓝 Uclass) := tendsto_const_nhds
      exact hconst.congr' (by
        filter_upwards [hsmall] with m hm
        exact (hEq m hm).symm)
    · let s : Set.Ici (0 : ℝ) := ⟨t - T, sub_nonneg.mpr hTt.le⟩
      have hτlim : Tendsto τ atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
          (fun m => (hτ m).1.le) (fun m => (hτ m).2.le)
      let σ : ℕ → Set.Ici (0 : ℝ) := fun m =>
        ⟨t - (T - τ m), sub_nonneg.mpr
          (le_of_lt (lt_trans (sub_lt_self T (hτ m).1) hTt))⟩
      have hτbase : Tendsto (fun m => T - τ m) atTop (𝓝 T) :=
        by simpa using tendsto_const_nhds.sub hτlim
      have hσreal : Tendsto (fun m => t - (T - τ m)) atTop (𝓝 (t - T)) := by
        simpa using (tendsto_const_nhds.sub hτbase)
      have hσ : Tendsto σ atTop (𝓝 s) := by
        apply tendsto_subtype_rng.mpr
        simpa [s] using hσreal
      have htime : Tendsto (fun m => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) g)
          atTop (𝓝 (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g)) :=
        (PParabolic.Equation.Evolution.continuous_homogeneousSemigroup hn p hp D T g).continuousAt.tendsto.comp hσ
      have hraised := upper_raised_converges hn p hp D b T a hbT ha ψ x₀ ρ v
        hvMatch hvCont hvBounds g hg ε τ hεpos hεlim hεbottom hτ items
      have hsemraised : Tendsto
          (fun m => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) (items m).raised)
          atTop (𝓝 (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g)) := by
        apply Metric.tendsto_nhds.mpr
        intro δ hδ
        have hInput := (Metric.tendsto_nhds.mp hraised) (δ / 2) (half_pos hδ)
        have hTime := (Metric.tendsto_nhds.mp htime) (δ / 2) (half_pos hδ)
        filter_upwards [hInput, hTime] with m hmInput hmTime
        have hcontract := PParabolic.Equation.Evolution.norm_homogeneousSemigroup_sub_le hn p hp D T (σ m)
          (items m).raised g
        have hcontractDist :
            dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) (items m).raised)
                (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) g) ≤
              dist (items m).raised g := by
          simpa [dist_eq_norm] using hcontract
        calc
          dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) (items m).raised)
              (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g) ≤
            dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) (items m).raised)
                (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) g) +
              dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) g)
                (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g) := dist_triangle _ _ _
          _ ≤ dist (items m).raised g +
              dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) g)
                (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g) := add_le_add hcontractDist le_rfl
          _ < δ := by linarith
      have htargetEq : Uclass = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g := by
        apply Lp.ext
        filter_upwards [Umem.coeFn_toLp, hqSections t hTt,
          MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hU hq hx
        have hUpast : Ureal (x,t) = q (x,t) := by
          rw [hUpaste]
          simp [hTt]
        rw [hU, hUpast]
        exact hq
      have hvalueEq (m : ℕ) : Vclass m =
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) (items m).raised := by
        have hseam : T - τ m < t := by linarith [(hτ m).1, hTt]
        have hbaseShift := upper_semigroup_base_shift hn p hp D (T - τ m) (τ m)
          (hτ m).1.le (σ m) (items m).raised
        apply Lp.ext
        filter_upwards [(Vmem m).coeFn_toLp,
          (items m).future_sections t hseam] with x hV hfuture
        rw [hV]
        have hvalue : (items m).value (x,t) = (items m).future (x,t) := by
          rw [(items m).value_eq]
          simp [hseam]
        rw [hvalue, hfuture, hbaseShift]
        rw [show T - τ m + τ m = T by ring]
      have hvalueTendsto : Tendsto Vclass atTop
          (𝓝 (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g)) := by
        have hEq : (fun m => Vclass m) =ᶠ[atTop]
            fun m => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T (σ m) (items m).raised :=
          Filter.Eventually.of_forall hvalueEq
        exact hsemraised.congr' hEq.symm
      rw [← htargetEq] at hvalueTendsto
      exact hvalueTendsto
  have hmajTendsto : Tendsto Mclass atTop (𝓝 Uclass) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hclose := (Metric.tendsto_nhds.mp hcloseLimit) (δ / 2) (half_pos hδ)
    have hvalue := (Metric.tendsto_nhds.mp hvalueLimit) (δ / 2) (half_pos hδ)
    filter_upwards [hclose, hvalue] with m hmClose hmValue
    have hdist : dist (Mclass m) (Vclass m) ≤ K * ε m := hcloseNorm m
    have hK : 0 ≤ K := by positivity
    have hKε : 0 ≤ K * ε m := mul_nonneg hK (le_of_lt (hεpos m))
    have hmClose' : K * ε m < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg hK,
        abs_of_nonneg (le_of_lt (hεpos m))] using hmClose
    calc
      dist (Mclass m) Uclass ≤ dist (Mclass m) (Vclass m) + dist (Vclass m) Uclass :=
        dist_triangle _ _ _
      _ ≤ K * ε m + dist (Vclass m) Uclass := add_le_add hdist le_rfl
      _ < δ := by linarith
  exact hmajTendsto

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`).
The lower comparison's fixed paste is the canonical mixed-obstacle potential. -/

theorem upper_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    let F : Set (Space n) := HilbertVec.toVec ''
      Metric.closedBall (HilbertVec.ofVec x₀) ρ
    let mixedObstacle : Space n × ℝ → ℝ := fun z =>
      max (ψ.function z)
        (a * ((F ×ˢ ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z))
    ∃ (v : Space n × ℝ → ℝ)
      (g : FunctionSpaces.ValueLp D.carrier)
      (Vg q Ureal : Space n × ℝ → ℝ),
      (∀ z : GeneralReference.continuation D b,
        v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z) ∧
      ContinuousOn v (GeneralReference.continuation D b) ∧
      (∀ z ∈ GeneralReference.continuation D b, 0 ≤ v z ∧ v z ≤ a) ∧
      (g : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        PParabolic.FunctionSpaces.heightReplacedSlice D v T a F ∧
      AEStronglyMeasurable Vg (volume.restrict (D.carrier ×ˢ Ioi T)) ∧
      IsPParabolic p (D.carrier ×ˢ Ioi T) q ∧
      q =ᵐ[volume.restrict (D.carrier ×ˢ Ioi T)] Vg ∧
      (∀ z ∈ D.carrier ×ˢ Ioi T, 0 ≤ q z ∧ q z ≤ a) ∧
      (∀ t (ht : T < t),
        (fun x => q (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
      (Ureal = fun z => if T < z.2 then q z else v z) ∧
      IsSuperparabolic p (D.carrier ×ˢ Ioi b) (fun z => (Ureal z : EReal)) ∧
      Ureal =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)]
        (fun z => if T < z.2 then Vg z else v z) ∧
      (∀ z ∈ D.carrier ×ˢ Ioi b,
        0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a) ∧
      (∀ c (_hc : T < c) (z : spaceTimeCylinder D.carrier b c),
        (Ureal z.val : EReal) = essLiminf (D.carrier ×ˢ Ioo b c)
          (fun y => if T < y.2 then Vg y else v y) z) ∧
      (∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p
          (GeneralReference.continuation D b) mixedObstacle,
        ∀ z ∈ D.carrier ×ˢ Ioi b, (Ureal z : EReal) ≤ w z) ∧
      (∀ z ∈ D.carrier ×ˢ Ioi b,
        (Ureal z : EReal) ≤
          Analysis.Comparison.lowerRegularization (D.carrier ×ˢ Ioi b)
            (fun y => ⨅ w ∈ Supersolutions.Comparison.pointwiseMajorants p
              (GeneralReference.continuation D b) mixedObstacle, w y) z) ∧
      ∀ z ∈ D.carrier ×ˢ Ioi b,
        Analysis.Comparison.lowerRegularization (D.carrier ×ˢ Ioi b)
          (Supersolutions.Comparison.pointwiseReduction p
            (GeneralReference.continuation D b) mixedObstacle) z ≤ (Ureal z : EReal) := by
  classical
  let F : Set (Space n) := HilbertVec.toVec ''
    Metric.closedBall (HilbertVec.ofVec x₀) ρ
  let Ω : Set (Space n × ℝ) := D.carrier ×ˢ Ioi b
  let mixedObstacle : Space n × ℝ → ℝ := fun z =>
    max (ψ.function z)
      (a * ((F ×ˢ ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z))
  let mixedDatum : GeneralReference.ObstacleDatum D b :=
    upperMixedDatum D b T a hbT ha ψ hψa x₀ ρ hF
  have hLower := PParabolic.Internal.TierC.CapacityAddedTimeSlice.lower_comparison hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  rcases hLower with ⟨v, g, Vg, q, Ureal, hLowerFields⟩
  have hFieldsCopy := hLowerFields
  rcases hFieldsCopy with ⟨hmatch, hvCont, hvBounds, hg, hVgMeas,
    hqParabolic, hqAE, hqBounds, hqSections, hUpaste, hUsuper, hUAE,
    hUrange, hUcanonical, hmajorant, hregularized⟩
  have hmixedBound : ∀ z, mixedDatum.function z ≤ a := by
    intro z
    have hslice : a * ((F ×ˢ ({T} : Set ℝ)).indicator
        (fun _ : Space n × ℝ => (1 : ℝ)) z) ≤ a := by
      by_cases hz : z ∈ F ×ˢ ({T} : Set ℝ)
      · simp [hz]
      · simp [hz]
        exact ha
    change max (ψ.function z)
      (a * ((F ×ˢ ({T} : Set ℝ)).indicator
        (fun _ : Space n × ℝ => (1 : ℝ)) z)) ≤ a
    exact max_le (hψa z) hslice
  obtain ⟨bal, hbalEq, hbalSuper, _hbalWeak, hbalNonneg, hbalBound,
    _hbalZero, _hbalStrip, _hbalOff⟩ :=
      PParabolic.GeneralReference.balayage_properties hn p hp D b mixedDatum
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hbalCanonical (z : Space n × ℝ) (hz : z ∈ Ω) :
      (bal z : EReal) =
        Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p
            (GeneralReference.continuation D b) mixedObstacle) z := by
    have hz' : z ∈ GeneralReference.continuation D b := by
      simpa [Ω, GeneralReference.continuation] using hz
    have h := hbalEq ⟨z, hz'⟩
    simpa [GeneralReference.balayage, mixedDatum, upperMixedDatum,
      F, Ω, mixedObstacle, earlierJumpBall,
      GeneralReference.continuation] using h
  have hbalance (z : Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ bal z ∧ bal z ≤ a := by
    have hz' : z ∈ GeneralReference.continuation D b := by
      simpa [Ω, GeneralReference.continuation] using hz
    exact ⟨hbalNonneg z hz', hbalBound a hmixedBound z hz'⟩
  have hpotentialLE : ∀ z ∈ Ω,
      Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p
          (GeneralReference.continuation D b) mixedObstacle) z ≤ (Ureal z : EReal) := by
    intro z hz
    by_cases ha0 : a = 0
    · have hUzero : Ureal z = 0 := by
        have h := hUrange z (by simpa [Ω] using hz)
        have hnonneg : 0 ≤ Ureal z := h.1.trans h.2.1
        have hle : Ureal z ≤ 0 := by simpa [ha0] using h.2.2
        exact le_antisymm hle hnonneg
      have hbalZero := hbalBound 0 (by simpa [ha0] using hmixedBound) z
        (by simpa [Ω, GeneralReference.continuation] using hz)
      rw [← hbalCanonical z hz]
      exact (EReal.coe_le_coe_iff.mpr (by simpa [ha0] using hbalZero)).trans
        (le_of_eq (by simp [hUzero]))
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hpRange :
          (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
        (isWienerExponent_iff n p).mp hp
      have hfamily : ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧
              Nonempty (UpperJumpDatum hn p hp D b T a ψ v x₀ ρ ε τ) := by
        rcases hpRange with hpc | hp2
        · exact upper_singular_family hn p hp hpc.2 D b T a hbT ha
            ψ hψcont hψa hψT x₀ ρ hF v
        · exact upper_degenerate_family hn p hp hp2 D b T a hbT haPos
            ψ hψcont hψa hψT x₀ ρ hF v
      obtain ⟨ε₀, hε₀, hfamily⟩ := hfamily
      let δ : ℝ := min ε₀ (T - b)
      have hδ : 0 < δ := lt_min hε₀ (sub_pos.mpr hbT)
      let ε : ℕ → ℝ := fun m => δ / ((m : ℝ) + 2)
      have hεpos (m : ℕ) : 0 < ε m := by
        dsimp [ε]
        positivity
      have hεlim : Tendsto ε atTop (𝓝 0) := by
        simpa [ε, δ] using
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ)
              (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop))
      have hεsmall (m : ℕ) : ε m < ε₀ := by
        have hden : 1 < (m : ℝ) + 2 := by
          have hm : 0 ≤ (m : ℝ) := by positivity
          linarith
        have hlt : ε m < δ := by
          dsimp [ε]
          exact div_lt_self hδ hden
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hεbottom (m : ℕ) : ε m < T - b := by
        have hden : 1 < (m : ℝ) + 2 := by
          have hm : 0 ≤ (m : ℝ) := by positivity
          linarith
        have hlt : ε m < δ := by
          dsimp [ε]
          exact div_lt_self hδ hden
        exact lt_of_lt_of_le hlt (min_le_right _ _)
      have hchoices (m : ℕ) : ∃ τ : ℝ, 0 < τ ∧ τ < ε m ∧
          Nonempty (UpperJumpDatum hn p hp D b T a ψ v x₀ ρ (ε m) τ) :=
        hfamily (ε m) (hεpos m) (hεsmall m)
      let τ : ℕ → ℝ := fun m => Classical.choose (hchoices m)
      have hτ (m : ℕ) : 0 < τ m ∧ τ m < ε m := by
        exact ⟨(Classical.choose_spec (hchoices m)).1,
          (Classical.choose_spec (hchoices m)).2.1⟩
      let items : ∀ m : ℕ, UpperJumpDatum hn p hp D b T a ψ v x₀ ρ
          (ε m) (τ m) := fun m => Classical.choice
            (Classical.choose_spec (hchoices m)).2.2
      have hbalItem (m : ℕ) (y : Space n × ℝ) (hy : y ∈ Ω) :
          Analysis.Comparison.lowerRegularization Ω
              (Supersolutions.Comparison.pointwiseReduction p
                (GeneralReference.continuation D b) mixedObstacle) y ≤
            ((items m).majorant y : EReal) := by
        let w : Space n × ℝ → EReal := fun z => ((items m).majorant z : EReal)
        have hw : w ∈ Supersolutions.Comparison.pointwiseMajorants p
            (GeneralReference.continuation D b) mixedObstacle := by
          refine ⟨(items m).majorant_superparabolic, ?_⟩
          intro z hz
          have hzΩ : z ∈ Ω := by
            simpa [Ω, GeneralReference.continuation] using hz
          refine ⟨EReal.coe_le_coe_iff.mpr ((items m).majorant_bounds z hzΩ).1, ?_⟩
          apply EReal.coe_le_coe_iff.mpr
          exact (items m).majorizes_mixed z hz
        have hraw :
            Supersolutions.Comparison.pointwiseReduction p
                (GeneralReference.continuation D b) mixedObstacle y ≤ w y := by
          change (⨅ u : Supersolutions.Comparison.pointwiseMajorants p
            (GeneralReference.continuation D b) mixedObstacle, u.val y) ≤ w y
          exact iInf_le_of_le ⟨w, hw⟩ le_rfl
        have hreg := (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
          Ω hΩopen (Supersolutions.Comparison.pointwiseReduction p
            (GeneralReference.continuation D b) mixedObstacle)).2.1 y hy
        exact hreg.trans (by simpa [w] using hraw)
      have hsection (t : ℝ) (ht : b < t) (htT : t ≠ T) :
          ∀ᵐ x ∂FunctionSpaces.spatialMeasure D.carrier,
            bal (x,t) ≤ Ureal (x,t) := by
        let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
        have hμfinite : IsFiniteMeasure μ := by
          dsimp [μ, FunctionSpaces.spatialMeasure]
          exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
        letI c10sUpperMainSectionFinite : IsFiniteMeasure μ := hμfinite
        let Mmem (m : ℕ) : MemLp (fun x => (items m).majorant (x,t)) 2 μ :=
          upper_section_memLp D b t a ht ha (items m).majorant
            (items m).majorant_superparabolic.1 (items m).majorant_bounds
        let Umem : MemLp (fun x => Ureal (x,t)) 2 μ :=
          upper_section_memLp D b t a ht ha Ureal hUsuper.1
            (fun z hz => ⟨(hUrange z hz).1.trans (hUrange z hz).2.1,
              (hUrange z hz).2.2⟩)
        let Mclass (m : ℕ) : FunctionSpaces.ValueLp D.carrier :=
          (Mmem m).toLp (fun x => (items m).majorant (x,t))
        let Uclass : FunctionSpaces.ValueLp D.carrier :=
          Umem.toLp (fun x => Ureal (x,t))
        have hconv := upper_majorant_section_converges hn p hp D b T a hbT ha
          ψ x₀ ρ v hmatch hvCont hvBounds g hg q Ureal hqSections hUpaste hUsuper
          hUrange ε τ hεpos hεlim hεbottom hτ items t ht htT
        have hmajorantOrder (m : ℕ) :
            ∀ᵐ x ∂FunctionSpaces.spatialMeasure D.carrier,
              (bal (x,t) : EReal) ≤ ((Mclass m x : ℝ) : EReal) := by
          filter_upwards [(Mmem m).coeFn_toLp,
            MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hm hx
          have hz : (x,t) ∈ Ω := ⟨hx, ht⟩
          have hcan := hbalCanonical (x,t) hz
          have hitem := hbalItem m (x,t) hz
          rw [hm]
          calc
            (bal (x,t) : EReal) =
                Analysis.Comparison.lowerRegularization Ω
                  (Supersolutions.Comparison.pointwiseReduction p
                    (GeneralReference.continuation D b) mixedObstacle) (x,t) := hcan
            _ ≤ ((items m).majorant (x,t) : EReal) := hitem
        have hclosed := PParabolic.FunctionSpaces.ae_ge_of_tendsto_L2_of_ae_ge Mclass Uclass hconv
          (fun x => (bal (x,t) : EReal)) hmajorantOrder
        filter_upwards [hclosed, Umem.coeFn_toLp] with x hx hU
        rw [hU] at hx
        exact EReal.coe_le_coe_iff.mp hx
      let ν : Measure ℝ := volume.restrict (Ioi b)
      have hTneVol : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by
        simp [ae_iff, measure_singleton]
      have hTne : ∀ᵐ t ∂ν, t ≠ T := ae_restrict_of_ae hTneVol
      have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂FunctionSpaces.spatialMeasure D.carrier,
          bal (x,t) ≤ Ureal (x,t) := by
        filter_upwards [hTne,
          MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t htT ht
        exact hsection t ht htT
      let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
      have hprod : μ.prod ν = (volume : Measure (Space n × ℝ)).restrict Ω := by
        change (volume.restrict D.carrier).prod (volume.restrict (Ioi b)) = _
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hbalExt : LowerSemicontinuous
          (fun z => if z ∈ Ω then (bal z : EReal) else ⊥) :=
        PParabolic.Analysis.lowerSemicontinuous_piecewise_bot_of_isOpen
          hΩopen (fun z => (bal z : EReal)) hbalSuper.1
      have hbalMeas : Measurable (fun z =>
          (if z ∈ Ω then (bal z : EReal) else ⊥).toReal) :=
        measurable_ereal_toReal.comp hbalExt.measurable
      have hbalSM : AEStronglyMeasurable bal (μ.prod ν) := by
        have hSM : AEStronglyMeasurable
            (fun z => (if z ∈ Ω then (bal z : EReal) else ⊥).toReal)
            ((volume : Measure (Space n × ℝ)).restrict Ω) :=
          hbalMeas.aestronglyMeasurable
        have hSM' : AEStronglyMeasurable bal
            ((volume : Measure (Space n × ℝ)).restrict Ω) := by
          apply hSM.congr
          filter_upwards [MeasureTheory.ae_restrict_mem hΩopen.measurableSet] with z hz
          simp [hz]
        rw [← hprod] at hSM'
        exact hSM'
      have hUExt : LowerSemicontinuous
          (fun z => if z ∈ Ω then (Ureal z : EReal) else ⊥) :=
        PParabolic.Analysis.lowerSemicontinuous_piecewise_bot_of_isOpen
          hΩopen (fun z => (Ureal z : EReal)) hUsuper.1
      have hUMeas : Measurable (fun z =>
          (if z ∈ Ω then (Ureal z : EReal) else ⊥).toReal) :=
        measurable_ereal_toReal.comp hUExt.measurable
      have hUSM : AEStronglyMeasurable Ureal (μ.prod ν) := by
        have hSM : AEStronglyMeasurable
            (fun z => (if z ∈ Ω then (Ureal z : EReal) else ⊥).toReal)
            ((volume : Measure (Space n × ℝ)).restrict Ω) :=
          hUMeas.aestronglyMeasurable
        have hSM' : AEStronglyMeasurable Ureal
            ((volume : Measure (Space n × ℝ)).restrict Ω) := by
          apply hSM.congr
          filter_upwards [MeasureTheory.ae_restrict_mem hΩopen.measurableSet] with z hz
          simp [hz]
        rw [← hprod] at hSM'
        exact hSM'
      have hproductOrder : bal ≤ᵐ[μ.prod ν] Ureal :=
        PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections
          hbalSM hUSM hsections
      have horder : bal ≤ᵐ[volume.restrict Ω] Ureal := by
        rw [← hprod]
        exact hproductOrder
      have hbalAbs : ∃ M : ℝ, ∀ z ∈ Ω, |bal z| ≤ M := by
        refine ⟨a, ?_⟩
        intro z hz
        rw [abs_of_nonneg (hbalance z hz).1]
        exact (hbalance z hz).2
      have hUAbs : ∃ M : ℝ, ∀ z ∈ Ω, |Ureal z| ≤ M := by
        refine ⟨a, ?_⟩
        intro z hz
        have hrange := hUrange z (by simpa [Ω] using hz)
        rw [abs_of_nonneg (hrange.1.trans hrange.2.1)]
        exact hrange.2.2
      have hbalSup : IsSuperparabolic p Ω (fun z => (bal z : EReal)) := by
        simpa [Ω, GeneralReference.continuation] using hbalSuper
      have hpoint := PParabolic.IsSuperparabolic.le_of_ae_le_of_bounded hn p hp Ω hΩopen
        bal Ureal hbalSup hUsuper hbalAbs hUAbs horder
      rw [← hbalCanonical z hz]
      exact hpoint z hz
  exact ⟨v, g, Vg, q, Ureal, hmatch, hvCont, hvBounds, hg, hVgMeas,
    hqParabolic, hqAE, hqBounds, hqSections, hUpaste, hUsuper, hUAE,
    hUrange, hUcanonical, hmajorant, hregularized, hpotentialLE⟩

end PParabolic.Internal.TierC.CapacityAddedTimeSlice

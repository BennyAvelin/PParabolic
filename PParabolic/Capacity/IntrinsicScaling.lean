/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
import PParabolic.Capacity.CompactReductionWeak
import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_box_boundary_application_source {n : ℕ}
    (p : PParabolic.Exponent) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∀ (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i) (a c : ℝ) (_hac : a < c),
      T '' PParabolic.Analysis.Comparison.comparisonBox lo hi a c =
          PParabolic.Analysis.Comparison.comparisonBox (r • lo) (r • hi) (b + s * a) (b + s * c) ∧
        T '' PParabolic.Analysis.Comparison.comparisonBoundary lo hi a c =
          PParabolic.Analysis.Comparison.comparisonBoundary (r • lo) (r • hi) (b + s * a) (b + s * c) := by
  dsimp only
  intro lo hi hbox a c hac
  exact PParabolic.Supersolutions.Internal.Comparison.intrinsic_box_boundary_transport_source p q r b hq hr lo hi hbox a c hac

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_superparabolicity_application_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → EReal) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsSuperparabolic p U u ↔
      PParabolic.IsSuperparabolic p (T ⁻¹' U)
        (fun z => ((q⁻¹ : ℝ) : EReal) * u (T z)) := by
  dsimp only
  exact PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp U hU q r b hq hr u

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_capacity_obstacle_scaling_source {n : ℕ}
    (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (q r b : ℝ) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    (fun z => q⁻¹ * PParabolic.Capacity.obstacle d (T z)) =
      (T ⁻¹' d.compactSet).indicator (fun _ => q⁻¹ * d.height) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  change (fun z => q⁻¹ * PParabolic.Capacity.obstacle d (T z)) =
    (T ⁻¹' d.compactSet).indicator (fun _ => q⁻¹ * d.height)
  funext z
  by_cases hz : T z ∈ d.compactSet
  · simp [PParabolic.Capacity.obstacle, hz]
  · simp [PParabolic.Capacity.obstacle, hz]

private theorem lowerRegularization_congrOn {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → EReal)
    (h : Set.EqOn u v U) (z : PParabolic.Space n × ℝ) :
    PParabolic.Analysis.Comparison.lowerRegularization U u z = PParabolic.Analysis.Comparison.lowerRegularization U v z := by
  unfold PParabolic.Analysis.Comparison.lowerRegularization
  apply iSup_congr
  intro ρ
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply iInf_congr
  intro y
  exact h (ρ.property.2 y.property)

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_capacity_majorants_reduction_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := PParabolic.Analysis.Comparison.continuationCylinder (d.radius / r) ((d.bottom - b) / s)
    let ψ := PParabolic.Capacity.obstacle d
    let ψ' := fun z => q⁻¹ * ψ (T z)
    PParabolic.Analysis.Comparison.IsBalayageObstacle (d.radius / r) ((d.bottom - b) / s) ψ' ∧
    T ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom = V ∧
    Set.BijOn (fun u : PParabolic.Space n × ℝ → EReal =>
      fun z => ((q⁻¹ : ℝ) : EReal) * u (T z))
      (PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom) ψ)
      (PParabolic.Supersolutions.Comparison.pointwiseMajorants p V ψ') ∧
    ∀ z ∈ V, PParabolic.Supersolutions.Comparison.pointwiseReduction p V ψ' z =
      ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom) ψ (T z) := by
  dsimp only
  exact PParabolic.Supersolutions.Internal.Comparison.intrinsic_majorants_reduction_transport_source hn p hp d.radius d.bottom
    d.radius_pos (PParabolic.Capacity.obstacle d) (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).1
    q r b hq hr

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_capacity_potential_scaling_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := PParabolic.Analysis.Comparison.continuationCylinder (d.radius / r) ((d.bottom - b) / s)
    ∀ z ∈ V,
      PParabolic.balayage p (d.radius / r) ((d.bottom - b) / s)
        (fun y => q⁻¹ * PParabolic.Capacity.obstacle d (T y)) z =
      ((q⁻¹ : ℝ) : EReal) *
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let C := PParabolic.Analysis.Comparison.continuationCylinder (n := n) d.radius d.bottom
  let V := PParabolic.Analysis.Comparison.continuationCylinder (n := n) (d.radius / r) ((d.bottom - b) / s)
  have hCopen : IsOpen C := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hmajorants := PParabolic.Capacity.Internal.Comparison.intrinsic_capacity_majorants_reduction_source hn p hp d q r b hq hr
  rcases hmajorants with ⟨_, hcont, _, hred⟩
  have hredOn : Set.EqOn
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p V
        (fun y => q⁻¹ * PParabolic.Capacity.obstacle d (T y)))
      (fun y => ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Supersolutions.Comparison.pointwiseReduction p C (PParabolic.Capacity.obstacle d) (T y)) V := by
    intro y hy
    exact hred y hy
  have hreg := PParabolic.Supersolutions.Internal.Comparison.intrinsic_lower_regularization_transport_source p C hCopen q r b hq hr
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p C (PParabolic.Capacity.obstacle d))
  intro z hz
  have hzPre : z ∈ T ⁻¹' C := by
    rw [hcont]
    exact hz
  have hregV := hreg z hzPre
  rw [hcont] at hregV
  change PParabolic.Analysis.Comparison.lowerRegularization V
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p V (fun y => q⁻¹ * PParabolic.Capacity.obstacle d (T y))) z =
    ((q⁻¹ : ℝ) : EReal) *
      PParabolic.Analysis.Comparison.lowerRegularization C (PParabolic.Supersolutions.Comparison.pointwiseReduction p C (PParabolic.Capacity.obstacle d)) (T z)
  calc
    PParabolic.Analysis.Comparison.lowerRegularization V
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p V (fun y => q⁻¹ * PParabolic.Capacity.obstacle d (T y))) z =
      PParabolic.Analysis.Comparison.lowerRegularization V
        (fun y => ((q⁻¹ : ℝ) : EReal) *
          PParabolic.Supersolutions.Comparison.pointwiseReduction p C (PParabolic.Capacity.obstacle d) (T y)) z :=
        Wiener.Comparison.lowerRegularization_congrOn V _ _ hredOn z
    _ = ((q⁻¹ : ℝ) : EReal) *
        PParabolic.Analysis.Comparison.lowerRegularization C (PParabolic.Supersolutions.Comparison.pointwiseReduction p C (PParabolic.Capacity.obstacle d)) (T z) :=
      hregV

private theorem intrinsic_compact_riesz_mass_scaling_source {n : ℕ}
    (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.Capacity.continuation d) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) u G)
    (μu : Measure (PParabolic.Capacity.continuation d)) [IsLocallyFiniteMeasure μu]
    (hμu : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
      (∫ y in PParabolic.Capacity.continuation d,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂μu)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := T ⁻¹' PParabolic.Capacity.continuation d
    ∃ μv : Measure V, IsLocallyFiniteMeasure μv ∧
      (∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V
          (fun z => q⁻¹ * u (T z)) Gv ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
          (∫ y in V,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => q⁻¹ * u (T z)) Gv φ y) =
            ∫ y : V, φ.val y.val ∂μv) ∧
      μv (Subtype.val ⁻¹' (T ⁻¹' d.compactSet)) =
        ENNReal.ofReal ((q * r ^ n)⁻¹) *
          μu (Subtype.val ⁻¹' d.compactSet) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let C := PParabolic.Capacity.continuation d
  let V := T ⁻¹' C
  have hs : 0 < s :=
    mul_pos (Real.rpow_pos_of_pos hq (2 - p.val))
      (Real.rpow_pos_of_pos hr p.val)
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b
    (hR := hr) (hT := hs)
  let K' := T ⁻¹' d.compactSet
  have hT (z : PParabolic.Space n × ℝ) : T z = e z := by
    simp [T, e, s,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hKcompact : IsCompact K' := by
    have heq : K' = e.symm '' d.compactSet := by
      ext z
      constructor
      · intro hz
        refine ⟨T z, hz, ?_⟩
        rw [hT]
        exact e.symm_apply_apply z
      · rintro ⟨x, hx, rfl⟩
        change T (e.symm x) ∈ d.compactSet
        rw [hT]
        simpa using hx
    rw [heq]
    exact d.isCompact.image e.symm.continuous
  have hKmeas : MeasurableSet K' := hKcompact.isClosed.measurableSet
  have hKsubset : K' ⊆ V := by
    intro z hz
    have hzC : T z ∈ C := by
      have hzD : T z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius)
          d.bottom d.top := d.subset hz
      change (T z).1 ∈ PParabolic.euclideanBall d.radius ∧ (T z).2 ∈ Ioi d.bottom
      exact ⟨hzD.1, hzD.2.1⟩
    exact hzC
  have himage : T '' K' = d.compactSet := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      refine ⟨e.symm z, ?_, ?_⟩
      · change T (e.symm z) ∈ d.compactSet
        rw [hT]
        simpa using hz
      · rw [hT]
        exact e.apply_symm_apply z
  have hscaled := PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure p C
    (by
      change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
      exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi)
    u hu G hG μu hμu q r b hq hr
  rcases hscaled with ⟨_, _, μv, hμv, hμvRep, hmass⟩
  have hmassK := hmass K' hKmeas hKsubset
  rw [himage] at hmassK
  exact ⟨μv, hμv, hμvRep, hmassK⟩



private theorem compactLowerRegularization_congrOn {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (f g : PParabolic.Space n × ℝ → EReal)
    (hfg : ∀ z ∈ U, f z = g z) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U f z =
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z := by
  unfold PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
  apply iSup_congr
  intro ρ
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply iInf_congr
  intro y
  exact hfg y.val (ρ.property.2 (subset_closure y.property))

private theorem compact_reduction_canonical_weak_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u ∧
      (∀ z : PParabolic.Capacity.continuation d,
        (u z.val : EReal) =
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val) ∧
      (∀ z : PParabolic.Capacity.continuation d,
        PParabolic.essLiminf (PParabolic.Capacity.continuation d) u z =
          (u z.val : EReal)) := by
  let U := PParabolic.Capacity.continuation d
  let ψ := PParabolic.Capacity.obstacle d
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ d.height := by
    intro z _
    by_cases hz : z ∈ d.compactSet
    · simp [ψ, PParabolic.Capacity.obstacle, hz, d.height_pos.le]
    · simp [ψ, PParabolic.Capacity.obstacle, hz, d.height_pos.le]
  have hredBounds := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1
  rcases PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d with ⟨_, ⟨u, huPot, _, _⟩⟩
  have huPointwise : ∀ z : U,
      (u z.val : EReal) = PParabolic.balayage p d.radius d.bottom ψ z.val := by
    intro z
    simpa only [PParabolic.Capacity.reducedContinuation] using huPot z
  have hEnvelopeData := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp U hU d.height d.height_pos.le ψ hψ
  have hBoundedSuper := hEnvelopeData.1
  have hboundedEq := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU d.height d.height_pos.le ψ hψ
  have hBalayageEq : ∀ z ∈ U,
      PParabolic.boundedBalayage p U ψ d.height z =
        PParabolic.balayage p d.radius d.bottom ψ z := by
    intro z hz
    change PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U
        (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ d.height) z =
      PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z
    calc
      PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ d.height) z =
        PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z :=
        compactLowerRegularization_congrOn U _ _ hboundedEq.2.2.1 z
      _ = PParabolic.Analysis.Comparison.lowerRegularization U
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z :=
        hboundedEq.2.2.2.1 _ z hz
  have huEqBounded : ∀ z ∈ U,
      (u z : EReal) = PParabolic.boundedBalayage p U ψ d.height z := by
    intro z hz
    calc
      (u z : EReal) = PParabolic.balayage p d.radius d.bottom ψ z :=
        huPointwise ⟨z, hz⟩
      _ = PParabolic.boundedBalayage p U ψ d.height z := (hBalayageEq z hz).symm
  have huSuper : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) := by
    rcases hBoundedSuper with ⟨hLSC, hnotBot, hdense, hcompare⟩
    have hfiniteSet :
        {z | z ∈ U ∧ (u z : EReal) ≠ ⊤} =
          {z | z ∈ U ∧ PParabolic.boundedBalayage p U ψ d.height z ≠ ⊤} := by
      ext z
      constructor
      · rintro ⟨hz, hne⟩
        exact ⟨hz, by simpa only [huEqBounded z hz] using hne⟩
      · rintro ⟨hz, hne⟩
        exact ⟨hz, by simpa only [huEqBounded z hz] using hne⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz a ha
      have hstart : a < PParabolic.boundedBalayage p U ψ d.height z := by
        rw [← huEqBounded z hz]
        exact ha
      filter_upwards [hLSC z hz a hstart, self_mem_nhdsWithin] with y hy hyU
      change a < (u y : EReal)
      rw [huEqBounded y hyU]
      exact hy
    · intro z hz
      change (u z : EReal) ≠ ⊥
      rw [huEqBounded z hz]
      exact hnotBot z hz
    · rw [hfiniteSet]
      exact hdense
    · intro lo hi a c hbox hac hclosure h hcont hpar hboundary z hz
      have hboundary' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a c,
          (h y : EReal) ≤ PParabolic.boundedBalayage p U ψ d.height y := by
        intro y hy
        have hyBoundaryClosure : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a c) := by
          have hboxClosure :
              closure (PParabolic.Analysis.Comparison.comparisonBox lo hi a c) =
                closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a c := by
            change closure (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a c) = _
            rw [closure_prod_eq, closure_Ioo hac.ne]
          rw [PParabolic.Analysis.Comparison.comparisonBoundary] at hy
          rw [hboxClosure]
          rcases hy with hy | hy
          · rcases hy with ⟨hx, ht⟩
            simp only [Set.mem_singleton_iff] at ht
            exact ⟨hx, by simp [ht, hac.le]⟩
          · rcases hy with ⟨hx, ht⟩
            exact ⟨frontier_subset_closure hx, ht⟩
        have hyU : y ∈ U := hclosure hyBoundaryClosure
        have hbound := hboundary y hy
        change (h y : EReal) ≤ (u y : EReal) at hbound
        rw [huEqBounded y hyU] at hbound
        exact hbound
      have hinside := hcompare lo hi a c hbox hac hclosure h hcont hpar hboundary' z hz
      have hzU : z ∈ U := hclosure (subset_closure hz)
      change (h z : EReal) ≤ (u z : EReal)
      rw [huEqBounded z hzU]
      exact hinside
  have huBounded : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M := by
    refine ⟨d.height, ?_⟩
    intro z hz
    have hbounds := hredBounds ⟨z, hz⟩
    have h0 : (0 : EReal) ≤ (u z : EReal) := by
      rw [huPot ⟨z, hz⟩]
      simpa only [PParabolic.Capacity.reducedContinuation] using hbounds.1
    have htop : (u z : EReal) ≤ (d.height : EReal) := by
      rw [huPot ⟨z, hz⟩]
      simpa only [PParabolic.Capacity.reducedContinuation] using hbounds.2
    have h0R : 0 ≤ u z := EReal.coe_le_coe_iff.mp h0
    have htopR : u z ≤ d.height := EReal.coe_le_coe_iff.mp htop
    calc
      |u z| = u z := abs_of_nonneg h0R
      _ ≤ d.height := htopR
  rcases (PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp U hU).1 u huSuper huBounded with ⟨hu, hcanonical⟩
  exact ⟨u, hu, huPointwise, hcanonical⟩

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_scaled_compactData_geometry_source {n : ℕ}
    (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius / r ∧ d'.bottom = (d.bottom - b) / s ∧
      d'.top = (d.top - b) / s ∧ d'.height = d.height / q ∧
      d'.compactSet = T ⁻¹' d.compactSet ∧
      T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
      T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos
    (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  have hT (z : PParabolic.Space n × ℝ) : T z = e z := by
    simp [T, e]
  have hspace :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r ⁻¹' PParabolic.euclideanBall d.radius =
        PParabolic.euclideanBall (d.radius / r) := by
    have hmul : r * (d.radius / r) = d.radius := by field_simp
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball
      (0 : PParabolic.Space n) hr (d.radius / r)
    rw [hmul] at h
    simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using h
  have htime :
      PParabolic.Equation.LocalEnergy.Scaling.affineTime b s ⁻¹' Ioo d.bottom d.top =
        Ioo ((d.bottom - b) / s) ((d.top - b) / s) :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv b hs d.bottom d.top
  have htimeCont :
      PParabolic.Equation.LocalEnergy.Scaling.affineTime b s ⁻¹' Ioi d.bottom =
        Ioi ((d.bottom - b) / s) := by
    ext t
    simp only [mem_preimage, mem_Ioi, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    constructor
    · intro ht
      apply (div_lt_iff₀ hs).2
      nlinarith
    · intro ht
      have ht' := (div_lt_iff₀ hs).1 ht
      nlinarith
  have hCyl : T ⁻¹' PParabolic.Capacity.cylinder d =
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (d.radius / r))
        ((d.bottom - b) / s) ((d.top - b) / s) := by
    change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r ⁻¹' PParabolic.euclideanBall d.radius) ×ˢ
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime b s ⁻¹' Ioo d.bottom d.top) = _
    rw [hspace, htime]
    simp [PParabolic.spaceTimeCylinder]
  have hCont : T ⁻¹' PParabolic.Capacity.continuation d =
      PParabolic.Analysis.Comparison.continuationCylinder (d.radius / r) ((d.bottom - b) / s) := by
    change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r ⁻¹' PParabolic.euclideanBall d.radius) ×ˢ
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime b s ⁻¹' Ioi d.bottom) = _
    rw [hspace, htimeCont]
    simp [PParabolic.Analysis.Comparison.continuationCylinder]
  let d' : PParabolic.CapacityDatum n := {
    radius := d.radius / r
    bottom := (d.bottom - b) / s
    top := (d.top - b) / s
    height := d.height / q
    compactSet := T ⁻¹' d.compactSet
    radius_pos := div_pos d.radius_pos hr
    bottom_lt_top := (div_lt_div_iff₀ hs hs).2
      (mul_lt_mul_of_pos_right (sub_lt_sub_right d.bottom_lt_top b) hs)
    height_pos := div_pos d.height_pos hq
    isCompact := by
      rw [show T ⁻¹' d.compactSet = e.symm '' d.compactSet by
        ext z
        constructor
        · intro hz
          refine ⟨T z, hz, ?_⟩
          rw [hT]
          exact e.symm_apply_apply z
        · rintro ⟨x, hx, rfl⟩
          change T (e.symm x) ∈ d.compactSet
          rw [hT]
          simpa using hx]
      exact d.isCompact.image e.symm.continuous
    subset := by
      intro z hz
      change T z ∈ d.compactSet at hz
      have hsource : T z ∈ PParabolic.Capacity.cylinder d := d.subset hz
      have hz' : z ∈ T ⁻¹' PParabolic.Capacity.cylinder d := hsource
      rw [hCyl] at hz'
      exact hz'
  }
  refine ⟨d', rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simpa [PParabolic.Capacity.cylinder, d'] using hCyl
  · simpa [PParabolic.Capacity.continuation, d'] using hCont


/-- The weak Riesz measure on an open subdomain is the restriction of the
measure on the larger domain, transported through the subtype inclusion. -/
theorem _root_.PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source {n : ℕ} (p : PParabolic.Exponent)
    (U Q : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hQ : IsOpen Q) (hQU : Q ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (GU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hGU : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u GU)
    (μU : Measure U) [IsLocallyFiniteMeasure μU]
    (hμU : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU φ z) =
        ∫ z : U, φ.val z.val ∂μU)
    (μQ : Measure Q) (hμQloc : IsLocallyFiniteMeasure μQ) (hμQreg : Measure.Regular μQ)
    (GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u GQ)
    (hμQ : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ) (volume.restrict Q) ∧
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ z) =
        ∫ z : Q, φ.val z.val ∂μQ) :
    ∀ F : Set (PParabolic.Space n × ℝ), F ⊆ Q →
      μQ (Subtype.val ⁻¹' F) = μU (Subtype.val ⁻¹' F) := by
  let f : Q → U := fun z => ⟨z.val, hQU z.property⟩
  have hfc : Continuous f := continuous_subtype_val.subtype_mk _
  have hf : MeasurableEmbedding f := by
    refine ⟨?_, hfc.measurable, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : U => z.val) hxy
    · intro S hS
      have heq : f '' S = Subtype.val ⁻¹' ((Subtype.val : Q → PParabolic.Space n × ℝ) '' S) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, hxz⟩
          refine ⟨x, hx, ?_⟩
          exact Subtype.ext hxz
      rw [heq]
      exact ((MeasurableEmbedding.subtype_coe hQ.measurableSet).measurableSet_image.2 hS).preimage
        measurable_subtype_coe
  let ν : Measure Q := Measure.comap f μU
  have hνloc : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x => ?_⟩
    obtain ⟨S, hS, hmS⟩ := μU.finiteAt_nhds (f x)
    refine ⟨f ⁻¹' S, hfc.continuousAt.preimage_mem_nhds hS, ?_⟩
    change Measure.comap f μU (f ⁻¹' S) < ⊤
    rw [hf.comap_apply]
    exact lt_of_le_of_lt (measure_mono (image_preimage_subset f S)) hmS
  have hνreg : Measure.Regular ν := by
    let : LocallyCompactSpace Q := hQ.locallyCompactSpace
    let : SigmaCompactSpace Q := inferInstance
    let : IsLocallyFiniteMeasure ν := hνloc
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have huQ : PParabolic.IsWeakSupersolution p Q u :=
    PParabolic.IsWeakSupersolution.restrict_open p U Q hU hQ hQU u hu
  have hGUQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u GU := by
    refine ⟨hGU.1.mono_measure (Measure.restrict_mono hQU le_rfl), ?_⟩
    intro D hD a b hab hc hsub
    exact hGU.2 D hD a b hab hc (hsub.trans hQU)
  have hνrep (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ z) =
        ∫ z : Q, φ.val z.val ∂ν := by
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hQU⟩
    have hzeroQ (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u GU φ.val
        (fun hm => hz (φ.property.2.2 hm))
    have hzeroU (z : PParabolic.Space n × ℝ) (hz : z ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU ψ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u GU ψ.val
        (fun hm => hz (ψ.property.2.2 hm))
    have hweak :
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU φ.val z) =
          ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU ψ.val z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroQ,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
    have hzero (z : U) (hz : z ∉ Set.range f) : φ.val z.val = 0 := by
      by_contra hn
      have hzQ : z.val ∈ Q := φ.property.2.2 ((subset_tsupport φ.val) hn)
      exact hz ⟨⟨z.val, hzQ⟩, Subtype.ext rfl⟩
    have hint : (∫ z : Q, φ.val z.val ∂ν) = ∫ z : U, φ.val z.val ∂μU := by
      calc
        (∫ z : Q, φ.val z.val ∂ν) =
            ∫ z : U, φ.val z.val ∂(Measure.map f ν) :=
          (hf.integral_map (fun z : U => φ.val z.val)).symm
        _ = ∫ z in Set.range f, φ.val z.val ∂μU := by rw [hf.map_comap]
        _ = ∫ z : U, φ.val z.val ∂μU :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    calc
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ z) =
          ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU φ z :=
        PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p Q hQ u huQ.1 GQ GU hGQ hGUQ φ
      _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU ψ z := hweak
      _ = ∫ z : U, φ.val z.val ∂μU := hμU ψ
      _ = ∫ z : Q, φ.val z.val ∂ν := hint.symm
  obtain ⟨μ, hμ, huniq⟩ := PParabolic.existsUnique_rieszMeasure p Q hQ u huQ
  have hμQeq : μQ = μ := huniq μQ ⟨hμQloc, hμQreg, GQ, hGQ, hμQ⟩
  have hνeq : ν = μ := huniq ν ⟨hνloc, hνreg, GQ, hGQ,
    fun φ => ⟨(hμQ φ).1, hνrep φ⟩⟩
  have heq : μQ = ν := hμQeq.trans hνeq.symm
  intro F hF
  rw [heq]
  change Measure.comap f μU (Subtype.val ⁻¹' F) = _
  rw [hf.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z.val, hF hz⟩, hz, Subtype.ext rfl⟩


/-- Riesz measures of the compact reduction agree under restriction from the
continuation cylinder to the finite cylinder. -/
private theorem compact_reduction_riesz_restriction_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (GU GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (μU : Measure (PParabolic.Capacity.continuation d)) (μQ : Measure (PParabolic.Capacity.cylinder d)),
      PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) u ∧
      (∀ z : PParabolic.Capacity.continuation d, (u z.val : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Capacity.cylinder d) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) u GU ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d) u GQ ∧
      IsLocallyFiniteMeasure μU ∧ Measure.Regular μU ∧
      IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU φ)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GU φ z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μU) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ)
          (volume.restrict (PParabolic.Capacity.cylinder d)) ∧
        (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ z) =
          ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂μQ) ∧
      (∀ F : Set (PParabolic.Space n × ℝ), F ⊆ PParabolic.Capacity.cylinder d →
        μQ (Subtype.val ⁻¹' F) = μU (Subtype.val ⁻¹' F)) := by
  have hU : IsOpen (PParabolic.Capacity.continuation d) := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hQ : IsOpen (PParabolic.Capacity.cylinder d) := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQU : PParabolic.Capacity.cylinder d ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2 ∧ z.2 < d.top at hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩
  obtain ⟨u, hu, hpoint, _hc⟩ :=
    compact_reduction_canonical_weak_source hn p hp d
  have huQ := PParabolic.IsWeakSupersolution.restrict_open p _ _ hU hQ hQU u hu
  obtain ⟨μU, ⟨hμUloc, hμUreg, GU, hGU, hμU⟩, _⟩ :=
    PParabolic.existsUnique_rieszMeasure p (PParabolic.Capacity.continuation d) hU u hu
  obtain ⟨μQ, ⟨hμQloc, hμQreg, GQ, hGQ, hμQ⟩, _⟩ :=
    PParabolic.existsUnique_rieszMeasure p (PParabolic.Capacity.cylinder d) hQ u huQ
  let : IsLocallyFiniteMeasure μU := hμUloc
  have hlink := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p _ _ hU hQ hQU u hu GU hGU μU
    (fun φ => (hμU φ).2) μQ hμQloc hμQreg GQ hGQ hμQ
  exact ⟨u, GU, GQ, μU, μQ, hu, hpoint, huQ, hGU, hGQ,
    hμUloc, hμUreg, hμQloc, hμQreg, hμU, hμQ, hlink⟩

theorem _root_.PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source {n : ℕ}
    (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (q r b : ℝ) (_hq : 0 < q) (_hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius / r ∧ d'.bottom = (d.bottom - b) / s ∧
      d'.top = (d.top - b) / s ∧ d'.height = d.height / q ∧
      d'.compactSet = T ⁻¹' d.compactSet ∧
      T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
      T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
      (∀ z ∈ PParabolic.Capacity.continuation d',
        PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z =
          ((q⁻¹ : ℝ) : EReal) *
            PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z)) ∧
      ∃ (u v : PParabolic.Space n × ℝ → ℝ)
        (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μu : Measure (PParabolic.Capacity.cylinder d)) (μv : Measure (PParabolic.Capacity.cylinder d')),
        (∀ z ∈ PParabolic.Capacity.continuation d, (u z : EReal) =
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d', (v z : EReal) =
          PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d', v z = q⁻¹ * u (T z)) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.cylinder d) u ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.cylinder d') v ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d) u G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d') v H ∧
        IsLocallyFiniteMeasure μu ∧ Measure.Regular μu ∧
        IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ)
            (volume.restrict (PParabolic.Capacity.cylinder d)) ∧
          (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
            ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂μu) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d'),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ)
            (volume.restrict (PParabolic.Capacity.cylinder d')) ∧
          (∫ z in PParabolic.Capacity.cylinder d', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) =
            ∫ z : PParabolic.Capacity.cylinder d', φ.val z.val ∂μv) ∧
        (∀ ν : Measure (PParabolic.Capacity.cylinder d), IsLocallyFiniteMeasure ν →
          Measure.Regular ν →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
            (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
              ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂ν) → ν = μu) ∧
        (∀ ν : Measure (PParabolic.Capacity.cylinder d'), IsLocallyFiniteMeasure ν →
          Measure.Regular ν →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d'),
            (∫ z in PParabolic.Capacity.cylinder d', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) =
              ∫ z : PParabolic.Capacity.cylinder d', φ.val z.val ∂ν) → ν = μv) ∧
        (∀ F : Set (PParabolic.Space n × ℝ), MeasurableSet F → F ⊆ PParabolic.Capacity.cylinder d' →
          μv (Subtype.val ⁻¹' F) = ENNReal.ofReal ((q * r ^ n)⁻¹) *
            μu (Subtype.val ⁻¹' (T '' F))) ∧
        μv (Subtype.val ⁻¹' d'.compactSet) = ENNReal.ofReal ((q * r ^ n)⁻¹) *
          μu (Subtype.val ⁻¹' d.compactSet) := by
  dsimp only
  let s : ℝ := q ^ (2 - p.val) * r ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos _hq _) (Real.rpow_pos_of_pos _hr _)
  obtain ⟨d', hR, hb, ht, ha, hk, hQ, hC⟩ :=
    PParabolic.Capacity.Internal.Comparison.intrinsic_scaled_compactData_geometry_source p d q r b _hq _hr
  have hQopen : IsOpen (PParabolic.Capacity.cylinder d) := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQ'open : IsOpen (PParabolic.Capacity.cylinder d') := by
    change IsOpen (PParabolic.euclideanBall d'.radius ×ˢ Ioo d'.bottom d'.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d'.radius).prod isOpen_Ioo
  obtain ⟨u, GU, G, μU, μu, hu, hpoint, huQ, hGU, hG,
    hμUloc, hμUreg, hμuloc, hμureg, hμUrep, hμurep, hlink⟩ :=
    Wiener.Comparison.compact_reduction_riesz_restriction_source _hn p _hp d
  have hobstacle : PParabolic.Capacity.obstacle d' = fun z => q⁻¹ * PParabolic.Capacity.obstacle d (T z) := by
    have hobs := PParabolic.Capacity.Internal.Comparison.intrinsic_capacity_obstacle_scaling_source p d q r b
    dsimp only at hobs
    funext z
    have heq := (congrFun hobs z).symm
    simpa [PParabolic.Capacity.obstacle, hk, ha, div_eq_mul_inv, mul_comm, T, s] using heq
  have hpot : ∀ z ∈ PParabolic.Capacity.continuation d',
      PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z =
        ((q⁻¹ : ℝ) : EReal) *
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z) := by
    intro z hz
    have hz' : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (d.radius / r) ((d.bottom - b) / s) := by
      simpa only [PParabolic.Capacity.continuation, hR, hb] using hz
    have hh := PParabolic.Capacity.Internal.Comparison.intrinsic_capacity_potential_scaling_source _hn p _hp d q r b _hq _hr z hz'
    simpa only [hR, hb, hobstacle, T, s] using hh
  let v : PParabolic.Space n × ℝ → ℝ := fun z => q⁻¹ * u (T z)
  have hvpoint : ∀ z ∈ PParabolic.Capacity.continuation d', (v z : EReal) =
      PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z := by
    intro z hz
    have hzU : T z ∈ PParabolic.Capacity.continuation d := by
      have hzV : z ∈ T ⁻¹' PParabolic.Capacity.continuation d := by rw [hC]; exact hz
      exact hzV
    rw [hpot z hz, ← hpoint ⟨T z, hzU⟩]
    exact EReal.coe_mul (q⁻¹) (u (T z))
  obtain ⟨μuc, _hμuc, hμucUnique⟩ :=
    PParabolic.existsUnique_rieszMeasure p (PParabolic.Capacity.cylinder d) hQopen u huQ
  have hμueq : μu = μuc := hμucUnique μu ⟨hμuloc, hμureg, G, hG, hμurep⟩
  have hμurep' (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d)) :
      (∫ y in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : PParabolic.Capacity.cylinder d, φ.val y.val ∂μu := (hμurep φ).2
  have hscaled := @PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure n p
    (PParabolic.Capacity.cylinder d) hQopen u huQ G hG μu hμuloc hμurep' q r b _hq _hr
  dsimp only at hscaled
  rw [hQ] at hscaled
  obtain ⟨hvQ, _, μv, hμvloc, ⟨H, hH, hμvrep⟩, hmass⟩ := hscaled
  have hμvreg : Measure.Regular μv := by
    let : LocallyCompactSpace (PParabolic.Capacity.cylinder d') := hQ'open.locallyCompactSpace
    let : SigmaCompactSpace (PParabolic.Capacity.cylinder d') := inferInstance
    let : IsLocallyFiniteMeasure μv := hμvloc
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μv
  obtain ⟨μvc, hμvc, hμvcUnique⟩ :=
    PParabolic.existsUnique_rieszMeasure p (PParabolic.Capacity.cylinder d') hQ'open v hvQ
  rcases hμvc with ⟨hμvcloc, hμvcreg, Hc, hHc, hμvcrep⟩
  have hμvEq : μv = μvc := by
    apply hμvcUnique μv
    refine ⟨hμvloc, hμvreg, Hc, hHc, ?_⟩
    intro φ
    refine ⟨(hμvcrep φ).1, ?_⟩
    calc
      (∫ y in PParabolic.Capacity.cylinder d', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Hc φ y) =
          ∫ y in PParabolic.Capacity.cylinder d', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ y :=
        PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p _ hQ'open v hvQ.1
          Hc H hHc hH φ
      _ = ∫ y : PParabolic.Capacity.cylinder d', φ.val y.val ∂μv := hμvrep φ
  have hmass' (F : Set (PParabolic.Space n × ℝ)) (hF : MeasurableSet F)
      (hFQ : F ⊆ PParabolic.Capacity.cylinder d') :
      μvc (Subtype.val ⁻¹' F) = ENNReal.ofReal ((q * r ^ n)⁻¹) *
        μu (Subtype.val ⁻¹' (T '' F)) := by
    rw [← hμvEq]
    exact hmass F hF hFQ
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b _hr hs
  have hT (z : PParabolic.Space n × ℝ) : T z = e z := by simp [T, e]
  have himage : T '' d'.compactSet = d.compactSet := by
    rw [hk]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      refine ⟨e.symm z, ?_, ?_⟩
      · change T (e.symm z) ∈ d.compactSet
        rw [hT]
        simpa using hz
      · rw [hT]
        exact e.apply_symm_apply z
  have hKLink := hlink d.compactSet d.subset
  have hmassCont := hmass' d'.compactSet d'.isCompact.isClosed.measurableSet d'.subset
  rw [himage, hKLink] at hmassCont
  have hmassK : μvc (Subtype.val ⁻¹' d'.compactSet) =
      ENNReal.ofReal ((q * r ^ n)⁻¹) * μu (Subtype.val ⁻¹' d.compactSet) := by
    rw [hKLink]
    exact hmassCont
  refine ⟨d', hR, hb, ht, ha, hk, hQ, hC, hpot,
    u, v, G, Hc, μu, μvc, ?_, hvpoint, ?_, huQ, hvQ, hG, hHc,
    hμuloc, hμureg, hμvcloc, hμvcreg, hμurep, hμvcrep, ?_, ?_, hmass', hmassK⟩
  · intro z hz
    exact hpoint ⟨z, hz⟩
  · intro z _
    rfl
  · intro ν hνloc hνreg hνrep
    exact (hμucUnique ν ⟨hνloc, hνreg, G, hG,
      fun φ => ⟨(hμurep φ).1, hνrep φ⟩⟩).trans hμueq.symm
  · intro ν hνloc hνreg hνrep
    exact hμvcUnique ν ⟨hνloc, hνreg, Hc, hHc, fun φ => ⟨(hμvcrep φ).1, hνrep φ⟩⟩

end Wiener.Comparison

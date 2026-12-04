/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.CapacityDomainPinnedPenaltyMass
public import PParabolic.Capacity.Infrastructure.Necessity.CapacityDomainCompactApproximationUse
public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicityLimit
public import PParabolic.Capacity.RieszMeasure.SmoothTestFiniteRiesz
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionComparison
import PParabolic.Obstacle.Penalty.Existence
import PParabolic.Capacity.ContinuousCrossStart
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import Mathlib.Tactic
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.LocalEnergy.Weak
open Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open Wiener.Comparison
open scoped Topology ENNReal

/-- The finite-reference capacity domain comparison, including the
penalization and both source-mass limits. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.capacity_domain_monotonicity_penalty_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀) :
    let Q₀ := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀
    let Ω₁ := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
    let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb.trans (hbc.trans hc),ha,hK,
      fun _ hz => ⟨hR (subset_closure (hKQ hz).1),hb.trans (hKQ hz).2.1,(hKQ hz).2.2.trans hc⟩⟩
    ∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (u : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ) (P : ℕ → PParabolic.Space n × ℝ → ℝ)
      (F : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : ℕ → Measure Ω₁),
      ∃ hKj : ∀ j, IsCompact (Kj j),
      ∃ hKjQ : ∀ j, Kj j ⊆ Q₀,
      let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
        { d₀ with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
      (∀ j, K ⊆ interior (Kj j)) ∧ Antitone Kj ∧ (⋂ j, Kj j) = K ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j)) ∧
      (∀ j, tsupport (ψ j) ⊆ Kj j) ∧
      (∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
      (∀ j, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψ j z = a) ∧
      (∀ j z, ψ (j+1) z ≤ ψ j z) ∧
      (∀ O, IsOpen O → K ⊆ O → ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ O) ∧
      (∀ j k, ContinuousOn (u j k) Ω₁) ∧
      (∀ j k z, z ∈ Ω₁ → 0 ≤ u j k z ∧ u j k z ≤ a) ∧
      (∀ j k z, z ∈ Ω₁ →
        0 ≤ ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0 ∧
        ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0 ≤ ((k+1:ℕ):ℝ)*a) ∧
      (∀ j k z, z ∈ Ω₁ → z ∉ Kj j → ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0 = 0) ∧
      (∀ j k, (∫ z in Ω₁, ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)).toReal) ∧
      (∀ j z, z ∈ Ω₁ → PParabolic.balayage p R₁ b₁ (ψ j) z = (P j z : EReal)) ∧
      (∀ j, IsLocallyFiniteMeasure (μ j) ∧ Measure.Regular (μ j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω₁ (P j) (F j) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω₁,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) (F j) φ.val) (volume.restrict Ω₁) ∧
          (∫ z in Ω₁, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) (F j) φ.val z) = ∫ z : Ω₁, φ.val z.val ∂(μ j)) ∧
        (μ j).support ⊆ {z : Ω₁ | z.val ∈ tsupport (ψ j)} ∧ (μ j) univ < ⊤) ∧
      (∀ j, Tendsto (fun k => ∫ z in Ω₁, ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0) atTop
        (𝓝 ((μ j) univ).toReal)) ∧
      Tendsto (fun j => (μ j) univ) atTop (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁)) ∧
      Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) atTop (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀)) ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ ∧
      (∀ j, ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R₁ b₁,
          (∀ k T (hT : b₁ < T),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R₁) (PParabolic.Analysis.isBounded_euclideanBall R₁)
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j)) (paths k T hT) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₁ T,
              (fun x => u j k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₁)]
                (paths k T hT).interior t) ∧
          (∀ k, ∃ f : PParabolic.Space n × ℝ → ℝ,
            Measurable f ∧
            (∀ z ∈ PParabolic.euclideanBall R₁ ×ˢ Ioo b₁ c₁,
              f z = ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0) ∧
            ∃ vS : ∀ S : ℝ, c₀ < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ S,
              (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
                (PParabolic.Analysis.isBounded_euclideanBall R₀) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
                (hbc.trans hS) 0
                (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (Kj j) f (x,t.val)) (vS S hS)) ∧
              (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b₀ c₀,
                ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
                  0 ≤ vS S hS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS.le t) x ∧
                  vS S hS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS.le t) x ≤
                    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hR)
                      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (paths k c₁ (hb.trans (hbc.trans hc))) hb.le hc.le) t x ∧
                  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hR)
                    (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (paths k c₁ (hb.trans (hbc.trans hc))) hb.le hc.le) t x ≤ a)) ∧
          (let T := c₁ + 1
           let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ T
           ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (ν : ℕ → Measure Q) (μQ : Measure Q),
             (∀ k, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₁ T,
               (fun x => v k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₁)]
                 (paths k T (by dsimp [T]; linarith)).interior t) ∧
             (∀ k, v k =ᵐ[volume.restrict Q] u j k) ∧
             (∀ (k : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Q),
               (∫ z in Q, ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0 * φ.val z) =
                 ∫ z : Q, φ.val z.val ∂(ν k)) ∧
             (∀ k, IsLocallyFiniteMeasure (ν k) ∧ Measure.Regular (ν k) ∧
               (ν k).support ⊆ {z : Q | z.val ∈ Kj j}) ∧
             IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
             μQ.support ⊆ {z : Q | z.val ∈ Kj j} ∧
             (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
               Tendsto (fun k => ∫ z : Q, φ.val z.val ∂(ν k)) atTop
                 (𝓝 (∫ z : Q, φ.val z.val ∂μQ))) ∧
             Tendsto (fun k => (ν k) univ) atTop (𝓝 (μQ univ)) ∧
             μQ univ = (μ j) univ ∧
             (∀ S : Set (PParabolic.Space n × ℝ), S ⊆ Q →
               μQ (Subtype.val ⁻¹' S) = (μ j) (Subtype.val ⁻¹' S)))) := by
  classical
  have ae_cylinder_eq_of_sections {n : ℕ}
      (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
      (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
      (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
      (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w (x,t.val)) :
      v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
      exact hv
    have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
      exact hw
    have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm
      (hs.mono fun _ hs => hs.mono fun _ hx => hx.le)
    have hprod' := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (fun y => w (y.1,y.2.val)) (fun y => v (y.1,y.2.val)) hwm hvm
      (hs.mono fun _ hs => hs.mono fun _ hx => hx.ge)
    rw [← hμ]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp (by
      filter_upwards [hprod,hprod'] with y hy hy'
      exact le_antisymm hy hy')
  have time_shift_superparabolic {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
      (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
      (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (s : ℝ) (u : PParabolic.Space n × ℝ → EReal) :
      PParabolic.IsSuperparabolic p U u ↔
        PParabolic.IsSuperparabolic p ((fun z : PParabolic.Space n × ℝ => (z.1, s + z.2)) ⁻¹' U)
          (fun z => u (z.1, s + z.2)) := by
    have h := PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp U hU 1 1 s
      (by norm_num) (by norm_num) u
    have hT : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s 1 1 =
        (fun z : PParabolic.Space n × ℝ => (z.1, s + z.2)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul, one_mul]
    simp only [Real.one_rpow, mul_one, inv_one, EReal.coe_one, one_mul] at h
    rw [hT] at h
    exact h

  have constant_future_subparabolic {n : ℕ} (p : PParabolic.Exponent)
      (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
      (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
      (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
      (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
      PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) := by
    have hstruct := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_negative_lsc_and_finite p Θ hΘ v m M hv hb
    refine ⟨hstruct.1, hstruct.2.1, hstruct.2.2, ?_⟩
    intro a b s t hab hst hbox h hc hp hbd
    by_cases ht : t < 0
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box p Θ v m hv a b s t hab hst
        ht hbox h hc hp hbd
    · by_cases hs : 0 ≤ s
      · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box p Θ hΘ v m M hb a b s t hst hs
          hbox h hc hp hbd
      · have hspast : s < 0 := lt_of_not_ge hs
        have htfuture : 0 ≤ t := le_of_not_gt ht
        exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box p Θ hΘ v m M hv hb a b s t hab
          hspast htfuture hbox h hc hp hbd

  /- A continuous obstacle supported before the top has the same canonical
  reduction on the finite cylinder and its continuation cylinder. -/
  have finite_reduction_eq_continuation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
      (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
      (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
      (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
      (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
      ∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ∧
        PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z =
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z := by
    classical
    dsimp only
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
    have hsΩ : tsupport ψ ⊆ Ω := hsψ.trans hQΩ
    obtain ⟨U,_hUc,_hUw,hUb,_hBottom,_hLat,_hTrace,_hSol,_hOff,_hWeakMin,hUs,hUmin,hUred⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
    obtain ⟨V,_hVc,_hVw,hVb,_hBottom',_hLat',_hTrace',_hSol',_hOff',hVs,hVmin,hVred,_⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ hψ hcψ hsΩ hbψ
    let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi (b - T)
    let v : PParabolic.Space n × ℝ → EReal := fun z => -((U (z.1, T + z.2)) : EReal)
    have hΘopen : IsOpen Θ := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
    have hpre : ((fun z : PParabolic.Space n × ℝ => (z.1, T + z.2)) ⁻¹' Q) = PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := by
      ext z
      simp only [mem_preimage, Q, Θ, PParabolic.spaceTimeCylinder, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
        mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨hx,hb,ht⟩
        exact ⟨⟨hx,by linarith only [hb]⟩,by linarith only [ht]⟩
      · rintro ⟨⟨hx,hb⟩,ht⟩
        exact ⟨hx,by linarith only [hb],by linarith only [ht]⟩
    have hshift := (time_shift_superparabolic hn p hp Q hQopen T
      (fun z => (U z : EReal))).1 hUs
    rw [hpre] at hshift
    have hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v := by
      change PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => -v z)
      simpa only [v,neg_neg] using hshift
    have hbnd : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, ((-a : ℝ) : EReal) ≤ v z ∧ v z ≤ (0 : EReal) := by
      intro z hz
      have hzQ : (z.1,T+z.2) ∈ Q := by
        have hzpre : z ∈ ((fun z : PParabolic.Space n × ℝ => (z.1,T+z.2)) ⁻¹' Q) := by
          rw [hpre]
          exact hz
        exact hzpre
      have hu := hUb (z.1,T+z.2) ⟨subset_closure hzQ.1,hzQ.2.1.le,hzQ.2.2.le⟩
      constructor
      · simpa only [v,EReal.coe_neg] using EReal.coe_le_coe_iff.mpr (neg_le_neg hu.2.1)
      · simpa only [v,EReal.coe_neg,EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hu.1)
    let w : PParabolic.Space n × ℝ → EReal := fun z => -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v (-a) z
    have hw : PParabolic.IsSuperparabolic p Θ w := constant_future_subparabolic p Θ hΘopen v (-a) 0 hv hbnd
    let W : PParabolic.Space n × ℝ → EReal := fun z => w (z.1,-T+z.2)
    have hpreΩ : ((fun z : PParabolic.Space n × ℝ => (z.1,-T+z.2)) ⁻¹' Θ) = Ω := by
      ext z
      simp only [mem_preimage, Θ, Ω, PParabolic.Analysis.Comparison.continuationCylinder, mem_prod, mem_Ioi]
      constructor <;> rintro ⟨hx,ht⟩ <;> exact ⟨hx,by linarith only [ht]⟩
    have hW := (time_shift_superparabolic hn p hp Θ hΘopen (-T) w).1 hw
    rw [hpreΩ] at hW
    have hWvalue (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : W z = (U z : EReal) := by
      have ht : -T+z.2 < 0 := by linarith only [hz.2.2]
      have htime : T+(-T+z.2) = z.2 := by ring
      simp only [W,w,PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension,if_pos ht,v,neg_neg,htime,Prod.eta]
    have hWmajor : W ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
      refine ⟨hW,?_⟩
      intro z hz
      have hzΘ : (z.1,-T+z.2) ∈ Θ := by
        have hzpre : z ∈ ((fun z : PParabolic.Space n × ℝ => (z.1,-T+z.2)) ⁻¹' Θ) := by
          rw [hpreΩ]
          exact hz
        exact hzpre
      have hm : max (-a) (0:ℝ) = 0 := max_eq_right (neg_nonpos.mpr ha)
      have hupper := (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘopen v (-a) 0 hbnd (z.1,-T+z.2) hzΘ).2
      rw [hm] at hupper
      have hnonneg : 0 ≤ W z := by
        have h := EReal.neg_le_neg_iff.mpr hupper
        simpa only [W,w,EReal.coe_zero,neg_zero] using h
      refine ⟨hnonneg,?_⟩
      by_cases hzT : z.2 < T
      · have hzQ : z ∈ Q := ⟨hz.1,hz.2,hzT⟩
        rw [hWvalue z hzQ]
        exact EReal.coe_le_coe_iff.mpr (hUb z ⟨subset_closure hzQ.1,hzQ.2.1.le,hzQ.2.2.le⟩).2.2
      · have hnot : z ∉ tsupport ψ := fun h => hzT (hsψ h).2.2
        have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
        rw [hzero]
        simpa only [EReal.coe_zero] using hnonneg
    have hVshort : PParabolic.IsSuperparabolic p Q (fun z => (V z : EReal)) := by
      refine ⟨hVs.1.mono hQΩ,fun z hz => hVs.2.1 z (hQΩ hz),?_,?_⟩
      · intro z hz
        exact subset_closure ⟨hz,EReal.coe_ne_top _⟩
      · intro x y s t hxy hst hbox h hh hp' hb z hz
        exact hVs.2.2.2 x y s t hxy hst (hbox.trans hQΩ) h hh hp' hb z hz
    have hVmajor : (fun z => (V z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ := by
      refine ⟨hVshort,?_⟩
      intro z hz
      have hvz := hVb z (hQΩ hz)
      exact ⟨by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hvz.1,
        EReal.coe_le_coe_iff.mpr hvz.2.2⟩
    intro z hz
    have hleft : (U z : EReal) ≤ (V z : EReal) := hUmin _ hVmajor z hz
    have hright : (V z : EReal) ≤ (U z : EReal) := by
      have h := hVmin W hWmajor z (hQΩ hz)
      rwa [hWvalue z hz] at h
    have huv : U z = V z := EReal.coe_injective (le_antisymm hleft hright)
    exact ⟨(hUred z hz).1.trans (by rw [huv]; exact (hVred z (hQΩ hz)).1.symm),
      (hUred z hz).2.trans (by rw [huv]; exact (hVred z (hQΩ hz)).2.symm)⟩
  let Q₀ : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀
  let Ω₁ : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
  have hΩ : IsOpen Ω₁ := (PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioi
  have hb₁c₁ : b₁ < c₁ := hb.trans (hbc.trans hc)
  have hQ₀₁ : Q₀ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ c₁ := by
    intro z hz
    exact ⟨hR (subset_closure hz.1),hb.trans hz.2.1,hz.2.2.trans hc⟩
  let d₀ : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
  let d₁ : PParabolic.CapacityDatum n := ⟨R₁,b₁,c₁,a,K,hR₁,hb₁c₁,ha,hK,hKQ.trans hQ₀₁⟩
  obtain ⟨Kj,ψ,hKj,hnear,hanti,hinter,hKjQ,hψ,hψsupp,hψbounds,hψnear,
    _hpen,hstep,hevent,houter⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_capacity_domain_compact_approximation_use_site_source hn p hp
      R₀ R₁ b₀ c₀ b₁ c₁ a hR₀ hR₁ hbc hb₁c₁ ha hQ₀₁ K hK hKQ
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { d₀ with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
  have hdata (j : ℕ) := PParabolic.Capacity.Internal.Necessity.smooth_penalty_capacity_bound_pinned_mass hn p hp
    R₀ R₁ b₀ c₀ b₁ c₁ a hR₀ hR₁ hR hb hbc hc ha (Kj j) (hKj j) (hKjQ j)
    (ψ j) (hψ j) (hψsupp j) (hψbounds j)
  choose u P F μ hdata using hdata
  obtain ⟨U,G,_H,ν,_μSource,hU,_hmono,_hpoint,_hae,hraw,hνrep,
    _hνsupp,_hweak,_hμloc,_hμreg,_hμrep,_hμsupp,hνlim,hνcap⟩ := houter
  have heq (j : ℕ) : ν j = μ j := by
    have hPU : EqOn (U j) (P j) Ω₁ := by
      intro z hz
      exact EReal.coe_injective ((hU j z hz).symm.trans ((hdata j).2.2.2.2.1 z hz))
    have hPUae : U j =ᵐ[volume.restrict Ω₁] P j := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact hPU hz
    have hrawP := PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source hPUae (hraw j)
    have hrepP (φ : PParabolic.Analysis.smoothTestSubmodule Ω₁) :
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) (G j) φ.val) (volume.restrict Ω₁) ∧
        Integrable (fun z : Ω₁ => φ.val z.val) (ν j) ∧
        (∫ z in Ω₁, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) (G j) φ.val z) =
          ∫ z : Ω₁, φ.val z.val ∂(ν j) := by
      have hInt : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val =ᵐ[volume.restrict Ω₁]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) (G j) φ.val := by
        filter_upwards [hPUae] with z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
      exact ⟨(hνrep j φ).1.congr hInt,(hνrep j φ).2.1,
        (integral_congr_ae hInt).symm.trans (hνrep j φ).2.2⟩
    exact PParabolic.Capacity.Internal.PotentialTheory.weakRieszMeasure_eq_of_test_integrable p Ω₁ hΩ (P j)
      (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hrawP)) (μ j) (ν j) (hdata j).2.2.2.2.2.1
      (hdata j).2.2.2.2.2.2.1 (F j) (G j) (hdata j).2.2.2.2.2.2.2.1
      hrawP.1.coherent (hdata j).2.2.2.2.2.2.2.2.1 hrepP
  have hμlim : Tendsto (fun j => (μ j) univ) atTop (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁)) := by
    have hfun : (fun j => (ν j) univ) = fun j => (μ j) univ := by
      funext j
      rw [heq j]
    rw [hfun] at hνlim
    change Tendsto (fun j => (μ j) univ) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁
        (Subtype.val ⁻¹' K)))
    rw [← hνcap]
    exact hνlim
  have hcaplim := PParabolic.Boundary.Internal.Necessity.compactCapacity_decreasing_neighborhood_limit hn p hp d₀ Kj hKj hKjQ hanti hinter
  have hfin₀ : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ < ⊤ := by
    exact (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₀).2.2.2.2.1
  have hfin₁ : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ < ⊤ := by
    exact (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₁).2.2.2.2.1
  have hμreal := (ENNReal.tendsto_toReal (ne_of_lt hfin₁)).comp hμlim
  have hreal : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀).toReal := by
    exact le_of_tendsto_of_tendsto hμreal hcaplim.2
      (Filter.Eventually.of_forall (fun j => by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hbound,_⟩ := hdata j
        exact hbound))
  have hcap : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₀ := by
    have := ENNReal.ofReal_le_ofReal hreal
    simpa only [ENNReal.ofReal_toReal (ne_of_lt hfin₁), ENNReal.ofReal_toReal (ne_of_lt hfin₀)] using this
  refine ⟨Kj,ψ,u,P,F,μ,hKj,hKjQ,hnear,hanti,hinter,hψ,hψsupp,hψbounds,hψnear,hstep,hevent,?_,?_,?_,?_,?_,?_,?_,?_,hμlim,hcaplim.1,hcap,?_⟩
  · intro j; exact (hdata j).1
  · intro j; exact (hdata j).2.1
  · intro j k z hz
    have hu := (hdata j).2.1 k z hz
    have hψz := hψbounds j z
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_left (max_le (by linarith) ha.le) (Nat.cast_nonneg _)
  · intro j; exact (hdata j).2.2.1
  · intro j; exact (hdata j).2.2.2.1
  · intro j; exact (hdata j).2.2.2.2.1
  · intro j; exact ⟨(hdata j).2.2.2.2.2.1,(hdata j).2.2.2.2.2.2.1,
      (hdata j).2.2.2.2.2.2.2.1,(hdata j).2.2.2.2.2.2.2.2.1,
      (hdata j).2.2.2.2.2.2.2.2.2.1,(hdata j).2.2.2.2.2.2.2.2.2.2.1⟩
  · intro j; exact (hdata j).2.2.2.2.2.2.2.2.2.2.2.1
  · intro j
    obtain ⟨_hc,_hb,_hs,_hws,_hP,_hml,_hmr,_hF,_hmrep,_hmsupp,_hmfin,_hlim,_hmcap,
      hpE,paths,hpaths⟩ := hdata j
    refine ⟨hpE,paths,hpaths,?_,?_⟩
    · intro k
      have hb₁c₁' : b₁ < c₁ := hb.trans (hbc.trans hc)
      obtain ⟨f,z,e,hfm,hfb,henergy,hforced,hpathbound,hfeq⟩ :=
        PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p hpE R₁ b₁ c₁ a hb₁c₁' (ψ j)
          (hψ j).continuous (hψbounds j) k (u j k) (paths k c₁ hb₁c₁')
          (hpaths k c₁ hb₁c₁').1 ((hdata j).1 k) ((hdata j).2.1 k)
          (hpaths k c₁ hb₁c₁').2
      have hcompare := PParabolic.Capacity.Internal.Necessity.nproof_source_restriction_positive_part_comparison_source hn p hp
        R₁ R₀ b₁ b₀ c₀ c₁ (((k+1:ℕ):ℝ)*a) a hR₀ hR hb hbc hc (by positivity)
        (Kj j) (hKj j) (hKjQ j) f hfm hfb (paths k c₁ hb₁c₁') z e henergy hforced hpathbound
      obtain ⟨_hind,_horder,_bK,_hbb,_hbc,_hmargin,vS,hsol,_hcompat,_hcommon,hcomparison⟩ := hcompare
      exact ⟨f,hfm,hfeq,vS,hsol,hcomparison⟩
    · let T : ℝ := c₁ + 1
      let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ T
      have hT : b₁ < T := by dsimp [T]; linarith
      have hcT : c₁ < T := by dsimp [T]; linarith
      have hψcompact : HasCompactSupport (ψ j) :=
        (hKj j).of_isClosed_subset (isClosed_tsupport (ψ j)) (hψsupp j)
      have hψQ : tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ c₁ :=
        (hψsupp j).trans ((hKjQ j).trans hQ₀₁)
      obtain ⟨_U,_hUcont,_hEnvelope,_hEnvelopeReduction,_hReduction,
        hpS,qpaths,v,_G,_H,ν,μQ,hsolQ,hrawQ,hshare,hsource,_hRawLimit,_hLU,
        hUraw,hμloc,hμreg,hμrep,hνreg,_hνrep,hνsupp,hμsupp,hweak,hmass⟩ :=
        PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp
          R₁ b₁ c₁ a T hR₁ hb₁c₁ ha.le hT hcT (ψ j) (hψ j).continuous hψcompact
          hψQ (hψbounds j)
      have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
        rcases hp with ⟨hpc,_⟩ | hp2
        · exact hpc
        · have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have ht : 2*(n:ℝ)/((n:ℝ)+1) < 2 :=
            (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 (by nlinarith)
          exact ht.trans hp2
      have heqpath (k : ℕ) : qpaths k = paths k T hT := by
        obtain ⟨_hp,_hreact,w,_hw,huniq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc
          R₁ hR₁ b₁ c₁ hb₁c₁ a ha.le (ψ j) (hψ j).continuous hψcompact hψQ
          (hψbounds j) (k+1) (by omega) T hT
        have hq := huniq (qpaths k) (hsolQ k)
        have hpath := huniq (paths k T hT) (hpaths k T hT).1
        exact hq.trans hpath.symm
      have hUeq : EqOn _U (P j) Q := by
        intro z hz
        have hzΩ : z ∈ Ω₁ := ⟨hz.1,hz.2.1⟩
        have he := (finite_reduction_eq_continuation hn p hp R₁ b₁ T a hR₁ hT ha.le
          (ψ j) (hψ j).continuous hψcompact ((hψQ).trans (fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.trans hcT⟩))
          (hψbounds j) z hz).2
        exact EReal.coe_injective ((_hReduction z hz).2.symm.trans (he.trans ((hdata j).2.2.2.2.1 z hzΩ)))
      have hRawP := PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source
        (by filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioo).measurableSet] with z hz; exact hUeq hz)
        hUraw
      have hμQrepP (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) _H φ.val) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) _H φ.val z) = ∫ z : Q, φ.val z.val ∂μQ := by
        have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p _U _H φ.val =ᵐ[volume.restrict Q]
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P j) _H φ.val := by
          filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioo).measurableSet] with z hz
          simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hUeq hz]
        exact ⟨(hμrep φ).1.congr heq,(integral_congr_ae heq).symm.trans (hμrep φ).2.2⟩
      have hrestrict := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p Ω₁ Q hΩ
        ((PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioo) (fun _ hz => ⟨hz.1,hz.2.1⟩) (P j)
        ((PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (PParabolic.Capacity.Internal.Evolution.Penalty.raw_supersolution_congr_value_ae_source
          (by filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz; exact EReal.coe_injective ((hU j z hz).symm.trans ((hdata j).2.2.2.2.1 z hz)))
          (hraw j))))) (F j) (hdata j).2.2.2.2.2.2.2.1
        (μ j) (fun φ => ((hdata j).2.2.2.2.2.2.2.2.1 φ).2) μQ hμloc hμreg _H hRawP.1.coherent hμQrepP
      have hsQ : tsupport (ψ j) ⊆ Q := by
        intro z hz
        have h := hψQ hz
        exact ⟨h.1,h.2.1,h.2.2.trans hcT⟩
      let : Measure.Regular μQ := hμreg
      let : Measure.Regular (μ j) := (hdata j).2.2.2.2.2.2.1
      have hMQ : μQ univ = μQ (Subtype.val ⁻¹' tsupport (ψ j)) := by
        apply measure_congr
        filter_upwards [μQ.support_mem_ae_of_regular] with z hz
        exact propext (iff_of_true trivial (hμsupp hz))
      have hMΩ : (μ j) univ = (μ j) (Subtype.val ⁻¹' tsupport (ψ j)) := by
        apply measure_congr
        filter_upwards [(μ j).support_mem_ae_of_regular] with z hz
        exact propext (iff_of_true trivial ((hdata j).2.2.2.2.2.2.2.2.2.1 hz))
      have hQM : μQ univ = (μ j) univ := by rw [hMQ,hrestrict (tsupport (ψ j)) hsQ,← hMΩ]
      have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R₁).prod isOpen_Ioo
      have hQΩ : Q ⊆ Ω₁ := fun _ hz => ⟨hz.1,hz.2.1⟩
      have hveq (k : ℕ) : v k =ᵐ[volume.restrict Q] u j k := by
        apply ae_cylinder_eq_of_sections (PParabolic.euclideanBall R₁) b₁ T (v k) (u j k)
          (hrawQ k).1.1
          ((((hdata j).1 k).mono hQΩ).aestronglyMeasurable hQopen.measurableSet)
        filter_upwards [hshare k,(hpaths k T hT).2] with t hv hu
        exact hv.trans (by rw [heqpath k]; exact hu.symm)
      have hsourceActual (k : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
          (∫ z in Q, ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0 * φ.val z) =
            ∫ z : Q, φ.val z.val ∂(ν k) := by
        have heq : (fun z => ((k+1:ℕ):ℝ) * max (ψ j z-u j k z) 0 * φ.val z) =ᵐ[volume.restrict Q]
            (fun z => ((k+1:ℕ):ℝ) * max (ψ j z-max (v k z) 0) 0 * φ.val z) := by
          filter_upwards [hveq k,ae_restrict_mem hQopen.measurableSet] with z hz hzQ
          rw [hz, max_eq_left ((hdata j).2.1 k z (hQΩ hzQ)).1]
        exact (integral_congr_ae heq).trans (hsource k φ)
      refine ⟨v,ν,μQ,?_,hveq,hsourceActual,?_,hμloc,hμreg,?_,hweak,hmass,hQM,hrestrict⟩
      · intro k
        simpa only [heqpath k] using hshare k
      · intro k
        exact ⟨(hνreg k).1,(hνreg k).2,(hνsupp k).trans (fun _ hz => hψsupp j hz)⟩
      · exact hμsupp.trans (fun _ hz => hψsupp j hz)

end Wiener.Necessity

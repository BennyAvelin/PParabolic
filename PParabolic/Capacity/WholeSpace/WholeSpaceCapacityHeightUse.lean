/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The capacity identity on the original compact set and each ball and top
height in the whole-space setting. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_capacity_height_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∀ (L c : ℝ),
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3 ≤ L →
      t₂ < c →
      ∃ d : PParabolic.CapacityDatum n,
        d.radius = L ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧ d.compactSet = K ∧
        PParabolic.Capacity.cylinder d = PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c ∧
        PParabolic.Capacity.continuation d = PParabolic.Analysis.Comparison.continuationCylinder L b ∧
        PParabolic.Capacity.obstacle d = K.indicator (fun _ => a) ∧
        let Ω := PParabolic.Capacity.continuation d
        let Q := PParabolic.Capacity.cylinder d
        let pot : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
        let ν := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d
        let SourceSpec (μ : Measure Ω) :=
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val Ω pot G ∧
              ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val pot G φ) (volume.restrict Ω) ∧
                (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val pot G φ z) =
                  ∫ z : Ω, φ.val z.val ∂μ) ∧
            μ (Subtype.val ⁻¹' K) < ⊤
        let CylinderSpec (ρ : Measure Q) :=
          IsLocallyFiniteMeasure ρ ∧ Measure.Regular ρ ∧
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val Q pot G ∧
              ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val pot G φ) (volume.restrict Q) ∧
                (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val pot G φ z) =
                  ∫ z : Q, φ.val z.val ∂ρ)
        ∃ μ : Measure Ω, SourceSpec μ ∧
          (∀ ρ : Measure Ω, SourceSpec ρ ↔ ρ = μ) ∧
          (∀ (ρ : Measure Ω) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
            IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val Ω pot G →
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val pot G φ) (volume.restrict Ω) ∧
              (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val pot G φ z) =
                ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μ) ∧
          CylinderSpec ν ∧
          Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ) ν =
            (Measure.map (Subtype.val : Ω → PParabolic.Space n × ℝ) μ).restrict Q ∧
          ν (Subtype.val ⁻¹' K) < ⊤ ∧
          ν (Subtype.val ⁻¹' K) = μ (Subtype.val ⁻¹' K) ∧
          (ν (Subtype.val ⁻¹' K)).toReal = (μ (Subtype.val ⁻¹' K)).toReal ∧
          ∀ ρ : Measure Q, CylinderSpec ρ → ρ = ν := by
  classical
  intro L c hL htc
  have hb2 : b < t₂ + 1 := by linarith
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (t₂+1) ha.le hb2.le
  have hRL : R < L := by linarith
  have hLpos : 0 < L := hR.trans hRL
  have hbc : b < c := hbt₁.trans (ht₁t₂.trans_lt htc)
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro z hz
    obtain ⟨hx,ht⟩ := hKbox hz
    exact ⟨lt_trans hx hRL,hbt₁.trans_le ht.1,ht.2.trans_lt htc⟩
  let d : PParabolic.CapacityDatum n :=
    ⟨L,b,c,a,K,hLpos,hbc,ha,hK,hKQ⟩
  have hchar := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
    hn p.val (Or.inr p.property) d
  let H := PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p.val (Or.inr p.property) d
  let μ : Measure (PParabolic.Capacity.continuation d) := Classical.choose H
  have hsource := hchar.1
  have hsourceUnique := hchar.2.1
  have hcylinder := hchar.2.2.1
  have hmap := hchar.2.2.2.1
  have hfinite := hchar.2.2.2.2.1
  have hmass := hchar.2.2.2.2.2.1
  have hunique := hchar.2.2.2.2.2.2
  have hKΩ : K ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have hzQ := hKQ hz
    exact ⟨hzQ.1,hzQ.2.1⟩
  let f : K → PParabolic.Capacity.continuation d := fun z => ⟨z.val,hKΩ z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : Set.range f = (Subtype.val ⁻¹' K : Set (PParabolic.Capacity.continuation d)) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hKsubCompact : IsCompact (Subtype.val ⁻¹' K : Set (PParabolic.Capacity.continuation d)) := by
    rw [← hrange]
    exact @isCompact_range K (PParabolic.Capacity.continuation d) inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hK) f hf
  refine ⟨d,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,μ,?_,?_,?_,hcylinder,hmap,?_,?_,?_,hunique⟩
  · simpa only [d] using hsource
  · simpa only [d] using hsourceUnique
  · intro ρ G hρloc hρreg hG hrep
    have hfiniteρ : ρ (Subtype.val ⁻¹' K) < ⊤ := by
      let : IsLocallyFiniteMeasure ρ := hρloc
      exact hKsubCompact.measure_lt_top
    apply (hsourceUnique ρ).mp
    exact ⟨hρloc,hρreg,⟨G,hG,hrep⟩,by simpa only [d] using hfiniteρ⟩
  · simpa only [d] using hfinite
  · simpa only [d] using hmass
  · exact congrArg ENNReal.toReal (by simpa only [d] using hmass)
end Wiener.Necessity

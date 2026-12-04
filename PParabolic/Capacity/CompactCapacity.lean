/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.AdmissibleSources
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.IntrinsicScaling
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.Capacity.CompactCapacity.Core

public section
noncomputable section
open Set MeasureTheory Wiener
open scoped ENNReal
namespace Wiener.Capacity

/-- On intrinsic data this ENNReal-valued mass is the existing real-valued
capacity, embedded back into ENNReal. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compactCapacity_intrinsic_consistency {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (q : ℝ) (hq : 0 < q) :
    ENNReal.ofReal (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq) =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp
        (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq) := by
  have h := PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p hp T a ha j q hq
  dsimp only at h
  rw [h.2]
  exact ENNReal.ofReal_toReal (ne_of_lt h.1)

theorem _root_.PParabolic.Capacity.Internal.Legacy.Capacity.compact_capacity_definition_correspondence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let U := PParabolic.Capacity.continuation d
    let Q := PParabolic.Capacity.cylinder d
    let ψ := PParabolic.Capacity.obstacle d
    let PE : PParabolic.Space n × ℝ → EReal :=
      fun z => PParabolic.balayage p d.radius d.bottom ψ z
    let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
    ψ = d.compactSet.indicator (fun _ => d.height) ∧
    (∀ z : U,
      PE z.val = PParabolic.Analysis.Comparison.lowerRegularization U
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z.val) ∧
    (∀ z : U, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ z.val ≤ v z.val) ∧
    PParabolic.IsSuperparabolic p U PE ∧
    (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ, ∀ z : U,
      PE z.val ≤ v z.val) ∧
    (∀ z : Q, PParabolic.capacitaryPotential p d z = PE z.val) ∧
    (∀ z : U, (P z.val : EReal) = PE z.val) ∧
    PParabolic.IsWeakSupersolution p U P ∧
    (∀ z : U, 0 ≤ P z.val ∧ P z.val ≤ d.height) ∧
    (∃ μ : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val)
            (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet}) ∧
    (let H := PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d
    let SourceSpec (μ : Measure U) :=
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ)
              (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
              ∫ z : U, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤
    let CylinderSpec (ν : Measure Q) :=
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ)
              (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) =
              ∫ z : Q, φ.val z.val ∂ν)
    let μ : Measure U := Classical.choose H
    let ν : Measure Q :=
      PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d
    SourceSpec μ ∧
      (∀ ρ : Measure U, SourceSpec ρ ↔ ρ = μ) ∧
      CylinderSpec ν ∧
      Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ) ν =
        (Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ).restrict Q ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d = ν (Subtype.val ⁻¹' d.compactSet) ∧
      ν (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      ν (Subtype.val ⁻¹' d.compactSet) = μ (Subtype.val ⁻¹' d.compactSet) ∧
      ∀ ρ : Measure Q, CylinderSpec ρ → ρ = ν) ∧
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω₁ := PParabolic.Capacity.continuation d₁
    let KΩ₁ : Set Ω₁ := Subtype.val ⁻¹' d.compactSet
    let P₁ : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
    ∃ μ₁ : Measure Ω₁,
      IsLocallyFiniteMeasure μ₁ ∧ Measure.Regular μ₁ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω₁ P₁ G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω₁,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₁ G φ.val)
            (volume.restrict Ω₁) ∧
          (∫ z in Ω₁, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P₁ G φ.val z) =
            ∫ z : Ω₁, φ.val z.val ∂μ₁) ∧
      μ₁ ∈ PParabolic.Capacity.admissibleSources p d₁ ∧
      μ₁ KΩ₁ = sSup {m : ℝ≥0∞ | ∃ ν ∈ PParabolic.Capacity.admissibleSources p d₁, m = ν KΩ₁} := by
  classical
  dsimp only
  have hprops := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  dsimp only at hprops
  rcases hprops with ⟨hweak, hbounds, ⟨μ, hμloc, hμreg, ⟨G, hG, hμrep⟩, hsupp⟩,
    _htrace, _hstrip, _hoff, _hlateral⟩
  have hredBounds (z : PParabolic.Capacity.continuation d) :
      0 ≤ PParabolic.Capacity.reducedContinuation p d z ∧
        PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
  have hredCoe (z : PParabolic.Capacity.continuation d) :
      ((PParabolic.Capacity.reducedContinuation p d z).toReal : EReal) = PParabolic.Capacity.reducedContinuation p d z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hredBounds z).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hredBounds z).1)
  have hU : IsOpen (PParabolic.Capacity.continuation d) :=
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  refine ⟨rfl, ?_, ?_, (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d).1, ?_, ?_, ?_,
    hweak, ?_, ⟨μ, hμloc, hμreg, ⟨G, hG, hμrep⟩, hsupp⟩, ?_, ?_⟩
  · intro z
    rfl
  · intro z v hv
    exact iInf_le (fun w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
      (PParabolic.Capacity.obstacle d) => w.val z.val) ⟨v, hv⟩
  · intro v hv z
    change PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Capacity.continuation d)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)) z.val ≤ v z.val
    exact ((PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope (PParabolic.Capacity.continuation d) hU
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d))).2.1 z.val z.property).trans
      (iInf_le (fun w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) =>
        w.val z.val) ⟨v, hv⟩)
  · intro z
    rfl
  · intro z
    simpa only [PParabolic.Capacity.reducedContinuation] using hredCoe z
  · intro z
    exact hbounds z.val z.property
  · have hchar := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
      hn p hp d
    dsimp only at hchar ⊢
    rcases hchar with ⟨hsource, hsourceUnique, hcylinder, hmap, hfinite, hmass, hunique⟩
    exact ⟨hsource, hsourceUnique, hcylinder, hmap, rfl, hfinite, hmass, hunique⟩
  · have hunit := PParabolic.Capacity.Internal.Capacity.compactPotential_unit_capacity_source hn p hp d
    dsimp only at hunit
    rcases hunit with ⟨μ₁, hμloc, hμreg, hμrep, _hsupport, hAdmissible,
      _hupper, hMass⟩
    exact ⟨μ₁, hμloc, hμreg, hμrep, hAdmissible, hMass⟩

end Wiener.Capacity

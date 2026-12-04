/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.AdmissibleSources
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Capacity.HeightFiniteCapacityIdentity
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section

namespace Wiener.Capacity

open Set MeasureTheory Filter Wiener LocalEnergy.Weak
open scoped ENNReal Topology

/-- Source-data monotonicity for fixed compact `K` and cylinder `Q`, with the
height parameter varied. At height one this is definitionally the public
capacity carrier. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.ext_height_monotonicity_actual_capacity_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) (d : PParabolic.CapacityDatum n)
    (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₁ ≤ a₂) :
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω := PParabolic.Capacity.continuation d₁
    let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
    let A : ℝ → Set (Measure Ω) := fun h =>
      {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
        ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          (∀ z : Ω, 0 ≤ u z.val ∧ u z.val ≤ h) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d₁) u ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d₁) u G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d₁),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d₁)) ∧
            Integrable (fun z : Ω => φ.val z.val) ν ∧
            (∫ z in PParabolic.Capacity.continuation d₁, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂ν) ∧
          Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)) 2
            (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
          (∀ T : ℝ, ∀ _hbt : d.bottom < T,
            ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
                ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
                  fun x => u (x,t))}
    let dA₁ : PParabolic.CapacityDatum n := { d with height := a₁, height_pos := ha₁ }
    let dA₂ : PParabolic.CapacityDatum n := { d with height := a₂, height_pos := ha₂ }
    let M₁ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dA₁)
      (Subtype.val ⁻¹' d.compactSet)
    let M₂ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dA₂)
      (Subtype.val ⁻¹' d.compactSet)
    A 1 = PParabolic.Capacity.admissibleSources p d₁ ∧
    A a₁ ⊆ A a₂ ∧
    sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₁, m = ν KΩ} ≤
      sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₂, m = ν KΩ} ∧
    M₁ ≤ M₂ ∧ M₁.toReal ≤ M₂.toReal ∧
    (d.compactSet = ∅ →
      (∀ h : ℝ, ∀ ν ∈ A h, ν = 0 ∧ ν KΩ = 0) ∧
      sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₁, m = ν KΩ} = 0 ∧ M₁ = 0 ∧ M₂ = 0 ∧ M₁.toReal = 0 ∧ M₂.toReal = 0) := by
  dsimp only
  let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
  let Ω := PParabolic.Capacity.continuation d₁
  let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
  let A : ℝ → Set (Measure Ω) := fun h =>
    {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ z : Ω, 0 ≤ u z.val ∧ u z.val ≤ h) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d₁) u ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d₁) u G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d₁),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d₁)) ∧
          Integrable (fun z : Ω => φ.val z.val) ν ∧
          (∫ z in PParabolic.Capacity.continuation d₁, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
            ∫ z : Ω, φ.val z.val ∂ν) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
        (∀ T : ℝ, ∀ _hbt : d.bottom < T,
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
                fun x => u (x,t))}
  have hunit : A 1 = PParabolic.Capacity.admissibleSources p d₁ := by
    rfl
  have hsubset : A a₁ ⊆ A a₂ := by
    intro ν hν
    rcases hν with ⟨hνloc,hνreg,hνsupp,u,G,hbound,hlocal,hG,hsource,hinit,htrace⟩
    refine ⟨hνloc,hνreg,hνsupp,u,G,?_,hlocal,hG,hsource,hinit,htrace⟩
    intro z
    rcases hbound z with ⟨hpos,hupper⟩
    exact ⟨hpos,hupper.trans ha⟩
  have hsup :
      sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₁, m = ν KΩ} ≤
        sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₂, m = ν KΩ} := by
    apply sSup_le
    rintro m ⟨ν,hν,rfl⟩
    exact le_sSup ⟨ν,hsubset hν,rfl⟩
  let dA₁ : PParabolic.CapacityDatum n := { d with height := a₁, height_pos := ha₁ }
  let dA₂ : PParabolic.CapacityDatum n := { d with height := a₂, height_pos := ha₂ }
  let M₁ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dA₁)
    (Subtype.val ⁻¹' d.compactSet)
  let M₂ := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dA₂)
    (Subtype.val ⁻¹' d.compactSet)
  have hid₁ : M₁ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₁, m = ν KΩ} := by
    have h := PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_mass_source hn p hp dA₁
    exact h
  have hid₂ : M₂ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₂, m = ν KΩ} := by
    have h := PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_mass_source hn p hp dA₂
    exact h
  have hcap : M₁ ≤ M₂ := by rw [hid₁, hid₂]; exact hsup
  have hfinite₂ : M₂ < ⊤ := by
    have h := (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp dA₂).2.2.2.2.1
    simpa only [M₂, dA₂] using h
  have hreal : M₁.toReal ≤ M₂.toReal := ENNReal.toReal_mono hfinite₂.ne hcap
  refine ⟨hunit,hsubset,hsup,hcap,hreal,?_⟩
  intro hK
  have hKΩ : KΩ = ∅ := by
    ext z
    simp [KΩ,hK]
  have hmasszero : ∀ h : ℝ, ∀ ν ∈ A h, ν = 0 ∧ ν KΩ = 0 := by
    intro h ν hν
    have hsupport_subset : ν.support ⊆ ∅ := by
      intro z hz
      have hzK : (z.val : PParabolic.Space n × ℝ) ∈ d.compactSet := hν.2.2.1 hz
      simp [hK] at hzK
    have hsupport : ν.support = ∅ :=
      Set.Subset.antisymm hsupport_subset (Set.empty_subset ν.support)
    have hzero : ν = 0 := MeasureTheory.Measure.support_eq_empty_iff.mp hsupport
    exact ⟨hzero, by simp [hKΩ]⟩
  have hs0 : sSup {m : ℝ≥0∞ | ∃ ν ∈ A a₁, m = ν KΩ} = 0 := by
    apply le_antisymm
    · apply sSup_le
      rintro m ⟨ν,hν,rfl⟩
      simp [(hmasszero a₁ ν hν).2]
    · exact bot_le
  have hM₁zero : M₁ = 0 := by simp [M₁,dA₁,hK]
  have hM₂zero : M₂ = 0 := by simp [M₂,dA₂,hK]
  exact ⟨hmasszero,hs0,hM₁zero,hM₂zero,by simpa using congrArg ENNReal.toReal hM₁zero,
    by simpa using congrArg ENNReal.toReal hM₂zero⟩

end Wiener.Capacity

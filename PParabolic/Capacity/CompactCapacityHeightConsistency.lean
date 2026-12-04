/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.HeightCapacitySourceIdentity
public import PParabolic.Capacity.HeightFiniteCapacityIdentity
public import PParabolic.Capacity.HeightRealCapacityIdentity
public import PParabolic.Capacity.HeightFiniteCapacityScaling
public import PParabolic.Capacity.HeightMonotonicityNode
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
namespace Wiener.Capacity
open Set MeasureTheory Filter Wiener LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

theorem _root_.PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let Ω := PParabolic.Capacity.continuation d
    let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let A : Set (Measure Ω) :=
      {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
        ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          (∀ z : PParabolic.Capacity.continuation d, 0 ≤ u z.val ∧ u z.val ≤ d.height) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) u ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) u G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            Integrable (fun z : PParabolic.Capacity.continuation d => φ.val z.val) ν ∧
            (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂ν) ∧
          (Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)) 2
              (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0)) ∧
          (∀ T : ℝ, ∀ _hbt : d.bottom < T,
            ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
                ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
                  fun x => u (x,t))}
    ∃ μ : Measure Ω,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      μ ∈ A ∧
      (∀ ν ∈ A, ν KΩ ≤ μ KΩ) ∧
      μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} ∧
      μ = Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d) ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d =
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet) ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal =
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
          (Subtype.val ⁻¹' d.compactSet)).toReal ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d = μ KΩ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal =
        (sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ}).toReal ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal =
        sSup {m : ℝ | ∃ ν ∈ A, m = (ν KΩ).toReal} ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d < ⊤ ∧
      ENNReal.ofReal (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d := by
  classical
  have h := PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source hn p hp d
  have hf := PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_mass_source hn p hp d
  have hr := PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_real_sup_source hn p hp d
  have hc := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  dsimp only at h hf hr hc ⊢
  rcases h with ⟨μ, hloc, hreg, hrep, hsupp, hmem, hupper, hsup⟩
  have hfin := hc.2.2.2.2.1
  have hμfin : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
    rw [hsup, ← hf]
    exact hfin
  have hμeq := (hc.2.1 μ).1 ⟨hloc, hreg, hrep, hμfin⟩
  exact ⟨μ, hloc, hreg, hrep, hsupp, hmem, hupper, hsup, hμeq,
    rfl, rfl, hf.trans hsup.symm, hf, congrArg ENNReal.toReal hf, hr, hfin,
    ENNReal.ofReal_toReal hfin.ne⟩

/-- Monotonicity at fixed compact set and reference cylinder, in both carriers. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compactCapacity_height_monotonicity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha : a₁ ≤ a₂) :
    let dA₁ : PParabolic.CapacityDatum n := { d with height := a₁, height_pos := ha₁ }
    let dA₂ : PParabolic.CapacityDatum n := { d with height := a₂, height_pos := ha₂ }
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂ ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂).toReal ∧
    (d.compactSet = ∅ →
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁ = 0 ∧ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂ = 0 ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₁).toReal = 0 ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA₂).toReal = 0) := by
  have h := PParabolic.Capacity.Internal.Capacity.ext_height_monotonicity_actual_capacity_source hn p hp d a₁ a₂ ha₁ ha₂ ha
  dsimp only at h ⊢
  rcases h with ⟨_, _, _, hmono, hreal, hempty⟩
  refine ⟨hmono, hreal, ?_⟩
  intro hK
  rcases hempty hK with ⟨_, _, hz₁, hz₂, hr₁, hr₂⟩
  exact ⟨hz₁, hz₂, hr₁, hr₂⟩

/-- Empty compact sets have zero capacity at every positive height. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compactCapacity_empty {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (hK : d.compactSet = ∅) :
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d = 0 ∧ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal = 0 := by
  simp [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity, hK]

/-- Height scaling of the actual capacity on the source transformed cylinder. -/
private theorem compactCapacity_height_scaling {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let a := d.height
    let S := PParabolic.Equation.LocalEnergy.Scaling.heightMap (n := n) p a d.bottom
    (∀ z : PParabolic.Space n × ℝ, S z = (z.1, a ^ (p.val - 2) * (z.2 - d.bottom))) ∧
    ∃ d₁ : PParabolic.CapacityDatum n,
      d₁.radius = d.radius ∧ d₁.bottom = 0 ∧
      d₁.top = a ^ (p.val - 2) * (d.top - d.bottom) ∧ d₁.height = 1 ∧
      d₁.compactSet = S '' d.compactSet ∧ PParabolic.Capacity.cylinder d₁ = S '' PParabolic.Capacity.cylinder d ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d = ENNReal.ofReal a * PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal = a * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d₁).toReal := by
  have h := PParabolic.parabolicCapacity_height_scaling hn p hp d d.height d.height_pos
  dsimp only at h ⊢
  exact ⟨fun _ => rfl, h⟩

end Wiener.Capacity

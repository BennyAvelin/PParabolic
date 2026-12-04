/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.AdmissibleSources
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Capacity.HeightCapacitySourceIdentity
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
namespace Wiener.Capacity
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

theorem _root_.PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_mass_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let Ω := PParabolic.Capacity.continuation d
    let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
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
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) =
      sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} := by
  classical
  dsimp only
  let Ω := PParabolic.Capacity.continuation d
  let KΩ : Set Ω := Subtype.val ⁻¹' d.compactSet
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
  obtain ⟨μ, hμloc, hμreg, hμrep, _hsupport, _hmem, _hupper, hμsup⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source hn p hp d
  have hμsup' : μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} := by
    exact hμsup
  have hKsub : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1, hzQ.2.1⟩
  have hKcompact : IsCompact KΩ := by
    apply (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' d.isCompact
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKsub
  let : IsLocallyFiniteMeasure μ := hμloc
  have hμfin : μ KΩ < ⊤ := hKcompact.measure_lt_top
  let H := PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d
  let μ₀ : Measure Ω := Classical.choose H
  have hchar := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  dsimp only at hchar
  rcases hchar with ⟨_hsrc, huniq, _hcyl, _hmap, _hfin, hlink, _huniqCyl⟩
  have hμeq : μ = μ₀ := by
    apply (huniq μ).mp
    exact ⟨hμloc,hμreg,hμrep,hμfin⟩
  calc
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet) = μ₀ KΩ := hlink
    _ = μ KΩ := congrArg (fun ρ : Measure Ω => ρ KΩ) hμeq.symm
    _ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} := hμsup'

end Wiener.Capacity

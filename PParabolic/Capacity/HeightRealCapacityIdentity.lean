/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.AdmissibleSources
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Capacity.HeightCapacitySourceIdentity
import PParabolic.Capacity.HeightFiniteCapacityIdentity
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

theorem _root_.PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_real_sup_source {n : ℕ} (hn : 2 ≤ n)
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
    ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet)).toReal =
      sSup {m : ℝ | ∃ ν ∈ A, m = (ν KΩ).toReal} := by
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
  let M := (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
    (Subtype.val ⁻¹' d.compactSet)
  obtain ⟨μ, _hμloc, _hμreg, _hμrep, _hsupport, hμmem, hμupper, hμsup⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source hn p hp d
  have hμmem' : μ ∈ A := hμmem
  have hμupper' : ∀ ν ∈ A, ν KΩ ≤ μ KΩ := hμupper
  have hμsup' : μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} := hμsup
  have hM : M = μ KΩ := by
    exact (PParabolic.Capacity.Internal.Capacity.compactPotential_height_finite_mass_source hn p hp d).trans hμsup'.symm
  have hMfin : M < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d).2.2.2.2.1
  have hμfin : μ KΩ ≠ ⊤ := by rw [← hM]; exact hMfin.ne
  let B : Set ℝ := {m | ∃ ν ∈ A, m = (ν KΩ).toReal}
  have hBne : B.Nonempty := ⟨(μ KΩ).toReal, μ, hμmem', rfl⟩
  have hBupper : BddAbove B := by
    refine ⟨(μ KΩ).toReal, ?_⟩
    rintro r ⟨ν,hν,rfl⟩
    exact ENNReal.toReal_mono hμfin (hμupper' ν hν)
  have hBmax : sSup B = (μ KΩ).toReal := by
    apply le_antisymm
    · apply csSup_le hBne
      rintro r ⟨ν,hν,rfl⟩
      exact ENNReal.toReal_mono hμfin (hμupper' ν hν)
    · exact le_csSup hBupper ⟨μ,hμmem',rfl⟩
  change M.toReal = sSup B
  rw [hM, hBmax]

end Wiener.Capacity

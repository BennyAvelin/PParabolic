/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.AdmissibleSources
import PParabolic.Capacity.Capacity.CompactPotentialCanonicalHeight
import PParabolic.Perron.Capacity.BoundedMeasureCanonicalHeight
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Supersolutions.RieszMeasure.SourceSupport
import PParabolic.Equation.Weak.TraceFilter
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

theorem _root_.PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source {n : ℕ} (hn : 2 ≤ n)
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
      μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ A, m = ν KΩ} := by
  classical
  dsimp only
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
  let C : Set (Measure Ω) := {ν : Measure Ω |
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        (∀ z : Ω, 0 ≤ v z.val ∧ v z.val ≤ d.height) ∧
        PParabolic.IsWeakSupersolution p Ω v ∧
        (∀ z : Ω, PParabolic.essLiminf Ω v z = (v z.val : EReal)) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) = ∫ z : Ω, φ.val z.val ∂ν}
  have hmass := PParabolic.Capacity.Internal.Capacity.compactPotential_canonical_source_mass_identity_height hn p hp d
  change ∃ μ : Measure Ω, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
    (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
    μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧ μ ∈ C ∧
    (∀ ν ∈ C, ν KΩ ≤ μ KΩ) ∧
    μ KΩ = sSup {m : ℝ≥0∞ | ∃ ν ∈ C, m = ν KΩ} at hmass
  obtain ⟨μ,hμloc,hμreg,⟨G,hG,hμrep⟩,hμsupport,_hμA,hupper,_hsup⟩ := hmass
  have hProps := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  rcases hProps with ⟨hPweak,hPbounds,_hμP,hPtrace,hPstrip,_hPoff,_hPlateral⟩
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨ε,hε,hzero⟩ := hPstrip
  have hnear : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top,
      t ∈ Ioo d.bottom (d.bottom + ε) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin d.bottom d.top)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_add_of_pos_right d.bottom hε))]
      with t ht hte
    exact ⟨ht.1,hte⟩
  have hinitial : Tendsto (fun t : ℝ => eLpNorm (fun x => P (x,t)) 2
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hnear] with t ht
    have he : (fun x => P (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx
      exact hzero x hx t ht
    rw [eLpNorm_congr_ae he]
    change 0 = eLpNorm (0 : PParabolic.Space n → ℝ) 2 _
    simp
  have hμad : μ ∈ A := by
    let : IsLocallyFiniteMeasure μ := hμloc
    refine ⟨hμloc,hμreg,hμsupport,P,G,?_,hPweak.1,hG,?_,hinitial,hPtrace⟩
    · intro z
      exact hPbounds z.val z.property
    · intro φ
      exact ⟨(hμrep φ).1, PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ,
        (hμrep φ).2⟩
  have hsub : ∀ ν ∈ A, ν ∈ C := by
    intro ν hν
    rcases hν with ⟨hνloc,hνreg,hνsupport,u,H,hbound,hlocal,hH,hsource,_hinit,_htrace⟩
    have hboundAE : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ u z ∧ u z ≤ d.height := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact hbound ⟨z,hz⟩
    obtain ⟨v,_huv,hvbound,hvweak,hvcanon,hHv,hvsource⟩ :=
      PParabolic.Perron.Internal.Capacity.bounded_measure_source_real_canonical_height hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos.le
        u ν hνloc hνreg hlocal H hH hsource hboundAE
    refine ⟨hνloc,hνreg,hνsupport,v,?_,hvweak,hvcanon,H,hHv,?_⟩
    · intro z
      exact hvbound z.val z.property
    · intro φ
      exact ⟨(hvsource φ).1,(hvsource φ).2.2⟩
  have hupper' : ∀ ν ∈ A, ν KΩ ≤ μ KΩ := by
    intro ν hν
    exact hupper ν (hsub ν hν)
  refine ⟨μ,hμloc,hμreg,⟨G,hG,hμrep⟩,hμsupport,hμad,hupper',?_⟩
  apply le_antisymm
  · exact le_sSup ⟨μ,hμad,rfl⟩
  · apply sSup_le
    rintro m ⟨ν,hν,rfl⟩
    exact hupper' ν hν

end Wiener.Capacity

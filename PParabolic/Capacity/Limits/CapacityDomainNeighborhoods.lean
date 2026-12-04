/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CapacityDomainCompactApproximationUse
public import PParabolic.Capacity.CompactCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter MeasureTheory Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Smooth outer obstacles and their compact neighborhoods have the
finite-reference capacity limit on the original compact data. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactCapacity_neighborhood_obstacles_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, IsCompact (Kj j)) ∧
      (∀ j, d.compactSet ⊆ interior (Kj j)) ∧
      Antitone Kj ∧ (⋂ j, Kj j) = d.compactSet ∧
      (∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j)) ∧
      (∀ j, tsupport (ψ j) ⊆ Kj j) ∧
      (∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧
      (∀ j, ∃ V, IsOpen V ∧ d.compactSet ⊆ V ∧ ∀ z ∈ V, ψ j z = d.height) ∧
      (∀ j z, ψ (j+1) z ≤ ψ j z) ∧
      (∀ O, IsOpen O → d.compactSet ⊆ O → ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ O) ∧
      (∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (ν : ℕ → Measure (PParabolic.Capacity.continuation d)),
        (∀ j z, z ∈ PParabolic.Capacity.continuation d →
          PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
          (U j) (G j)) ∧
        (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          Integrable (fun z : PParabolic.Capacity.continuation d => φ.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
            ∂volume.restrict (PParabolic.Capacity.continuation d)) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂ν j) ∧
        Tendsto (fun j => (ν j) Set.univ) atTop
          (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d))) ∧
      ∀ (hKj : ∀ j, IsCompact (Kj j)) (hKjQ : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d),
      let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
        { d with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j }
      Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d)) ∧
      Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) := by
  obtain ⟨Kj, ψ, hcompact, hnear, hanti, hinter, hsub, hsmooth, hsupp,
    hb, hnearψ, _hpen, hψdec, hevent, _houter⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_capacity_domain_compact_approximation_use_site_source hn p hp
      d.radius d.radius d.bottom d.top d.bottom d.top d.height
      d.radius_pos d.radius_pos d.bottom_lt_top d.bottom_lt_top d.height_pos
      Subset.rfl d.compactSet d.isCompact d.subset
  refine ⟨Kj, ψ, hcompact, hnear, hanti, hinter, hsub, hsmooth, hsupp,
    hb, hnearψ, hψdec, hevent, ?_, ?_⟩
  · obtain ⟨U,G,_H,ν,_μ,hP,_hmono,_hlim,_hae,hraw,hrep,_hsupp,
      _hweak,_hμloc,_hμreg,_hμrep,_hμsupp,hmass,hμcap⟩ := _houter
    refine ⟨U,G,ν,hP,hraw,hrep, ?_⟩
    change Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp _) (Subtype.val ⁻¹' d.compactSet)))
    rw [← hμcap]
    exact hmass
  intro hKj hKjQ
  have h := PParabolic.Capacity.Internal.Capacity.compact_capacity_decreasing_mass_limit_source hn p hp d Kj hKj hKjQ hanti hinter
  exact ⟨h.2.2.1, h.2.2.2⟩

end Wiener.Necessity

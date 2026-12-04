/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityMeasureParagraph
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
namespace Wiener.Capacity
open Set MeasureTheory Filter Wiener Wiener.Comparison
open scoped Topology ENNReal

/-- Continuity of the capacitary Riesz masses on decreasing compact sets. -/
theorem _root_.PParabolic.tendsto_parabolicCapacity_antitone {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S) (hdec : Antitone Kj) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let K := ⋂ j, Kj j
    let Pj : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (PParabolic.balayage p R b ((Kj j).indicator (fun _ => a)) z).toReal
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p R b (K.indicator (fun _ => a)) z).toReal
    ∃ (T : ℝ) (hT : b < T) (hSQ : S ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
    let dS : PParabolic.CapacityDatum n := ⟨R,b,T,a,S,hR,hT,ha,hS,hSQ⟩
    let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
      { dS with compactSet := Kj j, isCompact := hKj j, subset := (hKjS j).trans hSQ }
    let dK : PParabolic.CapacityDatum n := { dS with
      compactSet := K
      isCompact := (hKj 0).of_isClosed_subset (isClosed_iInter (fun j => (hKj j).isClosed))
        (iInter_subset Kj 0)
      subset := (iInter_subset Kj 0).trans ((hKjS 0).trans hSQ) }
    ∃ (μ : Measure Ω) (ν : ℕ → Measure Ω),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (Pj j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Pj j) G φ z) = ∫ z : Ω, φ.val z.val ∂ν j)) ∧
      (∀ j, (ν j) Set.univ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) ∧
      μ Set.univ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK ∧
      (∀ j, (ν j) Set.univ < ⊤) ∧ μ Set.univ < ⊤ ∧
      Antitone (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) ∧
      Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK)) := by
  have h := PParabolic.Capacity.Internal.Capacity.compact_continuity_measure_paragraph hn p hp R b a hR ha Kj hKj S hS hSΩ hKjS hdec
  obtain ⟨_hae,T,hT,hSQ,μ,ν,_χ,_hχ,_hweak,hμloc,hμreg,hμrep,_hμsupp,hνdata,
    _htest,_hνχ,_hμχ,_hνreal,_hμreal,_htestχ,_hmasslim,hνfin,hμfin,
    hνcap,_hμmass,hμcap,hmono,hlim,_hweaklim⟩ := h
  refine ⟨T,hT,hSQ,μ,ν,hμloc,hμreg,hμrep,?_,?_,hμcap,hνfin,hμfin,hmono,hlim⟩
  · intro j
    exact ⟨(hνdata j).1,(hνdata j).2.1,(hνdata j).2.2.1⟩
  · intro j
    exact (hνcap j).1.trans (hνcap j).2
end Wiener.Capacity

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.HeightCapacitySourceIdentity
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener
open Wiener.Capacity Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

namespace Wiener.Necessity

/-- The capacity input at the decreasing compact-potential site. -/
private theorem compact_continuity_capacity_aux {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (Kj : ℕ → Set (PParabolic.Space n × ℝ))
    (hKj : ∀ j, IsCompact (Kj j)) (hKjS : ∀ j, Kj j ⊆ d.compactSet)
    (hdec : Antitone Kj) :
    let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
      { d with compactSet := Kj j, isCompact := hKj j, subset := (hKjS j).trans d.subset }
    let K := ⋂ j, Kj j
    let dK : PParabolic.CapacityDatum n :=
      { d with
        compactSet := K
        isCompact := (hKj 0).of_isClosed_subset
          (isClosed_iInter (fun j => (hKj j).isClosed)) (iInter_subset Kj 0)
        subset := (iInter_subset Kj 0).trans ((hKjS 0).trans d.subset) }
    let Ω := PParabolic.Capacity.continuation d
    (∀ i j, i ≤ j → PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj i)) ∧
    (∀ j, ∃ μ : Measure Ω,
      PParabolic.IsWeakSupersolution p Ω
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) ∧
      (∀ z ∈ Ω, 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal ≤ d.height) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) G φ.val)
            (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ Kj j} ∧
      μ Set.univ = μ (Subtype.val ⁻¹' Kj j) ∧
      μ (Subtype.val ⁻¹' Kj j) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) ∧
    (∃ μ : Measure Ω,
      PParabolic.IsWeakSupersolution p Ω
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) ∧
      (∀ z ∈ Ω, 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal ≤ d.height) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) G φ.val)
            (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ K} ∧
      μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
      μ (Subtype.val ⁻¹' K) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK) := by
  classical
  dsimp only
  let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
    { d with compactSet := Kj j, isCompact := hKj j, subset := (hKjS j).trans d.subset }
  let K := ⋂ j, Kj j
  let dK : PParabolic.CapacityDatum n :=
    { d with
      compactSet := K
      isCompact := (hKj 0).of_isClosed_subset
        (isClosed_iInter (fun j => (hKj j).isClosed)) (iInter_subset Kj 0)
      subset := (iInter_subset Kj 0).trans ((hKjS 0).trans d.subset) }
  let Ω := PParabolic.Capacity.continuation d
  have hsource (e : PParabolic.CapacityDatum n) :
      ∃ μ : Measure (PParabolic.Capacity.continuation e),
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation e)
          (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) ∧
        (∀ z ∈ PParabolic.Capacity.continuation e,
          0 ≤ (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal ∧
          (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal ≤ e.height) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation e)
            (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation e),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation e)) ∧
            (∫ z in PParabolic.Capacity.continuation e, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) z).toReal) G φ.val z) =
                ∫ z : PParabolic.Capacity.continuation e, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : PParabolic.Capacity.continuation e | z.val ∈ e.compactSet} ∧
        μ Set.univ = μ (Subtype.val ⁻¹' e.compactSet) ∧
        μ (Subtype.val ⁻¹' e.compactSet) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp e := by
    obtain ⟨μ, hloc, hreg, hrep, hsupp, _had, _hupper, _hsup⟩ :=
      PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source hn p hp e
    have hprops := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp e
    have hcap := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp e μ hloc hreg hrep
    let : Measure.Regular μ := hreg
    have hae : ∀ᵐ z ∂μ, z.val ∈ e.compactSet := by
      filter_upwards [μ.support_mem_ae_of_regular] with z hz
      exact hsupp hz
    have hmass : μ (Subtype.val ⁻¹' e.compactSet) = μ Set.univ := by
      apply measure_congr
      filter_upwards [hae] with z hz
      exact propext (iff_of_true hz (Set.mem_univ z))
    exact ⟨μ, hprops.1, hprops.2.1, hloc, hreg, hrep, hsupp, hmass.symm, hcap.symm⟩
  have hmono (A B : Set (PParabolic.Space n × ℝ)) (hA : IsCompact A) (hB : IsCompact B)
      (hAQ : A ⊆ PParabolic.Capacity.cylinder d) (hBQ : B ⊆ PParabolic.Capacity.cylinder d) (hAB : A ⊆ B) :
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp { d with compactSet := A, isCompact := hA, subset := hAQ } ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp { d with compactSet := B, isCompact := hB, subset := hBQ } := by
    let dA : PParabolic.CapacityDatum n := { d with compactSet := A, isCompact := hA, subset := hAQ }
    let dB : PParabolic.CapacityDatum n := { d with compactSet := B, isCompact := hB, subset := hBQ }
    obtain ⟨μA, hAloc, hAreg, hArep, hAsupp, hAad, _hAupper, _hAsup⟩ :=
      PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source hn p hp dA
    obtain ⟨μB, hBloc, hBreg, hBrep, _hBsupp, _hBad, hBupper, _hBsup⟩ :=
      PParabolic.Capacity.Internal.Capacity.compactPotential_height_capacity_source hn p hp dB
    have hAadB : μA ∈ {ν | IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ {z : PParabolic.Capacity.continuation dB | z.val ∈ dB.compactSet} ∧
        ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          (∀ z : PParabolic.Capacity.continuation dB, 0 ≤ u z.val ∧ u z.val ≤ dB.height) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation dB) u ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation dB) u G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation dB),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (PParabolic.Capacity.continuation dB)) ∧
            Integrable (fun z : PParabolic.Capacity.continuation dB => φ.val z.val) ν ∧
            (∫ z in PParabolic.Capacity.continuation dB, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation dB, φ.val z.val ∂ν) ∧
          Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)) 2
            (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall dB.radius)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter dB.bottom dB.top) (𝓝 0) ∧
          (∀ T : ℝ, ∀ _hbt : dB.bottom < T,
            ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall dB.radius),
              MemLp w p.q (volume.restrict (Ioo dB.bottom T)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo dB.bottom T),
                ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall dB.radius)]
                  fun x => u (x,t))} := by
      rcases hAad with ⟨hloc, hreg, hsupp, u, G, hbound, hlocal, hG, hrepr, hinit, htrace⟩
      refine ⟨hloc, hreg, ?_, u, G, hbound, hlocal, hG, hrepr, hinit, htrace⟩
      intro z hz
      exact hAB (hsupp hz)
    have hupper := hBupper μA hAadB
    let : Measure.Regular μA := hAreg
    have hae : ∀ᵐ z ∂μA, z.val ∈ A := by
      filter_upwards [μA.support_mem_ae_of_regular] with z hz
      exact hAsupp hz
    have hmass : μA (Subtype.val ⁻¹' A) = μA (Subtype.val ⁻¹' B) := by
      apply measure_congr
      filter_upwards [hae] with z hz
      exact propext (iff_of_true hz (hAB hz))
    have hcapA := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp dA μA hAloc hAreg hArep
    have hcapB := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source hn p hp dB μB hBloc hBreg hBrep
    change PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dB
    calc
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dA = μA (Subtype.val ⁻¹' A) := hcapA
      _ = μA (Subtype.val ⁻¹' B) := hmass
      _ ≤ μB (Subtype.val ⁻¹' B) := hupper
      _ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dB := hcapB.symm
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hmono (Kj j) (Kj i) (hKj j) (hKj i)
      ((hKjS j).trans d.subset) ((hKjS i).trans d.subset) (hdec hij)
  · intro j
    exact hsource (dj j)
  · exact hsource dK


/-- The capacity input for the original compact support and decreasing sets. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_continuity_capacity_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hKjS : ∀ j, Kj j ⊆ S) (hdec : Antitone Kj) :
    (∃ T : ℝ, b < T ∧ S ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ∧
    ∀ (T : ℝ) (hT : b < T)
      (hSQ : S ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
    let d : PParabolic.CapacityDatum n :=
      { radius := R, bottom := b, top := T, height := a, compactSet := S,
        radius_pos := hR, bottom_lt_top := hT, height_pos := ha,
        isCompact := hS, subset := hSQ }
    let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
      { d with compactSet := Kj j, isCompact := hKj j, subset := (hKjS j).trans d.subset }
    let K := ⋂ j, Kj j
    let dK : PParabolic.CapacityDatum n :=
      { d with
        compactSet := K
        isCompact := (hKj 0).of_isClosed_subset
          (isClosed_iInter (fun j => (hKj j).isClosed)) (iInter_subset Kj 0)
        subset := (iInter_subset Kj 0).trans ((hKjS 0).trans d.subset) }
    let Ω := PParabolic.Capacity.continuation d
    (∀ i j, i ≤ j → PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj i)) ∧
    (∀ j, ∃ μ : Measure Ω,
      PParabolic.IsWeakSupersolution p Ω
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) ∧
      (∀ z ∈ Ω, 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal ≤ d.height) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) G φ.val)
            (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle (dj j)) z).toReal) G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ Kj j} ∧
      μ Set.univ = μ (Subtype.val ⁻¹' Kj j) ∧
      μ (Subtype.val ⁻¹' Kj j) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp (dj j)) ∧
    (∃ μ : Measure Ω,
      PParabolic.IsWeakSupersolution p Ω
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) ∧
      (∀ z ∈ Ω, 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal ≤ d.height) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) G φ.val)
            (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dK) z).toReal) G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ K} ∧
      μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
      μ (Subtype.val ⁻¹' K) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dK) := by
  classical
  constructor
  · obtain ⟨M, hM⟩ := (hS.image continuous_snd).bddAbove
    refine ⟨max b M + 1, by linarith [le_max_left b M], ?_⟩
    intro z hz
    have hzΩ := hSΩ hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hzΩ
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 ∧ z.2 < max b M + 1
    have hzM : z.2 ≤ M := hM ⟨z, hz, rfl⟩
    exact ⟨hzΩ.1, hzΩ.2, by linarith [le_max_right b M]⟩
  · intro T hT hSQ
    exact Wiener.Necessity.compact_continuity_capacity_aux hn p hp
      ⟨R, b, T, a, S, hR, hT, ha, hS, hSQ⟩ Kj hKj hKjS hdec

end Wiener.Necessity

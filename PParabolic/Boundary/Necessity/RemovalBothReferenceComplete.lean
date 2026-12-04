/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalBallCompactLimitEstimates
public import PParabolic.Boundary.Necessity.RemovalWholeCompactLimitEstimates
import PParabolic.Capacity.Necessity.RemovalBallCompactOrderHeight
public import PParabolic.Boundary.Necessity.RemovalTestingParagraph
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Capacity Wiener.Comparison
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution
open scoped Topology ENNReal ContDiff

/-- The compact removal estimates on the two source references, with one
constant chosen before the obstacle data. -/
theorem _root_.PParabolic.capacitaryPotential_union_sub_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (d : PParabolic.CapacityDatum n) (F : Set (PParabolic.Space n × ℝ))
      (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d) (tstar : ℝ)
      (_hFtime : ∀ z ∈ F, z.2 ≤ tstar),
      let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
      let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
      (∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ P z ∧ P z ≤ V z ∧ V z ≤ d.height) ∧
      (∀ z ∈ PParabolic.Capacity.continuation d, tstar < z.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val)) *
            (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        (∫ x in PParabolic.euclideanBall d.radius, V (x,t)-P (x,t)) ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal) ∧
      (∀ eta : ℝ, 0 < eta →
        (∃ (K : ℕ → Set (PParabolic.Space n × ℝ)) (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hK : ∀ j, IsCompact (K j)) (hKQ : ∀ j, K j ⊆ PParabolic.Capacity.cylinder d),
      (∀ j, F ⊆ interior (K j)) ∧ Antitone K ∧ (⋂ j, K j) = F ∧
      (∃ S, IsCompact S ∧ S ⊆ PParabolic.Capacity.cylinder d ∧
        ∀ j, tsupport (ψ j) ⊆ S ∧ tsupport (φ j) ⊆ S) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧ (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ j, ∀ z ∈ d.compactSet, ψ j z = d.height) ∧
      (∀ j, ∀ z ∈ F, φ j z = d.height) ∧
      (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ PParabolic.Capacity.cylinder d ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height)) ∧
      (∀ j, Continuous (φ j) ∧ tsupport (φ j) ⊆ K j ∧
        (∀ z, 0 ≤ φ j z ∧ φ j z ≤ d.height)) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) (x,t)).toReal)) ∧
      (∃ (KE : ℕ → Set (PParabolic.Space n × ℝ)), (∀ j, IsCompact (KE j)) ∧
        (∀ j, KE j ⊆ PParabolic.Capacity.cylinder d) ∧ (∀ j, d.compactSet ⊆ interior (KE j)) ∧
        Antitone KE ∧ (⋂ j, KE j) = d.compactSet ∧
        (∀ j, tsupport (ψ j) ⊆ KE j)) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop (𝓝 (PParabolic.Capacity.obstacle d z))) ∧
      (∀ z, Tendsto (fun j => φ j z) atTop (𝓝 (PParabolic.Capacity.obstacle {d with compactSet := F, isCompact := hF, subset := hFQ} z))) ∧
      (∀ z, Tendsto (fun j => max (ψ j z) (φ j z)) atTop
        (𝓝 (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ} z))) ∧
      (let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet}) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (φ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ F}) ∧
      (let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet ∪ F})) ∧
        (∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hKj : ∀ j, IsCompact (Kj j)) (hKjQ : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder dF),
      (∀ j, dF.compactSet ⊆ interior (Kj j)) ∧ Antitone Kj ∧
      (⋂ j, Kj j) = dF.compactSet ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ Kj j ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ dF.height) ∧ ∀ z ∈ dF.compactSet, ψ j z = dF.height) ∧
      IsCompact (Kj 0) ∧ Kj 0 ⊆ PParabolic.Capacity.continuation dF ∧
      (∀ j, tsupport (ψ j) ⊆ Kj 0) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ O, IsOpen O → dF.compactSet ⊆ O → ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (ψ j), z.2 < tstar+eta) ∧
      (let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
        {dF with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation dF),
        Tendsto (fun j => PParabolic.balayage p dF.radius dF.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z))) ∧
      let Ω := PParabolic.Capacity.continuation dF
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p dF.radius dF.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ dF.compactSet}))) ∧
    (∀ (tstar h : ℝ) (hh : 0 < h)
      (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
      (_hFtime : ∀ z ∈ F, z.2 ≤ tstar) (T : ℝ) (_htT : tstar < T),
      ∃ (L b H τ : ℝ) (hL : 0 < L) (hbH : b < H)
        (hEFQ : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
        (PE : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp⟩ E h hE hh)
        (PV : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp⟩ (E ∪ F) h (hE.union hF) hh),
        b < tstar ∧ T < τ ∧ PE.sourceStart = b ∧ PV.sourceStart = b ∧
        PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ F h hF hh =
          PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
            ⟨L,b,H,h,F,hL,hbH,hh,hF,subset_union_right.trans hEFQ⟩ ∧
        (∀ z, z.2 ≤ τ →
          ((z.2 ≤ b ∨ z.1 ∉ PParabolic.euclideanBall L) → PE.potential τ z = 0 ∧ PV.potential τ z = 0) ∧
          (b < z.2 → z.1 ∈ PParabolic.euclideanBall L →
            PE.potential τ z = (PParabolic.balayage p L b (E.indicator (fun _ => h)) z).toReal ∧
            PV.potential τ z = (PParabolic.balayage p L b ((E ∪ F).indicator (fun _ => h)) z).toReal)) ∧
        (∀ z, z.2 ≤ τ → 0 ≤ PE.potential τ z ∧ PE.potential τ z ≤ PV.potential τ z ∧ PV.potential τ z ≤ h) ∧
        (∀ z, z.2 ∈ Ioc tstar T →
          0 ≤ PV.potential τ z-PE.potential τ z ∧
          PV.potential τ z-PE.potential τ z ≤ min h
            (C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ F h hF hh).toReal^
              (p.val/((n:ℝ)*(p.val-2)+p.val)) *
              (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          (∫ x, PV.potential τ (x,t)-PE.potential τ (x,t)) ≤
            (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ F h hF hh).toReal) ∧
        (let p : {p : PParabolic.Exponent // 2 < p.val} := ⟨p,hp⟩
         (∀ (eta : ℝ), 0 < eta →
        ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbsource : b < tstar) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z) ∧ Antitone (fun j => φ j z) ∧
        Antitone (fun j => max (ψ j z) (φ j z))) ∧
      ((∀ j, IsCompact (tsupport (ψ j))) ∧ (∀ j, E ⊆ interior (tsupport (ψ j))) ∧
        Antitone (fun j => tsupport (ψ j)) ∧
        (⋂ j, tsupport (ψ j)) = E) ∧
      ((∀ j, IsCompact (tsupport (φ j))) ∧ (∀ j, F ⊆ interior (tsupport (φ j))) ∧
        Antitone (fun j => tsupport (φ j)) ∧
        (⋂ j, tsupport (φ j)) = F) ∧
      ((∀ j, IsCompact (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        (∀ j, E ∪ F ⊆ interior (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        Antitone (fun j => tsupport (fun z => max (ψ j z) (φ j z))) ∧
        (⋂ j, tsupport (fun z => max (ψ j z) (φ j z))) = E ∪ F) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      (∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (0 < L ∧ E ∪ F ⊆ Ω) ∧
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ L', L ≤ L' →
          ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b H),
            Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
              (𝓝 (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z)) ∧
            Tendsto (fun j => PParabolic.balayage p.val L' b (χ j) z) atTop
              (𝓝 (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i}) ∧
      (∀ H : ℝ, t₂+1 < H → τ < H →
        let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        ∃ L' : ℝ, L₀ ≤ L' ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b τ,
            (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z).toReal = PE.potential τ z ∧
            (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z).toReal = PV.potential τ z) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b τ),
            Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop (𝓝 (PE.potential τ z : EReal)) ∧
            Tendsto (fun j => PParabolic.balayage p.val L' b (fun y => max (ψ j y) (φ j y)) z) atTop
              (𝓝 (PV.potential τ z : EReal))))))) ∧
    (∀ (R b T a tstar : ℝ) (hR : 0 < R) (_hbT : b < T) (ha : 0 < a)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioi b)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
      let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) ⟨R,b,T,a,tsupport φ,hR,_hbT,ha,hcφ,hsφ⟩
      ∃ P Q : PParabolic.Space n × ℝ → ℝ,
      (∀ y ∈ Ω, PParabolic.balayage p R b ψ y = (P y : EReal) ∧
        PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) y = (Q y : EReal)) ∧
      (∀ y ∈ Ω, tstar < y.2 → 0 ≤ Q y-P y ∧ Q y-P y ≤ min a
        (C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val)) *
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        Integrable (fun x => Q (x,t)-P (x,t)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ∧
        (∫ x, Q (x,t)-P (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ cap.toReal)) ∧
    (∀ (b T a tstar : ℝ) (_hbT : b < T) (ha : 0 < a)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
      (_hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
      ∃ (S R t₁ t₂ : ℝ), T < S ∧ 0 < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < S ∧
        tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
        tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      ∃ P Q : PParabolic.Space n × ℝ → ℝ,
      (∀ y, y.2 ≤ b → P y = 0 ∧ Q y = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max H t₂ + 1) + 3
        ∀ y, y.2 ≤ H →
          P y = (if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,y.2)).toReal) y.1) ∧
          Q y = if y.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder L b) (fun y => max (ψ y) (φ y)) (x,y.2)).toReal) y.1) ∧
      (∀ y, tstar < y.2 → 0 ≤ Q y-P y ∧ Q y-P y ≤ min a
        (C*(PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ (tsupport φ) a hcφ ha).toReal^
          (p.val/((n:ℝ)*(p.val-2)+p.val)) *
          (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), Integrable (fun x => Q (x,t)-P (x,t)) volume ∧
        (∫ x, Q (x,t)-P (x,t)) ≤
          (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ (tsupport φ) a hcφ ha).toReal))
 := by
  obtain ⟨C₁,hC₁,hball⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_limit_with_approximations hn p hp
  obtain ⟨C₂,hC₂,hwhole⟩ := PParabolic.Boundary.Internal.Necessity.removal_whole_compact_horizon_limit_source hn ⟨p,hp⟩
  obtain ⟨C₃,hC₃,htestball,htestwhole⟩ := PParabolic.Boundary.Internal.Necessity.removal_testing_both_reference_cases hn p hp
  refine ⟨max (max C₁ C₂) C₃, lt_of_lt_of_le hC₁ ((le_max_left C₁ C₂).trans (le_max_left _ _)), ?_, ?_, ?_, ?_⟩
  · intro d F hF hFQ tstar hFtime
    have hh := hball d F hF hFQ tstar hFtime
    refine ⟨?_,?_,hh.1.2,hh.2⟩
    · intro z hz
      have ho := PParabolic.Capacity.Internal.Necessity.removal_ball_compact_order_and_height hn p hp d F hF hFQ z hz
      exact ⟨ho.1,ho.2.1,ho.2.2.1⟩
    intro z hz ht
    obtain ⟨hpos,hbound⟩ := hh.1.1 z hz ht
    refine ⟨hpos, le_trans hbound (min_le_min_left _ ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ _)) (Real.rpow_nonneg (ENNReal.toReal_nonneg) _))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _)
  · intro tstar h hh E F hE hF hFtime T htT
    obtain ⟨L,b,H,τ,hL,hbH,hEFQ,PE,PV,hbst,hTτ,hPE,hPV,hcap,hpin,hpoint,hmass,_happrox⟩ :=
      hwhole tstar h hh E F hE hF hFtime T htT
    refine ⟨L,b,H,τ,hL,hbH,hEFQ,PE,PV,hbst,hTτ,hPE,hPV,hcap,hpin,?_,?_,hmass.2,_happrox⟩
    · intro z hz
      by_cases hout : z.2 ≤ b ∨ z.1 ∉ PParabolic.euclideanBall L
      · obtain ⟨hEzero,hVzero⟩ := (hpin z hz).1 hout
        rw [hEzero,hVzero]
        exact ⟨le_refl 0,le_refl 0,hh.le⟩
      · push Not at hout
        let d : PParabolic.CapacityDatum n := ⟨L,b,H,h,E,hL,hbH,hh,hE,subset_union_left.trans hEFQ⟩
        have hord := PParabolic.Capacity.Internal.Necessity.removal_ball_compact_order_and_height hn p hp d F hF (subset_union_right.trans hEFQ) z ⟨hout.2,hout.1⟩
        have heq := (hpin z hz).2 hout.1 hout.2
        have horder := And.intro hord.1 (And.intro hord.2.1 hord.2.2.1)
        simpa only [d,PParabolic.Capacity.obstacle,← heq.1,← heq.2] using horder
    intro z hz
    obtain ⟨hpos,hbound⟩ := hpoint z hz
    refine ⟨hpos,le_trans hbound (min_le_min_left _ ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Real.rpow_nonneg (sub_nonneg.mpr hz.1.le) _)
  · intro R b T a tstar hR hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    obtain ⟨u,z,v,P,PZ,Q,hFU,hFZ,hFV,hpoint,hlimit,hmass,horder,horderlimit,hadmiss,
      hall,halllimit,hallorder,hallorderlimit,hallmass,hmore⟩ :=
      htestball R b T a tstar hR hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    refine ⟨P,Q,?_,?_,hallmass⟩
    · intro y hy
      exact ⟨hFU.choose_spec.choose_spec.2.2.2 y hy, hFV.choose_spec.choose_spec.2.2.2 y hy⟩
    · intro y hy ht
      obtain ⟨hlo,hheight⟩ := hallorderlimit y hy
      refine ⟨hlo,le_min hheight ((halllimit y hy ht).trans ?_)⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right (max C₁ C₂) C₃) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _)
  · intro b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
      Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,
      hφbounds,hreaction,hsupport,hmass,hsmooth,hpot,htrace,horder,horderlimit,hmasslimit⟩ :=
      htestwhole b T a tstar hbT ha ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
    refine ⟨S,R,t₁,t₂,hTS,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,Pψ,Pmax,?_,?_,?_,hmasslimit⟩
    · intro y hy
      exact ⟨hGψ.1 y hy,hGmax.1 y hy⟩
    · intro H
      dsimp only
      intro y hy
      exact ⟨hGψ.2.1 H y hy,hGmax.2.1 H y hy⟩
    · intro y hty
      by_cases hby : b < y.2
      · have hy : y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioi (max b tstar) := ⟨mem_univ _,max_lt hby hty⟩
        obtain ⟨hlo,hheight⟩ := horderlimit y ⟨mem_univ _,hby⟩
        refine ⟨hlo,le_min hheight ((hpot y hy).trans ?_)⟩
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (max C₁ C₂) C₃) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (Real.rpow_nonneg (sub_nonneg.mpr hty.le) _)
      · have ht : y.2 ≤ b := le_of_not_gt hby
        rw [hGψ.1 y ht,hGmax.1 y ht]
        simp only [sub_self]
        refine ⟨le_refl 0,le_min ha.le ?_⟩
        exact mul_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le hC₃ (le_max_right _ _))) (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg (sub_nonneg.mpr hty.le) _)
end Wiener.Necessity
end

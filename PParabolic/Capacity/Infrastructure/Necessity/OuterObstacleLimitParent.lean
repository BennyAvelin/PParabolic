/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.OuterLimitEnvelopeMassComposition
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleInclusionLimit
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
open Wiener.Comparison
open scoped Topology ENNReal

namespace Wiener.Necessity

/-- The source outer obstacles decrease to the raw reduction and converge
almost everywhere to the compact balayage; their Riesz masses converge to
the capacity of the same compact obstacle. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a)
    (hdec : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψK := K.indicator (fun _ => a)
    let P := fun j z => PParabolic.balayage p R b (ψ j) z
    (∀ z ∈ Ω, Antitone (fun j => P j z)) ∧
    (∀ z ∈ Ω, Tendsto (fun j => P j z) atTop
      (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z))) ∧
    (∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => P j z) atTop
      (𝓝 (PParabolic.balayage p R b ψK z))) ∧
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω)
        (μSource : Measure Ω),
      (∀ j z, z ∈ Ω → P j z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ j, (ν j).support ⊆ {z : Ω | z.val ∈ tsupport (ψ 0)}) ∧
      PParabolic.IsWeakSupersolutionWith p Ω
        (fun z => (PParabolic.balayage p R b ψK z).toReal) H ∧
      IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) μSource ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p R b ψK z).toReal) H φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μSource) ∧
      μSource.support ⊆ {z : Ω | z.val ∈ K} ∧
      (∃ T : ℝ, b < T ∧
        K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ∧
      (∀ (T : ℝ) (hT : b < T)
        (hKT : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
        let d : PParabolic.CapacityDatum n :=
          { radius := R, bottom := b, top := T, height := a, compactSet := K,
            radius_pos := hR, bottom_lt_top := hT, height_pos := ha,
            isCompact := hK, subset := hKT }
        Tendsto (fun j => (ν j) Set.univ) atTop
          (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d))) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let P : ℕ → PParabolic.Space n × ℝ → EReal :=
    fun j z => PParabolic.balayage p R b (ψ j) z
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hScompact : IsCompact (tsupport (ψ 0)) := (hψ 0).2.1
  have hSΩ : tsupport (ψ 0) ⊆ Ω := (hψ 0).2.2.1
  have hψS (j : ℕ) : tsupport (ψ j) ⊆ tsupport (ψ 0) := by
    change closure (Function.support (ψ j)) ⊆ closure (Function.support (ψ 0))
    apply closure_mono
    intro z hz
    change ψ j z ≠ 0 at hz
    change ψ 0 z ≠ 0
    have hpos : 0 < ψ j z :=
      lt_of_le_of_ne ((hψ j).2.2.2.1 z).1 (Ne.symm hz)
    exact ne_of_gt (lt_of_lt_of_le hpos (hdec z (Nat.zero_le j)))
  have hOuter := PParabolic.Capacity.Internal.Necessity.continuous_obstacle_outer_limit_raw_source hn p hp R b a hR ha
    K hK ψ hψ hdec hnear hKΩ
  rcases hOuter with ⟨hPmono, hRawLower, _hTail, _hWle, hRawEq, _hObs, _hDetails⟩
  have hAnti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => P j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hPmono j z hz
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z)) := by
    have hBelow : BddBelow (Set.range fun j => P j z) := by
      refine ⟨PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z, ?_⟩
      rintro y ⟨j, rfl⟩
      exact hRawLower j z hz
    have hInf : Tendsto (fun j => P j z) atTop (𝓝 (⨅ j, P j z)) :=
      tendsto_atTop_ciInf (hAnti z hz) hBelow
    rw [hRawEq z hz] at hInf
    exact hInf
  obtain ⟨U, G, H, _μ, ν, _uSource, μSource, _hUrange, hP, hUraw,
      hNuRep, _hNuLim, hNuSupport, _hSourceAE, hSourceRaw, hμLoc, hμReg,
      hSourceRep, hμSupport, _hμEq, _hMass, hMassK, hWCompactAE,
      _hWEnvelopeAE, _hEnvelopeCompact⟩ :=
    PParabolic.Capacity.Internal.Necessity.bounded_reduction_envelope_identifies_outer_limit_source hn p hp R b a hR ha
      K hK hKΩ (tsupport (ψ 0)) hScompact hSΩ ψ (fun j => (hψ j).1)
      hψS (fun j z => (hψ j).2.2.2.1 z)
      (fun j z hz => (hψ j).2.2.2.2 z hz) hdec hnear
  have hPointAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.balayage p R b ψK z)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hWCompactAE] with z hz hw
    have heq : PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z =
        PParabolic.balayage p R b ψK z := (hRawEq z hz).symm.trans hw
    rw [← heq]
    exact hPointLimit z hz
  have hTop : ∃ T : ℝ, b < T ∧
      K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    obtain ⟨M, hM⟩ := (hK.image continuous_snd).bddAbove
    refine ⟨max b M + 1, by linarith [le_max_left b M], ?_⟩
    intro z hz
    have hzΩ := hKΩ hz
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 at hzΩ
    change z.1 ∈ PParabolic.euclideanBall R ∧ b < z.2 ∧ z.2 < max b M + 1
    have hzM : z.2 ≤ M := hM ⟨z, hz, rfl⟩
    exact ⟨hzΩ.1, hzΩ.2, by linarith [le_max_right b M]⟩
  refine ⟨hAnti, hPointLimit, hPointAE, U, G, H, ν, μSource,
    hP, hUraw, hNuRep, hNuSupport, hSourceRaw, hμLoc, hμReg,
    hSourceRep, hμSupport, hTop, ?_⟩
  intro T hT hKT
  let d : PParabolic.CapacityDatum n :=
    { radius := R, bottom := b, top := T, height := a, compactSet := K,
      radius_pos := hR, bottom_lt_top := hT, height_pos := ha,
      isCompact := hK, subset := hKT }
  have hCap := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source
    hn p hp d μSource hμLoc hμReg (by
      refine ⟨H, ?_, ?_⟩
      · simpa [d, PParabolic.Capacity.obstacle, ψK] using hSourceRaw.1.coherent
      · intro φ
        have h := hSourceRep φ
        exact ⟨h.1, h.2.2⟩)
  have hCapEq : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d =
      μSource (Subtype.val ⁻¹' K) := by
    exact hCap
  change Tendsto (fun j => (ν j) Set.univ) atTop
    (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d))
  rw [hCapEq]
  exact hMassK

end Wiener.Necessity

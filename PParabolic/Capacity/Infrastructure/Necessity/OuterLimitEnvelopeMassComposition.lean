/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpaceCompactApproximationOuterLimitUse
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleInclusionLimit
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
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

/-- For the stated decreasing continuous obstacle family, the balayages converge
almost everywhere to the compact-obstacle reduction. Their Riesz measures
converge on test functions and in total mass to the Riesz measure of the
compact potential, which is supported on the intersection. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.bounded_reduction_envelope_identifies_outer_limit_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ S)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψK := K.indicator (fun _ => a)
    let P := fun j z => PParabolic.balayage p R b (ψ j) z
    let W := fun z => ⨅ j, P j z
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω) (ν : ℕ → Measure Ω)
        (uSource : PParabolic.Space n × ℝ → ℝ) (μSource : Measure Ω),
      (∀ j z, z ∈ Ω → 0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ j z, z ∈ Ω → P j z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μSource))) ∧
      (∀ j, (ν j).support ⊆ {z : Ω | z.val ∈ S}) ∧
      (∀ᵐ z ∂volume.restrict Ω,
        (uSource z : EReal) = PParabolic.balayage p R b ψK z) ∧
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
      μ = μSource ∧
      Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μSource Set.univ)) ∧
      Tendsto (fun j => (ν j) Set.univ) atTop
        (𝓝 (μSource (Subtype.val ⁻¹' K))) ∧
      (∀ᵐ z ∂volume.restrict Ω, W z = PParabolic.balayage p R b ψK z) ∧
      (∀ᵐ z ∂volume.restrict Ω, W z = PParabolic.boundedBalayage p Ω ψK a z) ∧
      (∀ z ∈ Ω, PParabolic.boundedBalayage p Ω ψK a z =
        PParabolic.balayage p R b ψK z) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let P : ℕ → PParabolic.Space n × ℝ → EReal :=
    fun j z => PParabolic.balayage p R b (ψ j) z
  let W : PParabolic.Space n × ℝ → EReal := fun z => ⨅ j, P j z
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω := (hψsupport j).trans hSΩ
  have hSupportInter : (⋂ j, tsupport (ψ j)) = K := by
    ext z
    constructor
    · intro hz
      by_contra hzK
      have hO : IsOpen ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := isClosed_singleton.isOpen_compl
      have hKO : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        subst y
        exact hzK hy
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hnear ({z}ᶜ) hO hKO)
      have hzN : z ∈ tsupport (ψ N) := Set.mem_iInter.mp hz N
      have hzO : z ∈ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := hN N le_rfl hzN
      simp at hzO
    · intro hzK
      apply Set.mem_iInter.mpr
      intro j
      apply subset_tsupport
      change ψ j z ≠ 0
      rw [hψK j z hzK]
      exact ne_of_gt ha
  have hψKbounds (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ ψK z ∧ ψK z ≤ a := by
    by_cases hzK : z ∈ K
    · simp [ψK, hzK, ha.le]
    · simp [ψK, hzK, ha.le]
  have hEnvelope := PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
    p Ω hΩ a ha.le ψK hψKbounds
  have hEnvelopeCompact (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.boundedBalayage p Ω ψK a z =
        PParabolic.balayage p R b ψK z := by
    calc
      PParabolic.boundedBalayage p Ω ψK a z =
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK) z :=
        hEnvelope z hz
      _ = PParabolic.balayage p R b ψK z := rfl
  have hOuter := PParabolic.Capacity.Internal.Necessity.continuous_obstacle_outer_limit_raw_source hn p hp R b a hR ha
    K hK ψ (fun j => ⟨hψcont j, hψcompact j, hψΩ j, hψbounds j, hψK j⟩)
    hψanti hnear hKΩ
  rcases hOuter with ⟨hPmono, hRawLower, _hTail, _hWle, hRawEq, _hObstacle, _hDetails⟩
  have hE10 := PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source hn p hp R b a hR
    ha.le K hK hKΩ S hS hSΩ ψ hψcont hψsupport hψbounds hψK hψanti hSupportInter
  rcases hE10 with ⟨U, G, H, μ, ν, uSource, μSource, hP, _hPmonoE10,
    hPointwise, hPointAE, hUraw, hNuRep, hNuLim, hNuSupportS, hSourceAE,
    hSourceRaw, _hSourceAE', hμLoc, hμReg, hSourceRep, hμEq, hμSupport, hMass⟩
  have hUrange (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ U j z ∧ U j z ≤ a := by
    obtain ⟨V, _hcont, _hweak, hVrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoff, _hsuper, _hminimum, hVred, _hinitial, _hlateralNear⟩ :=
        PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source
          hn p hp R b a hR ha.le (ψ j) (hψcont j) (hψcompact j) (hψΩ j) (hψbounds j)
    have hPV : P j z = (V z : EReal) := by
      change PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V z : EReal)
      exact (hVred z hz).2
    have hUV : U j z = V z :=
      EReal.coe_injective ((hP j z hz).symm.trans hPV)
    constructor
    · rw [hUV]
      exact (hVrange z hz).1
    · rw [hUV]
      exact (hVrange z hz).2.1
  have hPointLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z)) := by
    have hAnti : Antitone (fun j => P j z) := by
      apply antitone_nat_of_succ_le
      intro j
      exact hPmono j z hz
    have hBelow : BddBelow (Set.range fun j => P j z) := by
      refine ⟨PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z, ?_⟩
      rintro y ⟨j, rfl⟩
      exact hRawLower j z hz
    have hInf : Tendsto (fun j => P j z) atTop (𝓝 (⨅ j, P j z)) :=
      tendsto_atTop_ciInf hAnti hBelow
    rw [hRawEq z hz] at hInf
    exact hInf
  have hRawCompactAE : ∀ᵐ z ∂volume.restrict Ω,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z =
        PParabolic.balayage p R b ψK z := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hPointAE] with z hz hlim
    exact tendsto_nhds_unique (hPointLimit z hz) hlim
  have hWCompactAE : ∀ᵐ z ∂volume.restrict Ω,
      W z = PParabolic.balayage p R b ψK z := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hRawCompactAE] with z hz hEq
    change (⨅ j, P j z) = PParabolic.balayage p R b ψK z
    rw [hRawEq z hz]
    exact hEq
  have hWEnvelopeAE : ∀ᵐ z ∂volume.restrict Ω,
      W z = PParabolic.boundedBalayage p Ω ψK a z := by
    filter_upwards [hWCompactAE, ae_restrict_mem hΩ.measurableSet] with z hW hz
    exact hW.trans (hEnvelopeCompact z hz).symm
  have hμAE : ∀ᵐ z ∂μSource, z.val ∈ K := by
    filter_upwards [μSource.support_mem_ae_of_regular] with z hz
    exact hμSupport hz
  have hμMassK : μSource (Subtype.val ⁻¹' K) = μSource Set.univ := by
    apply measure_congr
    filter_upwards [hμAE] with z hz
    exact propext (iff_of_true hz (Set.mem_univ z))
  have hMassK : Tendsto (fun j => (ν j) Set.univ) atTop
      (𝓝 (μSource (Subtype.val ⁻¹' K))) := by
    rw [hμMassK]
    exact hMass
  exact ⟨U, G, H, μ, ν, uSource, μSource, hUrange, hP, hUraw, hNuRep,
    hNuLim, hNuSupportS, hSourceAE, hSourceRaw, hμLoc, hμReg, hSourceRep, hμSupport,
    hμEq, hMass, hMassK, hWCompactAE, hWEnvelopeAE, hEnvelopeCompact⟩

end Wiener.Necessity

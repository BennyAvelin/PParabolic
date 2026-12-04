/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CoherentEnergyExhaustion
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalEnergy
public import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Obstacle.Penalty.ContinuationObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Necessity

private theorem off_source_equation_for_coherent_gradient {n : ℕ}
    (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsClosed S)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u)
    (hOff : PParabolic.IsWeakSolution p (Ω \ S) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      tsupport φ.val ⊆ Ω \ S →
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = 0 := by
  let V : Set (PParabolic.Space n × ℝ) := Ω \ S
  have hV : IsOpen V := hΩ.sdiff hS
  have hVΩ : V ⊆ Ω := Set.sdiff_subset
  have hLocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?step1⟩
    intro D hD b c hbc hcompact hsubset
    exact hLocal.2 D hD b c hbc hcompact (hsubset.trans hVΩ)
  have hGonV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?step2⟩
    intro D hD b c hbc hcompact hsubset
    exact hG.2 D hD b c hbc hcompact (hsubset.trans hVΩ)
  obtain ⟨Goff, hGoff, hOffEq⟩ := hOff.2
  intro φ hφ
  let φV : PParabolic.Analysis.smoothTestSubmodule V :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
  have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
    p V hV u hLocalV G Goff hGonV hGoff φV
  have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hmem => hy (hφ hmem))
  have hzeroΩ (y : PParabolic.Space n × ℝ) (hy : y ∉ Ω) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hmem => hy (hφ hmem).1)
  have hleft :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
  calc
    (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := hleft
    _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Goff φV.val y := hpair
    _ = 0 := hOffEq φV


/-- The actual smooth obstacle potential has a supported Riesz source and
its global energy is bounded by the height times the source's total mass. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_obstacle_source_global_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) (hψS : tsupport ψ ⊆ S) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (μ : Measure Ω)
      (G F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a ∧
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z = (U z : EReal) ∧
        PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U F ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U F φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧
      μ univ = μ (Subtype.val ⁻¹' S) ∧ μ univ < ⊤ ∧
      PParabolic.IsWeakSupersolutionWith p Ω U G ∧
      Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖G y‖ ^ p.val) ≤ a * (μ univ).toReal := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨U,hUcont,hUweak,hUrange,_hb,_hl,_htrace,_hcontact,hOff,
    _hsuper,_hmin,hred,_hsmall,_hdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ
      hψ.continuous hcψ hsψ hbψ
  have he := PParabolic.Capacity.Internal.Necessity.smooth_continuation_potential_energy hn p hp R b a hR ha ψ hψ hcψ
    hsψ hbψ S hS hSΩ hψS U (fun z hz => (hred z hz).1)
  obtain ⟨_hUW,μ,⟨hμloc,hμreg,⟨F,hF,hμrep⟩,hμfinite,hbound⟩,_huniqE⟩ := he
  have hOffF := Wiener.Necessity.off_source_equation_for_coherent_gradient p Ω hΩ (tsupport ψ)
    (isClosed_tsupport ψ) U hUweak.1 hOff F hF
  have hredpot (z : Ω) : PParabolic.balayage p R b ψ z.val = (U z.val : EReal) :=
    (hred z.val z.property).2
  obtain ⟨ρ,⟨hρloc,hρreg,hρrep,hρsupp⟩,_hρuniq⟩ :=
    PParabolic.Capacity.Internal.Capacity.existsUnique_reduction_rieszMeasure_supported p hn R b ψ U hredpot hUweak ⟨F,hF,hOffF⟩
  obtain ⟨τ,_hτ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ U hUweak
  have hμeq : μ = ρ := (huniq μ ⟨hμloc,hμreg,F,hF,hμrep⟩).trans
    (huniq ρ ⟨hρloc,hρreg,hρrep⟩).symm
  have hμsupp : μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} := by
    rw [hμeq]
    exact hρsupp
  let : Measure.Regular μ := hμreg
  have hMass : μ univ = μ (Subtype.val ⁻¹' S) := by
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true trivial (hψS (hμsupp hz)))
  have hμfull : μ univ < ⊤ := hMass ▸ hμfinite
  obtain ⟨G,hraw⟩ := (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ U).mp hUweak
  have hg := PParabolic.Capacity.Internal.Necessity.coherent_energy_all_horizons p R b (a * (μ (Subtype.val ⁻¹' S)).toReal)
    U G hraw hbound
  refine ⟨U,μ,G,F,hUcont,?step3,hμloc,hμreg,hF,hμrep,hμsupp,hMass,hμfull,hraw,hg.2.1,?step4⟩
  · intro z hz
    exact ⟨(hUrange z hz).1,(hUrange z hz).2.1,(hred z hz).1,(hred z hz).2⟩
  · rw [hMass]
    exact hg.2.2

end Wiener.Necessity

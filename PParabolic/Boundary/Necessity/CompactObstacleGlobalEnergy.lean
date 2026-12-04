/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.SmoothObstacleSourceGlobalEnergy
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleLimitParent
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Capacity.DecreasingCompactCutoffs
import Mathlib.Tactic
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Necessity

/-- The source compact potential inherits its global energy bound from the
actual decreasing smooth obstacle family and its supported Riesz masses. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.compact_obstacle_global_energy_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let Ω := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ (S : Set (PParabolic.Space n × ℝ)) (ψ U : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω)
      (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      IsCompact S ∧ S ⊆ Ω ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧
        d.compactSet ⊆ interior {z | ψ j z = d.height}) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ tsupport (ψ j)} ∧ (ν j) univ < ⊤ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
        Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict Ω) ∧
        (∫ z in Ω, ‖G j z‖ ^ p.val) ≤ d.height * ((ν j) univ).toReal) ∧
      (∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (P z))) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
      Tendsto (fun j => (ν j) univ) atTop (𝓝 (μ univ)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω P H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      μ univ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d ∧ μ univ < ⊤ ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖H z‖ ^ p.val) ≤ d.height * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  obtain ⟨h,S,hS,hSΩ,hh,hanti,hnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ d.compactSet d.isCompact hKΩ
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  have hψ (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ S ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧
      d.compactSet ⊆ interior {z | ψ j z = d.height} := by
    refine ⟨contDiff_const.mul (hh j).1, ?step1, ?step2, ?step3, ?step4⟩
    · exact (hh j).2.1.mul_left
    · exact tsupport_mul_subset_right.trans (hh j).2.2.1
    · intro z
      have hz := (hh j).2.2.2.2 z
      exact ⟨mul_nonneg d.height_pos.le hz.1,
        (mul_le_mul_of_nonneg_left hz.2 d.height_pos.le).trans_eq (mul_one _)⟩
    · apply (hh j).2.2.2.1.trans
      apply interior_mono
      intro z hz
      change h j z = 1 at hz
      change d.height * h j z = d.height
      rw [hz,mul_one]
  have hψanti (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) :=
    fun i j hij => mul_le_mul_of_nonneg_left (hanti z hij) d.height_pos.le
  have hψnear (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hKO : d.compactSet ⊆ O) :
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    filter_upwards [hnear O hO hKO] with j hj
    exact tsupport_mul_subset_right.trans hj
  have hψK (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ d.compactSet) : ψ j z = d.height := by
    have hh' : z ∈ {z | ψ j z = d.height} := interior_subset ((hψ j).2.2.2.2 hz)
    exact hh' 
  have hEach (j : ℕ) := PParabolic.Capacity.Internal.Necessity.smooth_obstacle_source_global_energy hn p hp d.radius d.bottom d.height
    d.radius_pos d.height_pos.le (ψ j) (hψ j).1 (hψ j).2.1 ((hψ j).2.2.1.trans hSΩ)
    (hψ j).2.2.2.1 S hS hSΩ (hψ j).2.2.1
  choose U ν G F hcont hU hνloc hνreg hF hrep hνsupp hνmass hνfinite hraw hInt hEnergy using hEach
  have hνrep (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z) = ∫ z : Ω, φ.val z.val ∂ν j := by
    have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p Ω hΩ (U j)
      (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hraw j))).1 (G j) (F j) (hraw j).1.hasCoherentSpatialGradient (hF j) φ
    exact hpair.trans (hrep j φ).2
  have hParent := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p hp d.radius d.bottom d.height
    d.radius_pos d.height_pos d.compactSet d.isCompact hKΩ ψ
    (fun j => ⟨(hψ j).1.continuous,(hψ j).2.1,((hψ j).2.2.1).trans hSΩ,
      (hψ j).2.2.2.1,hψK j⟩) hψanti hψnear
  have hPcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((P z : ℝ) : EReal) = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hb.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))
  have hlim : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (P z)) := by
    filter_upwards [hParent.2.2.1,ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    have heq : (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) =
        (fun j => (U j z : EReal)) := by
      funext j
      exact (hU j z hzΩ).2.2.2
    rw [heq] at hz
    have hz' : Tendsto (fun j => (U j z : EReal)) atTop
        (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z)) := by
      simpa only [PParabolic.Capacity.obstacle] using hz
    rw [← hPcast z hzΩ] at hz'
    exact EReal.tendsto_coe.mp hz' 
  have hνS (j : ℕ) : (ν j).support ⊆ (Subtype.val ⁻¹' S : Set Ω) := by
    intro z hz
    exact (hψ j).2.2.1 (hνsupp j hz)
  have hSsub : IsCompact (Subtype.val ⁻¹' S : Set Ω) := by
    apply (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hS
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hSΩ
  have hbudget (j : ℕ) :
      (∫⁻ z, ENNReal.ofReal (‖G j z‖ ^ p.val) ∂volume.restrict Ω) ≤
        ENNReal.ofReal d.height * (ν j) univ := by
    have hi : Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict Ω) := by
      simpa only [Ω,PParabolic.Capacity.continuation] using hInt j
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ ENNReal.ofReal (d.height * ((ν j) univ).toReal) := ENNReal.ofReal_le_ofReal (hEnergy j)
      _ = _ := by rw [ENNReal.ofReal_mul d.height_pos.le, ENNReal.ofReal_toReal (ne_of_lt (hνfinite j))]
  have hUaebound (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ d.height :=
    (ae_restrict_mem hΩ.measurableSet).mono (fun z hz => ⟨(hU j z hz).1,(hU j z hz).2.1⟩)
  obtain ⟨H,μ,hH,hμloc,hμreg,hμrep,hμuniq,_hμS,hμfinite,_hμmass,hMass,_hExt,hHInt,hHE⟩ :=
    PParabolic.Capacity.Internal.Necessity.bounded_supersolution_compact_source_energy_limit hn p Ω hΩ d.height d.height_pos.le
      U G P hraw
      hUaebound hlim ν (fun j => hνloc j) (fun j => hνreg j) hνrep (Subtype.val ⁻¹' S) hSsub hνS hbudget
  obtain ⟨H₂,hH₂,_hlocal,μ₂,ν₂,hμ₂loc,hμ₂reg,hν₂reg,hμ₂rep,hν₂rep,hTest,_hMass₂⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ d.height U G P hraw hUaebound hlim
  have hμ₂eq : μ₂ = μ := hμuniq μ₂ hμ₂loc hμ₂reg
    ⟨H₂,hH₂.1.hasCoherentSpatialGradient,fun φ => ⟨(hμ₂rep φ).1,(hμ₂rep φ).2.2⟩⟩
  have hν₂eq (j : ℕ) : ν₂ j = ν j := by
    obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (U j)
      (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hraw j)))
    have hleft : ν₂ j = ρ := huniq (ν₂ j) ⟨(hν₂reg j).1,(hν₂reg j).2,
      G j,(hraw j).1.hasCoherentSpatialGradient,
      fun φ => ⟨(hν₂rep j φ).1,(hν₂rep j φ).2.2⟩⟩
    have hright : ν j = ρ := huniq (ν j) ⟨hνloc j,hνreg j,F j,hF j,hrep j⟩
    exact hleft.trans hright.symm
  have hWeakConv (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, φ.val z.val ∂μ)) := by
    have heq : (fun j => ∫ z : Ω, φ.val z.val ∂ν₂ j) =
        (fun j => ∫ z : Ω, φ.val z.val ∂ν j) := by
      funext j
      rw [hν₂eq j]
      rfl
    have hh := hTest φ
    rw [heq, hμ₂eq] at hh
    exact hh
  -- Identify the limiting source with the unique capacitary source.
  have hc := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp d
  dsimp only at hc
  obtain ⟨ρ,hρloc,hρreg,⟨Fρ,hFρ,hρrep⟩,hρsupp,_hρA,_hρupper,_hρsup,_hρeq,
    _hcapdef,_hcapreal,hcapρ,_hrest⟩ := hc
  have hρμ : ρ = μ := hμuniq ρ hρloc hρreg ⟨Fρ,hFρ,hρrep⟩
  have hμsupp : μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} := by
    rw [← hρμ]
    exact hρsupp
  have hμK : μ univ = μ (Subtype.val ⁻¹' d.compactSet) := by
    let : Measure.Regular μ := hμreg
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true trivial (hμsupp hz))
  have hμcap : μ univ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d := by
    rw [hμK, ← hρμ]
    exact hcapρ.symm
  have hEnergyFinal : (∫ z in Ω, ‖H z‖ ^ p.val) ≤
      d.height * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal := by
    rw [← hμcap, ← _hμmass]
    exact hHE
  refine ⟨S,ψ,U,G,ν,H,μ,hS,hSΩ,hψ,hψanti,hψnear,?step5,hraw,?step6,hlim,hWeakConv,hMass,
    hH,hμloc,hμreg,hμrep,hμsupp,hμcap,hμfinite,hHInt,hEnergyFinal⟩
  · intro j z hz
    exact (hU j z hz).2.2.2
  · intro j
    exact ⟨hνloc j,hνreg j,hνsupp j,hνfinite j,hνrep j,hInt j,hEnergy j⟩

end Wiener.Necessity

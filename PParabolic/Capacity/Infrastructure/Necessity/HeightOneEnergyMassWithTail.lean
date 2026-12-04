/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveLimit
public import PParabolic.Capacity.Infrastructure.Necessity.SmoothObstacleSourceGlobalEnergy
public import PParabolic.Capacity.Limits.CompactPotentialEnergyPassage
public import PParabolic.Capacity.Capacity.CompactReductionRiesz
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

/-- The actual compact potential has global energy bounded by its own source
mass, obtained by decreasing smooth outer obstacles. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_energy_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let Ω := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.IsWeakSupersolutionWith p Ω P H ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ = Classical.choose (PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p hp d) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧ μ univ < ⊤ ∧
      (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict Ω) ≤
        ENNReal.ofReal d.height * μ univ := by
  classical
  dsimp only
  let Ω := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨h,S,U,G,H,hS,hSΩ,hh,_hanti,_hrec,_hnear,hU,hUred,_hG,_hmono,
    _hmajor,_hinf,_hrawlim,_hae,hlim,_hH,_hflux,_μ,_ν,_hloc,_hreg,_hnureg,
    _hrep,_hnurep,_hweak⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_majorant_and_limit hn p hp d
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  have hψ (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := contDiff_const.mul (hh j).1
  have hψS (j : ℕ) : tsupport (ψ j) ⊆ S :=
    tsupport_mul_subset_right.trans (hh j).2.2.1
  have hcψ (j : ℕ) : HasCompactSupport (ψ j) :=
    HasCompactSupport.of_support_subset_isCompact hS (fun z hz => hψS j (subset_tsupport (f := ψ j) hz))
  have hbψ (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ d.height := by
    exact ⟨mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1,
      (mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 z).2 d.height_pos.le).trans_eq (mul_one _)⟩
  have hex (j : ℕ) := PParabolic.Capacity.Internal.Necessity.smooth_obstacle_source_global_energy hn p hp d.radius d.bottom d.height
    d.radius_pos d.height_pos.le (ψ j) (hψ j) (hcψ j) ((hψS j).trans hSΩ) (hbψ j)
    S hS hSΩ (hψS j)
  choose V μ J F hVcont hVred hμloc hμreg hF hμrep hμsupp hμmass hμfin hJraw hJint hE using hex
  have hVU (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : V j z = U j z := by
    have h₁ := (hVred j z hz).2.2.1
    have h₂ := hUred j z hz
    exact EReal.coe_injective (h₁.symm.trans h₂)
  have hVlim : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => V j z) atTop (𝓝 (P z)) := by
    filter_upwards [hlim, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    have heq : (fun j => V j z) = fun j => U j z := funext fun j => hVU j z hzΩ
    rw [heq]
    exact hz
  let SΩ : Set Ω := Subtype.val ⁻¹' S
  let fS : S → Ω := fun z => ⟨z.val, hSΩ z.property⟩
  have hfS : Continuous fS := continuous_subtype_val.subtype_mk _
  have hrange : Set.range fS = SΩ := by
    ext z; constructor
    · rintro ⟨x,rfl⟩; exact x.property
    · intro hz; exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hScompact : IsCompact SΩ := by
    rw [← hrange]
    exact @isCompact_range S Ω inferInstance inferInstance (isCompact_iff_compactSpace.mp hS) fS hfS
  have hbounded (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ V j z ∧ V j z ≤ d.height := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hVred j z hz).1,(hVred j z hz).2.1⟩
  have hsupp (j : ℕ) : (μ j).support ⊆ SΩ := fun z hz => hψS j (hμsupp j hz)
  have henergy (j : ℕ) : (∫⁻ z, ENNReal.ofReal (‖J j z‖ ^ p.val) ∂volume.restrict Ω) ≤
      ENNReal.ofReal d.height * μ j univ := by
    have hi : Integrable (fun z => ‖J j z‖ ^ p.val) (volume.restrict Ω) := hJint j
    have he : (∫ z in Ω, ‖J j z‖ ^ p.val) ≤ d.height * (μ j univ).toReal := hE j
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ ENNReal.ofReal (d.height * (μ j univ).toReal) := ENNReal.ofReal_le_ofReal he
      _ = ENNReal.ofReal d.height * μ j univ := by
        rw [ENNReal.ofReal_mul d.height_pos.le, ENNReal.ofReal_toReal (hμfin j).ne]
  have hrepJ (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (J j) φ.val z) = ∫ z : Ω, φ.val z.val ∂μ j := by
    exact (PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p Ω hΩ (V j)
      (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hJraw j))).1 (J j) (F j) (hJraw j).1.hasCoherentSpatialGradient
      (hF j) φ).trans (hμrep j φ).2
  obtain ⟨H',μ',hraw,hμ'loc,hμ'reg,hrep,_huniq,_hsupp,hfin,_hmass,_hconv,henergy',_hint,_hreal⟩ :=
    PParabolic.Capacity.Internal.Necessity.bounded_supersolution_compact_source_energy_limit hn p Ω hΩ d.height d.height_pos.le
      V J P hJraw hbounded hVlim μ hμloc hμreg hrepJ
      SΩ hScompact hsupp henergy
  have hμK : μ' (Subtype.val ⁻¹' d.compactSet) < ⊤ :=
    (measure_mono (subset_univ _)).trans_lt hfin
  have hspec := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p hp d
  have hμeq : μ' = Classical.choose hspec := (Classical.choose_spec hspec).2 μ'
    ⟨hμ'loc,hμ'reg,⟨H',hraw.1.hasCoherentSpatialGradient,hrep⟩,hμK⟩
  obtain ⟨_hweak,_hbounds,⟨μK,hμKloc,hμKreg,⟨GK,hGK,hrepK⟩,hsuppK⟩,_hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  have hμKfin : μK (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
    have hKΩ : d.compactSet ⊆ Ω := fun z hz => ⟨(d.subset hz).1,(d.subset hz).2.1⟩
    let fK : d.compactSet → Ω := fun z => ⟨z.val,hKΩ z.property⟩
    have hfK : Continuous fK := continuous_subtype_val.subtype_mk _
    have hrangeK : Set.range fK = (Subtype.val ⁻¹' d.compactSet : Set Ω) := by
      ext z; constructor
      · rintro ⟨x,rfl⟩; exact x.property
      · intro hz; exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
    have hcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set Ω) := by
      rw [← hrangeK]
      exact @isCompact_range d.compactSet Ω inferInstance inferInstance
        (isCompact_iff_compactSpace.mp d.isCompact) fK hfK
    let : IsLocallyFiniteMeasure μK := hμKloc
    exact hcompact.measure_lt_top
  have hμKeq : μK = Classical.choose hspec := (Classical.choose_spec hspec).2 μK
    ⟨hμKloc,hμKreg,⟨GK,hGK,hrepK⟩,hμKfin⟩
  have hsupp : μ'.support ⊆ {z : Ω | z.val ∈ d.compactSet} := by
    rw [hμeq, ← hμKeq]
    exact hsuppK
  exact ⟨H',μ',hraw,hμ'loc,hμ'reg,hrep,hμeq,hsupp,hfin,henergy'⟩


/-- The compact-potential mass--energy conversion at unit height. -/
private theorem height_one_energy_mass_paragraph {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω := PParabolic.Capacity.continuation d₁
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.IsWeakSupersolutionWith p Ω P H ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ = Classical.choose (PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p (Or.inr hp) d₁) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d₁.compactSet} ∧ μ univ < ⊤ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall d₁.radius,
        ∀ t ∈ Ioo d₁.bottom (d₁.bottom+ε), P (x,t) = 0) ∧
      PParabolic.IsPParabolic p (Ω \ d₁.compactSet) P ∧
      (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict Ω) ≤ μ univ := by
  dsimp only
  obtain ⟨H,μ,hraw,hloc,hreg,hrep,heq,hsupp,hfin,henergy⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_potential_energy_source hn p (Or.inr hp) { d with height := 1, height_pos := by norm_num }
  have hprops := PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp)
    { d with height := 1, height_pos := by norm_num }
  dsimp only at hprops
  refine ⟨H,μ,hraw,hloc,hreg,hrep,heq,hsupp,hfin,hprops.2.2.2.2.1,
    hprops.2.2.2.2.2.1,?_⟩
  simpa only [ENNReal.ofReal_one, one_mul] using henergy

/-- The displayed unit-height estimate E₁ ≤ M₁ for the same potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.height_one_energy_le_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
    let Ω := PParabolic.Capacity.continuation d₁
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d₁.radius d₁.bottom (PParabolic.Capacity.obstacle d₁) z).toReal
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.IsWeakSupersolutionWith p Ω P H ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ = Classical.choose (PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p (Or.inr hp) d₁) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d₁.compactSet} ∧ μ univ < ⊤ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall d₁.radius,
        ∀ t ∈ Ioo d₁.bottom (d₁.bottom+ε), P (x,t) = 0) ∧
      PParabolic.IsPParabolic p (Ω \ d₁.compactSet) P ∧
      (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict Ω) ≤ μ univ := by
  exact Wiener.Necessity.height_one_energy_mass_paragraph hn p hp d

end Wiener.Necessity

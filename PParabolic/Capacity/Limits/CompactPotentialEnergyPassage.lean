/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- Common compact support turns test convergence into total-mass convergence,
which can be combined with Fatou on a fixed region of the gradient limit. -/
private theorem compact_source_mass_energy_passage {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (ν : ℕ → Measure Ω) (μ : Measure Ω)
    [∀ j, Measure.Regular (ν j)] [Measure.Regular μ]
    [∀ j, IsLocallyFiniteMeasure (ν j)] [IsLocallyFiniteMeasure μ]
    (S : Set Ω) (hS : IsCompact S) (hνS : ∀ j, (ν j).support ⊆ S)
    (htest : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μ)))
    {α : Type*} [MeasurableSpace α] (ξ : Measure α)
    (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hf : ∀ j, AEMeasurable (f j) ξ)
    (hfg : ∀ᵐ x ∂ξ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (a : ℝ) (hbound : ∀ j, (∫⁻ x, f j x ∂ξ) ≤ ENNReal.ofReal a * ν j univ) :
    μ.support ⊆ S ∧ (∀ j, ν j univ < ⊤) ∧ μ univ < ⊤ ∧
    Tendsto (fun j => ν j univ) atTop (𝓝 (μ univ)) ∧
    (∫⁻ x, g x ∂ξ) ≤ ENNReal.ofReal a * μ univ := by
  obtain ⟨hμS,_hμzero,hνfinite,hμfinite,hMass,_χ,_hχ,_hνχ,_hμχ⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Ω hΩ ν μ S hS hνS htest
  have hfatou : (∫⁻ x, g x ∂ξ) ≤ liminf (fun j => ∫⁻ x, f j x ∂ξ) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun j => f j x) atTop ∂ξ :=
        lintegral_congr_ae (hfg.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' hf
  have hscaled : Tendsto (fun j => ENNReal.ofReal a * ν j univ) atTop
      (𝓝 (ENNReal.ofReal a * μ univ)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hMass
  refine ⟨hμS,hνfinite,hμfinite,hMass,?_⟩
  calc
    _ ≤ liminf (fun j => ∫⁻ x, f j x ∂ξ) atTop := hfatou
    _ ≤ liminf (fun j => ENNReal.ofReal a * ν j univ) atTop :=
      liminf_le_liminf (Eventually.of_forall hbound)
    _ = _ := hscaled.liminf_eq

/-- Local almost-everywhere subsequences on an increasing measurable
exhaustion retain the full energy bound by the limiting source mass. -/
private theorem compact_source_mass_energy_exhaustion {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (ν : ℕ → Measure Ω) (μ : Measure Ω)
    [∀ j, Measure.Regular (ν j)] [Measure.Regular μ]
    [∀ j, IsLocallyFiniteMeasure (ν j)] [IsLocallyFiniteMeasure μ]
    (S : Set Ω) (hS : IsCompact S) (hνS : ∀ j, (ν j).support ⊆ S)
    (htest : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μ)))
    {α : Type*} [MeasurableSpace α] (ξ : Measure α)
    (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hf : ∀ j, AEMeasurable (f j) ξ) (hg : AEMeasurable g ξ)
    (K : ℕ → Set α) (hKm : ∀ j, MeasurableSet (K j)) (hKmono : Monotone K)
    (hcover : ∀ᵐ x ∂ξ, ∃ j, x ∈ K j)
    (hlocal : ∀ j, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂ξ.restrict (K j), Tendsto (fun i => f (σ i) x) atTop (𝓝 (g x)))
    (a : ℝ) (hbound : ∀ j, (∫⁻ x, f j x ∂ξ) ≤ ENNReal.ofReal a * ν j univ) :
    (∫⁻ x, g x ∂ξ) ≤ ENNReal.ofReal a * μ univ := by
  have hKbound (j : ℕ) :
      (∫⁻ x, g x ∂ξ.restrict (K j)) ≤ ENNReal.ofReal a * μ univ := by
    obtain ⟨σ,hσ,hconv⟩ := hlocal j
    let ν' : ℕ → Measure Ω := fun i => ν (σ i)
    let : ∀ i, Measure.Regular (ν' i) := fun i => inferInstanceAs (Measure.Regular (ν (σ i)))
    let : ∀ i, IsLocallyFiniteMeasure (ν' i) := fun i => inferInstanceAs (IsLocallyFiniteMeasure (ν (σ i)))
    have htest' (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
        Tendsto (fun i => ∫ z : Ω, φ.val z.val ∂ν' i) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ)) := (htest φ).comp hσ.tendsto_atTop
    have hb (i : ℕ) : (∫⁻ x, f (σ i) x ∂ξ.restrict (K j)) ≤
        ENNReal.ofReal a * ν' i univ := by
      calc
        _ ≤ ∫⁻ x, f (σ i) x ∂ξ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ _ := hbound (σ i)
    have hp := compact_source_mass_energy_passage Ω hΩ ν' μ S hS
      (fun i => hνS (σ i)) htest' (ξ.restrict (K j)) (fun i => f (σ i)) g
      (fun i => (hf (σ i)).mono_measure Measure.restrict_le_self) hconv a hb
    exact hp.2.2.2.2
  let q : ℕ → α → ℝ≥0∞ := fun j => (K j).indicator g
  have hqm (j : ℕ) : AEMeasurable (q j) ξ := hg.indicator (hKm j)
  have hqmono : ∀ x, Monotone (fun j => q j x) := by
    intro x i j hij
    by_cases hx : x ∈ K i
    · have hxj := hKmono hij hx
      simp [q,hx,hxj]
    · simp only [q,Set.indicator_of_notMem hx]
      exact bot_le
  have hqeq : (fun x => ⨆ j, q j x) =ᵐ[ξ] g := by
    filter_upwards [hcover] with x hx
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : x ∈ K j <;> simp [q,hj]
    · obtain ⟨j,hj⟩ := hx
      exact le_iSup_of_le j (by simp [q,hj])
  calc
    _ = ∫⁻ x, ⨆ j, q j x ∂ξ := lintegral_congr_ae hqeq.symm
    _ = ⨆ j, ∫⁻ x, q j x ∂ξ := lintegral_iSup' hqm (Eventually.of_forall hqmono)
    _ = ⨆ j, ∫⁻ x, g x ∂ξ.restrict (K j) := by
      congr 1
      funext j
      exact lintegral_indicator (hKm j) g
    _ ≤ _ := iSup_le hKbound

/-- Bounded supersolution convergence retains a full-domain energy estimate
when the approximating Riesz measures have one common compact support. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.bounded_supersolution_compact_source_energy_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (a : ℝ) (ha : 0 ≤ a)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSupersolutionWith p Ω (v j) (G j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ v j z ∧ v j z ≤ a)
    (hlim : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (ν : ℕ → Measure Ω) (hνloc : ∀ j, IsLocallyFiniteMeasure (ν j))
    (hνreg : ∀ j, Measure.Regular (ν j))
    (hνrep : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val z) =
        ∫ z : Ω, φ.val z.val ∂ν j)
    (S : Set Ω) (hS : IsCompact S) (hνS : ∀ j, (ν j).support ⊆ S)
    (henergy : ∀ j, (∫⁻ z, ENNReal.ofReal (‖G j z‖ ^ p.val)
        ∂volume.restrict Ω) ≤ ENNReal.ofReal a * ν j univ) :
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.IsWeakSupersolutionWith p Ω u H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
        (∃ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u F ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ.val z) =
              ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μ) ∧
      μ.support ⊆ S ∧ μ univ < ⊤ ∧ μ S = μ univ ∧
      Tendsto (fun j => ν j univ) atTop (𝓝 (μ univ)) ∧
      (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict Ω) ≤
        ENNReal.ofReal a * μ univ ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖H z‖ ^ p.val) ≤ a * (μ S).toReal := by
  classical
  obtain ⟨H,hH,hlocal,μ,ν',hμloc,hμreg,hν'reg,hμrep,hν'rep,hTest,_hMass⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ a v G u hv hb hlim
  have hνeq (j : ℕ) : ν j = ν' j := by
    have hw := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hv j)))
    obtain ⟨m,_hm,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (v j) hw
    have hi : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ.val)
          (volume.restrict Ω) := ((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := (hv j)) hΩ)).1
    have hνprop : IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        ∃ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (v j) F ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) F φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) F φ.val z) =
              ∫ z : Ω, φ.val z.val ∂ν j :=
      ⟨hνloc j,hνreg j,G j,(hv j).1.hasCoherentSpatialGradient,fun φ => ⟨hi φ,hνrep j φ⟩⟩
    have hν'prop : IsLocallyFiniteMeasure (ν' j) ∧ Measure.Regular (ν' j) ∧
        ∃ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (v j) F ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) F φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) F φ.val z) =
              ∫ z : Ω, φ.val z.val ∂ν' j :=
      ⟨(hν'reg j).1,(hν'reg j).2,G j,(hv j).1.hasCoherentSpatialGradient,
        fun φ => ⟨(hν'rep j φ).1,(hν'rep j φ).2.2⟩⟩
    exact (huniq (ν j) hνprop).trans (huniq (ν' j) hν'prop).symm
  have hTestν (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μ)) := by
    simpa only [hνeq] using hTest φ
  let : ∀ j, IsLocallyFiniteMeasure (ν j) := hνloc
  let : ∀ j, Measure.Regular (ν j) := hνreg
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  obtain ⟨hμS,_hμzero,_hνfinite,hμfinite,hMass,_χ,_hχ,_hνχ,_hμχ⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Ω hΩ ν μ S hS hνS hTestν
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Subtype.val '' E j
  have hK (j : ℕ) : IsCompact (K j) := (E.isCompact j).image continuous_subtype_val
  have hKΩ (j : ℕ) : K j ⊆ Ω := by rintro z ⟨y,_,rfl⟩; exact y.property
  have hKmono : Monotone K := monotone_nat_of_le_succ (fun j => image_mono (E.subset_succ j))
  have hcover : ∀ᵐ z ∂volume.restrict Ω, ∃ j, z ∈ K j := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    obtain ⟨j,hj⟩ := E.exists_mem (⟨z,hz⟩ : Ω)
    exact ⟨j,⟨⟨z,hz⟩,hj,rfl⟩⟩
  let f : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j z => ENNReal.ofReal (‖G j z‖ ^ p.val)
  let g : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖H z‖ ^ p.val)
  have hfm (j : ℕ) : AEMeasurable (f j) (volume.restrict Ω) :=
    (((hv j).1.2.1.norm.aemeasurable.pow_const p.val).ennreal_ofReal)
  have hgm : AEMeasurable g (volume.restrict Ω) :=
    (hH.1.2.1.norm.aemeasurable.pow_const p.val).ennreal_ofReal
  have hsub (j : ℕ) : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂(volume.restrict Ω).restrict (K j),
        Tendsto (fun i => f (σ i) z) atTop (𝓝 (g z)) := by
    obtain ⟨_hmem,_hbound,_hval,_hgrad,hseq,_hrest⟩ := hlocal (K j) (hK j) (hKΩ j)
    obtain ⟨σ,hσ,hσlim⟩ := hseq
    refine ⟨σ,hσ,?_⟩
    rw [Measure.restrict_restrict_of_subset (hKΩ j)]
    filter_upwards [hσlim] with z hz
    have ht := (Real.continuous_rpow_const p.pos.le).continuousAt.tendsto.comp hz.norm
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hfinal := Wiener.Necessity.compact_source_mass_energy_exhaustion Ω hΩ ν μ S hS hνS hTestν
    (volume.restrict Ω) f g hfm hgm K (fun j => (hK j).measurableSet) hKmono
    hcover hsub a henergy
  have hμmass : μ S = μ univ := by
    have hae : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
    apply measure_congr
    filter_upwards [hae] with z hz
    exact propext (iff_of_true (hμS hz) (mem_univ z))
  have hfin : (∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume.restrict Ω) ≠ ⊤ :=
    ne_of_lt (hfinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμfinite))
  have hnonneg : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ ‖H z‖ ^ p.val :=
    Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hrealmeas : AEStronglyMeasurable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) :=
    (hH.1.2.1.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hrealmeas hnonneg hfin
  have hrealbound : (∫ z in Ω, ‖H z‖ ^ p.val) ≤ a * (μ S).toReal := by
    have hleft := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    have hright : ENNReal.ofReal (a * (μ S).toReal) = ENNReal.ofReal a * μ univ := by
      rw [ENNReal.ofReal_mul ha, hμmass, ENNReal.ofReal_toReal (ne_of_lt hμfinite)]
    have h := hfinal
    rw [← hleft, ← hright] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha ENNReal.toReal_nonneg)).mp h
  have hμunique : ∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u F ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ.val z) =
            ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μ := by
    obtain ⟨m,_hm,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ u (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hH))
    have hμprop : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        ∃ F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u F ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u F φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ :=
      ⟨hμloc,hμreg,H,hH.1.hasCoherentSpatialGradient,
        fun φ => ⟨(hμrep φ).1,(hμrep φ).2.2⟩⟩
    intro ρ hρloc hρreg hρ
    exact (huniq ρ ⟨hρloc,hρreg,hρ⟩).trans (huniq μ hμprop).symm
  exact ⟨H,μ,hH,hμloc,hμreg,(fun φ => ⟨(hμrep φ).1,(hμrep φ).2.2⟩),
    hμunique,hμS,hμfinite,hμmass,hMass,hfinal,hint,hrealbound⟩

end Wiener.Necessity
end

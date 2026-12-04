/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalEnergy
import PParabolic.Capacity.Limits.CompactPotentialEnergyPassage
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSourceEnergyParagraph
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Regularity.Upper.Energy.RawProfiles
import PParabolic.Regularity.Degenerate.ForcedOscillationAlgebra
import PParabolic.Equation.Weak.Testing.IntegralSections
import PParabolic.Analysis.UniformBoundInterpolation
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import PParabolic.Analysis.MovingTimeAverages
import Mathlib.MeasureTheory.Integral.Prod
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Analysis.EnergyDiagonal
import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A uniform energy bound on finite horizons applies to the same coherent
spatial gradient on the entire forward cylinder. -/
private theorem coherent_gradient_integrable_of_uniform_horizons
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioi b) u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioi b) u G)
    (C : ℝ) (hC : 0 ≤ C)
    (horizon : ∀ T : ℝ, b < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo b T) u H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (D ×ˢ Ioo b T)) ∧
      (∫ z in D ×ˢ Ioo b T, ‖H z‖ ^ p.val) ≤ C) :
    Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict (D ×ˢ Ioi b)) ∧
    (∫ z in D ×ˢ Ioi b, ‖G z‖ ^ p.val) ≤ C := by
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => D ×ˢ Ioo b T
  have hΩ : IsOpen Ω := hD.prod isOpen_Ioi
  have hQopen (T : ℝ) : IsOpen (Q T) := hD.prod isOpen_Ioo
  have hQsub (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hGQ (T : ℝ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono (hQsub T) le_rfl), ?_⟩
    intro E hE a c hac hc hs
    exact hG.2 E hE a c hac hc (hs.trans (hQsub T))
  have hlocalQ (T : ℝ) : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (Q T) u := by
    refine ⟨hlocal.1.mono_measure (Measure.restrict_mono (hQsub T) le_rfl), ?_⟩
    intro E hE a c hac hc hs
    exact hlocal.2 E hE a c hac hc (hs.trans (hQsub T))
  have hfinite (T : ℝ) (hT : b < T) :
      Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict (Q T)) ∧
      (∫ z in Q T, ‖G z‖ ^ p.val) ≤ C := by
    obtain ⟨H,hH,hHint,hHbound⟩ := horizon T hT
    obtain ⟨J,_,_,_,huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQopen T) u (hlocalQ T)
    have heq : G =ᵐ[volume.restrict (Q T)] H :=
      (huniq G (hGQ T).1 (hGQ T).2).1.symm.trans (huniq H hH.1 hH.2).1
    have hpow : (fun z => ‖G z‖ ^ p.val) =ᵐ[volume.restrict (Q T)]
        (fun z => ‖H z‖ ^ p.val) :=
      heq.mono fun _ hz => congrArg (fun v => ‖v‖ ^ p.val) hz
    exact ⟨hHint.congr hpow.symm, (integral_congr_ae hpow).le.trans hHbound⟩
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Ω
  let f : PParabolic.Space n × ℝ → ℝ := fun z => ‖G z‖ ^ p.val
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Q (b + (j : ℝ) + 1)
  have hKm (j : ℕ) : MeasurableSet (K j) := (hQopen _).measurableSet
  have hKsub (j : ℕ) : K j ⊆ Ω := hQsub _
  have hKmono : Monotone K := by
    intro i j hij z hz
    refine ⟨hz.1,hz.2.1,?_⟩
    have hh : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith [hz.2.2]
  have hcover : ∀ᵐ z ∂μ, ∃ j, z ∈ K j := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    obtain ⟨j,hj⟩ := exists_nat_gt (z.2 - b)
    refine ⟨j, hz.1, hz.2, ?_⟩
    change z.2 < b + (j : ℝ) + 1
    linarith
  have hfmeas : AEStronglyMeasurable f μ :=
    (hG.1.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hFmeas : AEMeasurable F μ := hfmeas.aemeasurable.ennreal_ofReal
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ f z :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hKbound (j : ℕ) : (∫⁻ z, F z ∂μ.restrict (K j)) ≤ ENNReal.ofReal C := by
    have hT : b < b + (j : ℝ) + 1 := by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith
    have hj := hfinite (b + (j : ℝ) + 1) hT
    have hmeasure : μ.restrict (K j) = volume.restrict (K j) := by
      exact Measure.restrict_restrict_of_subset (hKsub j)
    rw [hmeasure]
    have hi : Integrable f (volume.restrict (K j)) := hj.1
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    rw [← he]
    exact ENNReal.ofReal_le_ofReal hj.2
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j => (K j).indicator F
  have hqm (j : ℕ) : AEMeasurable (q j) μ := hFmeas.indicator (hKm j)
  have hqmono : ∀ z, Monotone (fun j => q j z) := by
    intro z i j hij
    by_cases hz : z ∈ K i
    · have hzj := hKmono hij hz
      simp [q,hz,hzj]
    · simp only [q,Set.indicator_of_notMem hz]
      exact bot_le
  have hqeq : (fun z => ⨆ j, q j z) =ᵐ[μ] F := by
    filter_upwards [hcover] with z hz
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : z ∈ K j <;> simp [q,hj]
    · obtain ⟨j,hj⟩ := hz
      exact le_iSup_of_le j (by simp [q,hj])
  have hfull : (∫⁻ z, F z ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ z, ⨆ j, q j z ∂μ := lintegral_congr_ae hqeq.symm
      _ = ⨆ j, ∫⁻ z, q j z ∂μ := lintegral_iSup' hqm (Eventually.of_forall hqmono)
      _ = ⨆ j, ∫⁻ z, F z ∂μ.restrict (K j) := by
        congr 1
        funext j
        exact lintegral_indicator (hKm j) F
      _ ≤ _ := iSup_le hKbound
  have hfin : (∫⁻ z, F z ∂μ) ≠ ⊤ :=
    ne_of_lt (hfull.trans_lt ENNReal.ofReal_lt_top)
  have hint : Integrable f μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hfmeas hnonneg hfin
  have hreal : (∫ z, f z ∂μ) ≤ C := by
    have he := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [← he] at hfull
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hfull
  exact ⟨hint,hreal⟩

/-- The literal smooth continuation reduction has one coherent gradient
with finite energy over the whole forward cylinder. -/
private theorem smooth_continuation_reduction_global_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) (hψS : tsupport ψ ⊆ S) :
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    let P : PParabolic.Space n × ℝ → ℝ := fun y =>
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ y).toReal
    ∃ (μ : Measure Ω) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ (Subtype.val ⁻¹' S) < ⊤ ∧
      Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖G y‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' S)).toReal := by
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let P : PParabolic.Space n × ℝ → ℝ := fun y => (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ y).toReal
  obtain ⟨hP,μ,hμ,_huniq⟩ := PParabolic.Capacity.Internal.Necessity.smooth_continuation_reduction_energy hn p hp R b a hR ha
    ψ hψ hcψ hsψ hbψ S hS hSΩ hψS
  obtain ⟨hμloc,hμreg,⟨G,hG,hrep⟩,hμfin,horizon⟩ := hμ
  have hC : 0 ≤ a * (μ (Subtype.val ⁻¹' S)).toReal :=
    mul_nonneg ha ENNReal.toReal_nonneg
  have hglobal := coherent_gradient_integrable_of_uniform_horizons p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) b P G hP.1 hG
    (a * (μ (Subtype.val ⁻¹' S)).toReal) hC horizon
  exact ⟨μ,G,hμloc,hμreg,hG,hrep,hμfin,hglobal.1,hglobal.2⟩

/-- The named continuation potential identified with the literal smooth
reduction has a single coherent gradient with finite full-cylinder energy. -/
private theorem smooth_continuation_potential_global_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) (hψS : tsupport ψ ⊆ S)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y = (U y : EReal)) :
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    PParabolic.IsWeakSupersolution p Ω U ∧
    ∃ (μ : Measure Ω) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ (Subtype.val ⁻¹' S) < ⊤ ∧
      Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ y in Ω, ‖G y‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' S)).toReal := by
  dsimp only
  obtain ⟨hWeak,μ,hμ,_huniq⟩ := PParabolic.Capacity.Internal.Necessity.smooth_continuation_potential_energy hn p hp R b a hR ha
    ψ hψ hcψ hsψ hbψ S hS hSΩ hψS U hU
  obtain ⟨hμloc,hμreg,⟨G,hG,hrep⟩,hμfin,horizon⟩ := hμ
  have hC : 0 ≤ a * (μ (Subtype.val ⁻¹' S)).toReal :=
    mul_nonneg ha ENNReal.toReal_nonneg
  have hglobal := coherent_gradient_integrable_of_uniform_horizons p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) b U G hWeak.1 hG
    (a * (μ (Subtype.val ⁻¹' S)).toReal) hC horizon
  exact ⟨hWeak,μ,G,hμloc,hμreg,hG,hrep,hμfin,hglobal.1,hglobal.2⟩

/-- A bounded supersolution limit retains a uniform global gradient-energy
bound, using the local almost-everywhere gradient subsequences on a compact
exhaustion. -/
private theorem bounded_supersolution_uniform_global_energy_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (a : ℝ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSupersolutionWith p Ω (v j) (G j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ v j z ∧ v j z ≤ a)
    (hlim : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (C : ℝ) (hC : 0 ≤ C)
    (henergy : ∀ j, Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖G j z‖ ^ p.val) ≤ C) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p Ω u H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖H z‖ ^ p.val) ≤ C := by
  classical
  obtain ⟨H,hH,hlocal,_hrest⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ a v G u hv hb hlim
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
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Ω
  let f : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j z => ENNReal.ofReal (‖G j z‖ ^ p.val)
  let g : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖H z‖ ^ p.val)
  have hfm (j : ℕ) : AEMeasurable (f j) μ :=
    (((hv j).1.2.1.norm.aemeasurable.pow_const p.val).ennreal_ofReal)
  have hgm : AEMeasurable g μ :=
    (hH.1.2.1.norm.aemeasurable.pow_const p.val).ennreal_ofReal
  have hfbound (j : ℕ) : (∫⁻ z, f j z ∂μ) ≤ ENNReal.ofReal C := by
    have he := ofReal_integral_eq_lintegral_ofReal (henergy j).1
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    rw [← he]
    exact ENNReal.ofReal_le_ofReal (henergy j).2
  have hKbound (j : ℕ) : (∫⁻ z, g z ∂μ.restrict (K j)) ≤ ENNReal.ofReal C := by
    obtain ⟨_hmem,_hbound,_hval,_hgrad,hseq,_hrest⟩ := hlocal (K j) (hK j) (hKΩ j)
    obtain ⟨σ,_hσ,hσlim⟩ := hseq
    have hconv : ∀ᵐ z ∂μ.restrict (K j),
        Tendsto (fun i => f (σ i) z) atTop (𝓝 (g z)) := by
      rw [Measure.restrict_restrict_of_subset (hKΩ j)]
      filter_upwards [hσlim] with z hz
      have ht := (Real.continuous_rpow_const p.pos.le).continuousAt.tendsto.comp hz.norm
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hfatou : (∫⁻ z, g z ∂μ.restrict (K j)) ≤
        liminf (fun i => ∫⁻ z, f (σ i) z ∂μ.restrict (K j)) atTop := by
      calc
        _ = ∫⁻ z, liminf (fun i => f (σ i) z) atTop ∂μ.restrict (K j) :=
          lintegral_congr_ae (hconv.mono fun _ hz => hz.liminf_eq.symm)
        _ ≤ _ := lintegral_liminf_le' (fun i => (hfm (σ i)).mono_measure Measure.restrict_le_self)
    calc
      _ ≤ liminf (fun i => ∫⁻ z, f (σ i) z ∂μ.restrict (K j)) atTop := hfatou
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le'
        (Eventually.of_forall fun i =>
          (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hfbound (σ i))).frequently
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j => (K j).indicator g
  have hqm (j : ℕ) : AEMeasurable (q j) μ := hgm.indicator (hK j).measurableSet
  have hqmono : ∀ z, Monotone (fun j => q j z) := by
    intro z i j hij
    by_cases hz : z ∈ K i
    · have hzj := hKmono hij hz
      simp [q,hz,hzj]
    · simp only [q,Set.indicator_of_notMem hz]
      exact bot_le
  have hqeq : (fun z => ⨆ j, q j z) =ᵐ[μ] g := by
    filter_upwards [hcover] with z hz
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : z ∈ K j <;> simp [q,hj]
    · obtain ⟨j,hj⟩ := hz
      exact le_iSup_of_le j (by simp [q,hj])
  have hfull : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ z, ⨆ j, q j z ∂μ := lintegral_congr_ae hqeq.symm
      _ = ⨆ j, ∫⁻ z, q j z ∂μ := lintegral_iSup' hqm (Eventually.of_forall hqmono)
      _ = ⨆ j, ∫⁻ z, g z ∂μ.restrict (K j) := by
        congr 1
        funext j
        exact lintegral_indicator (hK j).measurableSet g
      _ ≤ _ := iSup_le hKbound
  have hfin : (∫⁻ z, g z ∂μ) ≠ ⊤ := ne_of_lt (hfull.trans_lt ENNReal.ofReal_lt_top)
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ ‖H z‖ ^ p.val :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hmeas : AEStronglyMeasurable (fun z => ‖H z‖ ^ p.val) μ :=
    (hH.1.2.1.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hfin
  have hreal : (∫ z in Ω, ‖H z‖ ^ p.val) ≤ C := by
    have he := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [← he] at hfull
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hfull
  exact ⟨H,hH,hint,hreal⟩

/-- The canonical compact potential has a coherent spatial gradient with
finite p-energy on its complete source continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_gradient_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let PE : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle,
    hraw,hrawAE,hEnergy,_hrest⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_source_energy_paragraph hn p hp d
  obtain ⟨B,hB,hEnergy⟩ := hEnergy
  have hweak (j : ℕ) : PParabolic.IsWeakSupersolution p Ω (U j) := (hdata j).2.1
  have hBounds (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ d.height := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨((hdata j).2.2.1 z hz).1,((hdata j).2.2.1 z hz).2.1⟩
  have hEach (j : ℕ) : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p Ω (U j) G ∧
      Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖G z‖ ^ p.val) ≤ d.height * B := by
    obtain ⟨μ,hμloc,hμreg,⟨G,hG,hrep⟩,_hunique,hμbound,horizon⟩ := hEnergy j
    have hmass : (μ (Subtype.val ⁻¹' S)).toReal ≤ B := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμbound
      simpa only [ENNReal.toReal_ofReal hB] using h
    have hC : 0 ≤ d.height * (μ (Subtype.val ⁻¹' S)).toReal :=
      mul_nonneg d.height_pos.le ENNReal.toReal_nonneg
    have horizon' (T : ℝ) (hT : d.bottom < T) :
        ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T) (U j) H ∧
          Integrable (fun z => ‖H z‖ ^ p.val)
            (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)) ∧
          (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H z‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal := by
      obtain ⟨H,hcoh,hint,hbound,_hrest⟩ := horizon T hT
      exact ⟨H,hcoh,hint,hbound⟩
    have hglobal := Wiener.Necessity.coherent_gradient_integrable_of_uniform_horizons p
      (PParabolic.euclideanBall d.radius) (PParabolic.Analysis.isOpen_euclideanBall d.radius) d.bottom
      (U j) G (hweak j).1 hG (d.height * (μ (Subtype.val ⁻¹' S)).toReal) hC horizon'
    have hrawG : PParabolic.IsWeakSupersolutionWith p Ω (U j) G := by
      refine ⟨PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy (hweak j).1.1 hG, ?_⟩
      intro φ hφ
      obtain ⟨J,hJ,hsign⟩ := (hweak j).2
      have heq := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p Ω hΩ
        (U j) (hweak j).1 J G hJ hG φ
      rw [← heq]
      exact hsign φ hφ
    refine ⟨G,hrawG,hglobal.1,?_⟩
    exact hglobal.2.trans (mul_le_mul_of_nonneg_left hmass d.height_pos.le)
  choose G hRaw hGint hGbound using hEach
  have hAntitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hmono j z hz
  have hBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : BddBelow (Set.range fun j => U j z) := by
    refine ⟨0,?_⟩
    rintro y ⟨j,rfl⟩
    exact ((hdata j).2.2.1 z hz).1
  have hCastInf (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = ⨅ j, (U j z : EReal) := by
    apply le_antisymm
    · exact le_iInf fun j => EReal.coe_le_coe_iff.mpr (csInf_le (hBdd z hz) ⟨j,rfl⟩)
    · apply le_of_not_gt
      intro hgt
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hgt
      have hcle : c ≤ sInf (Set.range fun j => U j z) := by
        apply le_csInf (Set.range_nonempty fun j => U j z)
        rintro y ⟨j,rfl⟩
        exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ j))
      exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)
  have hPcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : ((P z : ℝ) : EReal) = PE z := by
    have hbound : 0 ≤ PE z ∧ PE z ≤ (d.height : EReal) := by
      simpa only [PE,PParabolic.Capacity.reducedContinuation] using
        (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
    dsimp [P]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hbound.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbound.1))
  have hLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => U j z) atTop (𝓝 (P z)) := by
    filter_upwards [hrawAE,ae_restrict_mem hΩ.measurableSet] with z hlim hz
    have hrealEq : sInf (Set.range fun j => U j z) = P z := by
      have hcast : ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = (P z : EReal) := by
        calc
          _ = ⨅ j, (U j z : EReal) := hCastInf z hz
          _ = PE z := hlim
          _ = (P z : EReal) := (hPcast z hz).symm
      exact_mod_cast hcast
    have hseq := tendsto_atTop_ciInf (hAntitone z hz) (hBdd z hz)
    have hrealEq' : (⨅ j, U j z) = P z := by
      change sInf (Set.range fun j => U j z) = P z
      exact hrealEq
    rw [hrealEq'] at hseq
    exact hseq
  obtain ⟨H,hH,hHint,_hHbound⟩ := Wiener.Necessity.bounded_supersolution_uniform_global_energy_limit
    hn p Ω hΩ d.height U G P hRaw hBounds hLimitAE (d.height*B)
    (mul_nonneg d.height_pos.le hB) (fun j => ⟨hGint j,hGbound j⟩)
  exact ⟨H,hH,hHint⟩

/-- Both literal compact potentials used in height comparison have coherent
gradients of finite p-energy on their common full continuation cylinder. -/
private theorem compactPotential_height_actual_global_gradient_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∃ HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne HOne ∧
      Integrable (fun z => ‖HOne z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda HLambda ∧
      Integrable (fun z => ‖HLambda z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  obtain ⟨HOne,hOne,hOneInt⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_gradient_energy hn p (Or.inr hp) dOne
  obtain ⟨HLambda,hLambda,hLambdaInt⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_gradient_energy hn p (Or.inr hp) dLambda
  exact ⟨HOne,HLambda,hOne,hOneInt,hLambda,hLambdaInt⟩

/-- A zero-trace profile representing an actual raw source has exactly the
source's coherent gradient on almost every finite-horizon spatial slice. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo b T) u H)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hwval : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u H ∧
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => H (x,t) := by
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t.val)
  have hwtime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hw
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp' hwtime
  obtain ⟨V,G,hE,hsections⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile hD hb z hz
  have hwTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hwval
  have hVsectionsTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[volume.restrict D] fun x => u (x,t.val) := by
    filter_upwards [hsections,hwTime] with t hs ht
    exact hs.1.trans ht
  have hVsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => V (x,t)) =ᵐ[volume.restrict D] fun x => u (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hVsectionsTime
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have huMeas : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hmeasure]
    exact hraw.1
  have hVeq : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] u :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hE.value_memLp.aestronglyMeasurable huMeas hVsections
  have hE' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) hVeq EventuallyEq.rfl)
  have hGcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo b T) u G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen (hE := hE')).coherent
  have hQopen : IsOpen (D ×ˢ Ioo b T) := hD.prod isOpen_Ioo
  obtain ⟨J,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p
    hQopen u hraw.localBochnerSobolev
  have hGeq : G =ᵐ[volume.restrict (D ×ˢ Ioo b T)] H :=
    (huniq G hGcoh.1 hGcoh.2).1.symm.trans (huniq H hraw.coherent.1 hraw.coherent.2).1
  have hGeq' : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] H := by simpa only [hmeasure] using hGeq
  have hGsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => G (x,t)) =ᵐ[volume.restrict D] fun x => H (x,t) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hGeq'
  have hwgradTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x,t.val)) =ᵐ[volume.restrict D]
        ((w t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hsections] with t ht
    exact ht.2
  have hwgrad : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => G (x,t)) =ᵐ[volume.restrict D]
        ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hwgradTime
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE') EventuallyEq.rfl hGeq'), ?_⟩
  filter_upwards [hwgrad,hGsections] with t hgw hgh
  exact hgw.symm.trans hgh

/-- The canonical compact potential's finite-horizon zero-trace profiles
represent the same single full-future gradient of finite p-energy. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      ∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => P (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => H (x,t)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T P H := by
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  obtain ⟨H,hRaw,hInt⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_gradient_energy hn p hp d
  refine ⟨H,hRaw,hInt,?_⟩
  intro T hT
  obtain ⟨w,hw,hwval⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace hn p hp d T hT
  have hQΩ : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T ⊆ Ω :=
    fun _ hz => ⟨hz.1,hz.2.1⟩
  have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T) P H := by
    refine ⟨hRaw.1.1.mono_measure (Measure.restrict_mono hQΩ le_rfl),
      hRaw.1.2.1.mono_measure (Measure.restrict_mono hQΩ le_rfl),?_⟩
    intro D hD hDc a c hac hsub
    exact hRaw.1.2.2 D hD hDc a c hac (hsub.trans hQΩ)
  obtain ⟨hFull,hGrad⟩ := PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient p
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius) P H hrawQ w hw hwval
  exact ⟨w,hw,hwval,hGrad,hFull⟩

/-- An integrable family of zero-trace profiles may be integrated in time:
the literal pointwise time integrals of the value and gradient remain a weak
spatial-gradient pair. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.zeroTrace_integral_of_raw_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    (w : α → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : Integrable w ν)
    (u : PParabolic.Space n × α → ℝ) (G : PParabolic.Space n × α → PParabolic.HilbertVec n)
    (hu : Integrable u ((volume.restrict D).prod ν))
    (hG : Integrable G ((volume.restrict D).prod ν))
    (hsec : ∀ᵐ t ∂ν,
      (((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)) ∧
      (((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => G (x,t))) :
    ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      W = ∫ t, w t ∂ν ∧
      (((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => ∫ t, u (x,t) ∂ν)) ∧
      (((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => ∫ t, G (x,t) ∂ν)) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => ∫ t, u (x,t) ∂ν)
        (fun x i => (∫ t, G (x,t) ∂ν) i) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let Lval : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] Lp ℝ p.q (volume.restrict D) :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let Lgrad : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    (WithLp.sndL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL
  have hval (X : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : Lval X = X.val.fst := rfl
  have hgrad (X : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : Lgrad X = X.val.snd := rfl
  let W : PParabolic.FunctionSpaces.ZeroTraceClass p hD := ∫ t, w t ∂ν
  have hvalInt : Integrable (fun t => (w t).val.fst) ν := by
    simpa only [hval] using Lval.integrable_comp hw
  have hgradInt : Integrable (fun t => (w t).val.snd) ν := by
    simpa only [hgrad] using Lgrad.integrable_comp hw
  have hvalAvg : W.val.fst = ∫ t, (w t).val.fst ∂ν := by
    have h := (Lval.integral_comp_comm hw).symm
    simpa only [hval,W] using h
  have hgradAvg : W.val.snd = ∫ t, (w t).val.snd ∂ν := by
    have h := (Lgrad.integral_comp_comm hw).symm
    simpa only [hgrad,W] using h
  have hvalSections := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_Lp_sections p hu hvalInt
    (hsec.mono fun _ hs => hs.1)
  have hgradSections := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_Lp_sections p hG hgradInt
    (hsec.mono fun _ hs => hs.2)
  have hvalAE : (W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      fun x => ∫ t, u (x,t) ∂ν := (Lp.ext_iff.mp hvalAvg).trans hvalSections
  have hgradAE : (W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      fun x => ∫ t, G (x,t) ∂ν := (Lp.ext_iff.mp hgradAvg).trans hgradSections
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D (W.val.fst : PParabolic.Space n → ℝ)
      (fun x i => W.val.snd x i) := PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD W.property
  refine ⟨W,rfl,hvalAE,hgradAE,?_⟩
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hweak) hvalAE)
  intro i
  exact hgradAE.mono fun _ hx => congrArg (fun v : PParabolic.HilbertVec n => v i) hx

private theorem integrableOn_future_exp_base {τ : ℝ} (hτ : 0 < τ) (b : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s / τ)) (Ioi b) := by
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / τ)) atTop (𝓝 0) := by
    have hm : Tendsto (fun s : ℝ => τ⁻¹ * s) atTop atTop :=
      (tendsto_id.const_mul_atTop (inv_pos.mpr hτ))
    have heq : (fun s : ℝ => Real.exp (-s / τ)) =
        (fun s => Real.exp (-(τ⁻¹ * s))) := by
      funext s
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have ht' : Tendsto (fun s : ℝ => -τ * Real.exp (-s / τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (-τ)
  apply integrableOn_Ioi_deriv_of_nonneg (g := fun s => -τ * Real.exp (-s / τ))
    (l := 0) ?_ ?_ (fun s _ => (Real.exp_pos _).le) ht'
  · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).continuousWithinAt)
  · intro s _
    have hd := ((Real.hasDerivAt_exp (-s/τ)).comp s
      ((hasDerivAt_id s).neg.div_const τ)).const_mul (-τ)
    have htau : τ ≠ 0 := ne_of_gt hτ
    have hd' : HasDerivAt (fun s : ℝ => -τ * Real.exp (-s / τ))
        (-τ * (Real.exp (-s / τ) * (-1 / τ))) s := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq] using hd
    convert hd' using 1
    field_simp

/-- A global p-energy field is integrable against every actual forward
exponential kernel on a finite-volume spatial region. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hbD : Bornology.IsBounded D) (b : ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsm : AEStronglyMeasurable H (volume.restrict (D ×ˢ Ioi b)))
    (hInt : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (D ×ˢ Ioi b)))
    {τ t : ℝ} (hτ : 0 < τ) (hbt : b ≤ t) :
    Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • H z)
      ((volume.restrict D).prod (volume.restrict (Ioi t))) := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioi t)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  have heq (s : ℝ) : k s = τ⁻¹ * Real.exp (t/τ) * Real.exp (-s/τ) := by
    dsimp [k]
    calc
      τ⁻¹ * Real.exp ((t-s)/τ) = τ⁻¹ * Real.exp (t/τ + -s/τ) := by congr 2; ring
      _ = τ⁻¹ * Real.exp (t/τ) * Real.exp (-s/τ) := by rw [Real.exp_add]; ring
  have hkInt : Integrable k ν := by
    have hi := (Wiener.Necessity.integrableOn_future_exp_base hτ t).const_mul (τ⁻¹ * Real.exp (t/τ))
    exact hi.congr (Eventually.of_forall fun s => (heq s).symm)
  have hkBound : ∀ᵐ s ∂ν, ‖k s‖ ≤ τ⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have ha : (t-s)/τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) hτ.le
    have he : Real.exp ((t-s)/τ) ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ha
    have hpos : 0 < k s := mul_pos (inv_pos.mpr hτ) (Real.exp_pos _)
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    dsimp only [k]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_pos.mpr hτ).le
  have hkPow := PParabolic.Analysis.Internal.integrable_norm_rpow_of_ae_norm_le p.dual.one_lt.le hkInt.norm hkBound
  have hkLp : MemLp k p.dual.q ν := by
    apply (integrable_norm_rpow_iff hkInt.aestronglyMeasurable p.dual.q_ne_zero
      p.dual.q_lt_top.ne).mp
    simpa only [p.dual.q_toReal] using hkPow
  have hHlp : MemLp H p.q (volume.restrict (D ×ˢ Ioi b)) := by
    apply (integrable_norm_rpow_iff hsm p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hInt
  have hsub : D ×ˢ Ioi t ⊆ D ×ˢ Ioi b := fun _ hz => ⟨hz.1,hbt.trans_lt hz.2⟩
  have hm : μx.prod ν ≤ volume.restrict (D ×ˢ Ioi b) := by
    dsimp only [μx,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact Measure.restrict_mono hsub le_rfl
  have hHprod : MemLp H p.q (μx.prod ν) := hHlp.mono_measure hm
  have hkProd : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.dual.q (μx.prod ν) :=
    hkLp.comp_snd μx
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hnorm := hHprod.norm.integrable_mul hkProd.norm
  have hsmul : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => k z.2 • H z) (μx.prod ν) :=
    hkProd.aestronglyMeasurable.smul hHprod.aestronglyMeasurable
  apply hnorm.mono' hsmul
  filter_upwards with z
  simp only [norm_smul,Pi.mul_apply,mul_comm]
  exact le_rfl

/-- The actual compact-potential gradient has both full-future p-energy and
an integrable literal exponential tail; its finite-horizon zero-trace profiles
represent that same gradient. -/
private theorem compactPotential_actual_exponential_gradient_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • H z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t)))) ∧
      ∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => P (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => H (x,t)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T P H := by
  dsimp only
  obtain ⟨H,hRaw,hInt,hprofiles⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p hp d
  refine ⟨H,hRaw,hInt,?_,hprofiles⟩
  intro τ t hτ ht
  exact PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom H hRaw.1.2.1 hInt hτ ht.le

/-- A bounded source value is genuinely integrable against the literal
forward exponential kernel on the full future cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) (b A : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (hbound : ∀ z ∈ D ×ˢ Ioi b, |u z| ≤ A)
    {τ t : ℝ} (hτ : 0 < τ) (hbt : b ≤ t) :
    Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) * u z)
      ((volume.restrict D).prod (volume.restrict (Ioi t))) := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioi t)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  have heq (s : ℝ) : k s = τ⁻¹ * Real.exp (t/τ) * Real.exp (-s/τ) := by
    dsimp [k]
    calc
      τ⁻¹ * Real.exp ((t-s)/τ) = τ⁻¹ * Real.exp (t/τ + -s/τ) := by congr 2; ring
      _ = τ⁻¹ * Real.exp (t/τ) * Real.exp (-s/τ) := by rw [Real.exp_add]; ring
  have hkInt : Integrable k ν := by
    have hi := (Wiener.Necessity.integrableOn_future_exp_base hτ t).const_mul (τ⁻¹ * Real.exp (t/τ))
    exact hi.congr (Eventually.of_forall fun s => (heq s).symm)
  have hsub : D ×ˢ Ioi t ⊆ D ×ˢ Ioi b := fun _ hz => ⟨hz.1,hbt.trans_lt hz.2⟩
  have hm : μx.prod ν ≤ volume.restrict (D ×ˢ Ioi b) := by
    dsimp only [μx,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact Measure.restrict_mono hsub le_rfl
  have humeas := hu.mono_measure hm
  have hkcont : Continuous k :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id |>.div_const τ))
  have hweighted : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => k z.2 * u z) (μx.prod ν) :=
    (hkcont.comp continuous_snd).aestronglyMeasurable.mul humeas
  have hdom : Integrable (fun z : PParabolic.Space n × ℝ => A * k z.2) (μx.prod ν) := by
    have hi := (integrable_const A : Integrable (fun _ : PParabolic.Space n => A) μx).mul_prod hkInt
    simpa only [Pi.mul_apply] using hi
  have hmem : ∀ᵐ z ∂μx.prod ν, z ∈ D ×ˢ Ioi t := by
    dsimp only [μx,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ae_restrict_mem (hD.prod isOpen_Ioi).measurableSet
  apply hdom.mono' hweighted
  filter_upwards [hmem] with z hz
  have huA := hbound z (hsub hz)
  have hk0 : 0 ≤ k z.2 := mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
  change ‖k z.2 * u z‖ ≤ A * k z.2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk0]
  exact (mul_le_mul_of_nonneg_left huA hk0).trans_eq (mul_comm _ _)

/-- The literal full-future exponential integral commutes with the weak
spatial gradient of a bounded source with finite global gradient energy. -/
private theorem exponential_future_weak_gradient {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) (b A : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioi b)))
    (hbound : ∀ z ∈ D ×ˢ Ioi b, |u z| ≤ A)
    (hH : AEStronglyMeasurable H (volume.restrict (D ×ˢ Ioi b)))
    (hInt : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (D ×ˢ Ioi b)))
    (hE : ∀ T : ℝ, b < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u H)
    {τ t : ℝ} (hτ : 0 < τ) (hbt : b < t) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => τ⁻¹ * ∫ s in Ioi t, u (x,s) * Real.exp ((t-s)/τ))
      (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • H (x,s)) i) := by
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioi t)
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  let V : PParabolic.Space n × ℝ → ℝ := fun z => k z.2 * u z
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => k z.2 • H z
  have hV : Integrable V (μx.prod ν) :=
    PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable D hD hbD b A u hu hbound hτ hbt.le
  have hG : Integrable G (μx.prod ν) :=
    PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p D hbD b H hH hInt hτ hbt.le
  let Tseq : ℕ → ℝ := fun j => b + (j : ℝ) + 1
  have hTseq (j : ℕ) : b < Tseq j := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    dsimp [Tseq]
    linarith
  have hUnion : (⋃ j : ℕ, Ioo b (Tseq j)) = Ioi b := by
    ext s
    constructor
    · intro hs
      obtain ⟨j,hj⟩ := mem_iUnion.mp hs
      exact hj.1
    · intro hs
      obtain ⟨j,hj⟩ := exists_nat_gt (s-b)
      apply mem_iUnion.mpr
      refine ⟨j,hs,?_⟩
      dsimp [Tseq]
      linarith
  have hWeak : ∀ᵐ s ∂volume.restrict (Ioi b),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,s)) (fun x i => H (x,s) i) := by
    rw [← hUnion]
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro j
    exact (hE (Tseq j) (hTseq j)).weakGradient
  have hνle : ν ≤ volume.restrict (Ioi b) :=
    Measure.restrict_mono (fun _ hs => hbt.trans hs) le_rfl
  have hWeakν : ∀ᵐ s ∂ν,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,s)) (fun x i => H (x,s) i) :=
    hWeak.filter_mono (ae_mono hνle)
  have hValue (x : PParabolic.Space n) : (∫ s, V (x,s) ∂ν) =
      τ⁻¹ * ∫ s in Ioi t, u (x,s) * Real.exp ((t-s)/τ) := by
    calc
      _ = ∫ s, τ⁻¹ * (u (x,s) * Real.exp ((t-s)/τ)) ∂ν := by
        apply integral_congr_ae
        filter_upwards with s
        dsimp [V,k]
        ring
      _ = _ := integral_const_mul _ _
  have hWeakIntegral : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => ∫ s, V (x,s) ∂ν)
      (fun x i => (∫ s, G (x,s) ∂ν) i) := by
    intro i φ hφ hcφ hφD
    let dφ : PParabolic.Space n → ℝ := fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hdcont : Continuous dφ :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdcompact : HasCompactSupport dφ := hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)
    obtain ⟨Cd,hCd⟩ := hdcont.norm.bddAbove_range_of_hasCompactSupport hdcompact.norm
    obtain ⟨Cφ,hCφ⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
    have hdtop : MemLp (fun z : PParabolic.Space n × ℝ => dφ z.1) ∞ (μx.prod ν) :=
      memLp_top_of_bound (hdcont.comp continuous_fst).aestronglyMeasurable Cd
        (Eventually.of_forall fun z => hCd (mem_range_self z.1))
    have hφtop : MemLp (fun z : PParabolic.Space n × ℝ => φ z.1) ∞ (μx.prod ν) :=
      memLp_top_of_bound (hφ.continuous.comp continuous_fst).aestronglyMeasurable Cφ
        (Eventually.of_forall fun z => hCφ (mem_range_self z.1))
    have hVtest : Integrable (fun z : PParabolic.Space n × ℝ => V z * dφ z.1) (μx.prod ν) := by
      apply (hV.mul_of_top_right hdtop).congr
      filter_upwards with z
      simp only [Pi.mul_apply,mul_comm]
    let L : PParabolic.HilbertVec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    have hGcoord : Integrable (fun z : PParabolic.Space n × ℝ => (G z) i) (μx.prod ν) := by
      simpa only [L,PiLp.proj_apply] using L.integrable_comp hG
    have hGtest : Integrable (fun z : PParabolic.Space n × ℝ => (G z) i * φ z.1) (μx.prod ν) := by
      apply (hGcoord.mul_of_top_right hφtop).congr
      filter_upwards with z
      simp only [Pi.mul_apply,mul_comm]
    have htime : ∀ᵐ s ∂ν,
        (∫ x, V (x,s) * dφ x ∂μx) = -(∫ x, (G (x,s)) i * φ x ∂μx) := by
      filter_upwards [hWeakν] with s hs
      have hsource := hs i φ hφ hcφ hφD
      have hl : (∫ x, V (x,s) * dφ x ∂μx) =
          k s * ∫ x, u (x,s) * dφ x ∂μx := by
        simp_rw [V,mul_assoc,integral_const_mul]
      have hr : (∫ x, (G (x,s)) i * φ x ∂μx) =
          k s * ∫ x, H (x,s) i * φ x ∂μx := by
        simp only [G,PiLp.smul_apply,smul_eq_mul]
        simp_rw [mul_assoc,integral_const_mul]
      change (∫ x, u (x,s) * dφ x ∂μx) =
        -(∫ x, H (x,s) i * φ x ∂μx) at hsource
      rw [hl,hr,hsource]
      ring
    have hcoord : ∀ᵐ x ∂μx,
        (∫ s, G (x,s) ∂ν) i = ∫ s, (G (x,s)) i ∂ν := by
      filter_upwards [hG.prod_right_ae] with x hx
      simpa only [L,PiLp.proj_apply] using (L.integral_comp_comm hx).symm
    change (∫ x, (∫ s, V (x,s) ∂ν) * dφ x ∂μx) =
      -(∫ x, (∫ s, G (x,s) ∂ν) i * φ x ∂μx)
    calc
      _ = ∫ x, ∫ s, V (x,s) * dφ x ∂ν ∂μx := by
        apply integral_congr_ae
        filter_upwards with x
        exact (integral_mul_const _ _).symm
      _ = ∫ s, ∫ x, V (x,s) * dφ x ∂μx ∂ν := integral_integral_swap hVtest
      _ = -(∫ s, ∫ x, (G (x,s)) i * φ x ∂μx ∂ν) := by
        rw [← integral_neg]
        exact integral_congr_ae htime
      _ = -(∫ x, ∫ s, (G (x,s)) i * φ x ∂ν ∂μx) :=
        congrArg Neg.neg (integral_integral_swap hGtest).symm
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hcoord] with x hx
        rw [hx,integral_mul_const]
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hWeakIntegral) (Eventually.of_forall hValue))
  intro i
  exact EventuallyEq.rfl

/-- The literal full-future exponential average of the canonical compact
potential has the literal exponential average of its own coherent gradient
as weak spatial gradient. -/
private theorem compactPotential_actual_exponential_weak_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) * P z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t))) ∧
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • H z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t))) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, P (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • H (x,s)) i)) ∧
      ∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => P (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
              fun x => H (x,t)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T P H := by
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  obtain ⟨H,hRaw,hInt,hprofiles⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p hp d
  have hsource := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hbound : ∀ z ∈ Ω, |P z| ≤ d.height := by
    intro z hz
    have h := hsource.2.2.1 ⟨z,hz⟩
    rw [abs_of_nonneg h.1]
    exact h.2
  have hE (T : ℝ) (hT : d.bottom < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T P H := by
    obtain ⟨_w,_hw,_hval,_hgrad,hEnergy⟩ := hprofiles T hT
    exact hEnergy
  refine ⟨H,hRaw,hInt,?_,hprofiles⟩
  intro τ t hτ ht
  have hv := PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom d.height P hRaw.1.1 hbound hτ ht.le
  have hg := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom H hRaw.1.2.1 hInt hτ ht.le
  have hw := exponential_future_weak_gradient p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom d.height P H hRaw.1.1 hbound hRaw.1.2.1 hInt hE hτ ht
  exact ⟨hv,hg,hw⟩

/-- Scaling one finite-slab energy field and subtracting another preserves
the literal value and gradient energy carriers. -/
private theorem hasEnergyOn_scaled_sub {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) {b T : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v H) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun z => c * u z - v z) (fun z => c • G z - H z) := by
  refine ⟨(hu.value_memLp.const_mul c).sub hv.value_memLp,
    (hu.gradient_memLp.const_smul c).sub hv.gradient_memLp, ?_⟩
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hu.value_memLp, PParabolic.Analysis.Internal.ae_memLp_sections p hv.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hu.gradient_memLp, PParabolic.Analysis.Internal.ae_memLp_sections p hv.gradient_memLp,
    hu.weakGradient,hv.weakGradient] with t hut hvt hGt hHt hwu hwv
  have hscale : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => c * u (x,t))
      (fun x i => c * G (x,t) i) := by
    simpa only [smul_eq_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul c hwu
  have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -v (x,t)) (fun x i => -(H (x,t)) i) := by
    simpa only [smul_eq_mul,neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hwv
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p (hut.const_mul c) hvt.neg
    (fun i => (hGt.eval_piLp i).const_mul c) (fun i => (hHt.eval_piLp i).neg) hscale hneg
  simpa only [Pi.neg_apply,sub_eq_add_neg,PiLp.add_apply,PiLp.neg_apply,
    PiLp.smul_apply,smul_eq_mul] using hsum

/-- A constant scaling preserves finite-cylinder value and gradient energy. -/
private theorem hasEnergyOn_const_mul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun z => c * u z) (fun z => c • G z) := by
  refine ⟨hu.value_memLp.const_mul c,hu.gradient_memLp.const_smul c,?_⟩
  filter_upwards [hu.weakGradient] with t ht
  simpa only [smul_eq_mul,PiLp.smul_apply] using PParabolic.FunctionSpaces.Internal.weakGradient_smul c ht

/-- Both source test fields have the literal forward exponential averages
of their actual spatial gradients as weak spatial gradients. -/
private theorem compactPotential_height_exponential_test_gradients
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let phiOne : PParabolic.Space n × ℝ → ℝ := fun z => -lambda * q z
    ∃ HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne HOne ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda HLambda ∧
      let QGrad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => lambda • HOne z - HLambda z
      let PhiGrad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => (-lambda) • QGrad z
      ∀ τ t : ℝ, 0 < τ → d.bottom < t →
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) * q z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t))) ∧
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • QGrad z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t))) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, q (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • QGrad (x,s)) i) ∧
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) * phiOne z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t))) ∧
        Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • PhiGrad z)
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi t))) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, phiOne (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • PhiGrad (x,s)) i) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let phiOne : PParabolic.Space n × ℝ → ℝ := fun z => -lambda * q z
  obtain ⟨HOne,hOne,hOneInt,hOneProfiles⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p (Or.inr hp) dOne
  obtain ⟨HLambda,hLambda,hLambdaInt,hLambdaProfiles⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p (Or.inr hp) dLambda
  let QGrad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => lambda • HOne z - HLambda z
  let PhiGrad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => (-lambda) • QGrad z
  have hOneLp : MemLp HOne p.q (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff hOne.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hOneInt
  have hLambdaLp : MemLp HLambda p.q (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff hLambda.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hLambdaInt
  have hQLp : MemLp QGrad p.q (volume.restrict Ω) := (hOneLp.const_smul lambda).sub hLambdaLp
  have hQInt : Integrable (fun z => ‖QGrad z‖ ^ p.val) (volume.restrict Ω) := by
    simpa only [p.q_toReal] using hQLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hPhiLp : MemLp PhiGrad p.q (volume.restrict Ω) := hQLp.const_smul (-lambda)
  have hPhiInt : Integrable (fun z => ‖PhiGrad z‖ ^ p.val) (volume.restrict Ω) := by
    simpa only [p.q_toReal] using hPhiLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hQmeas : AEStronglyMeasurable q (volume.restrict Ω) :=
    (hOne.1.1.const_mul lambda).sub hLambda.1.1
  have hPhiMeas : AEStronglyMeasurable phiOne (volume.restrict Ω) := hQmeas.const_mul (-lambda)
  have hsourceOne := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
  have hsourceLambda := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
  have hQbound : ∀ z ∈ Ω, |q z| ≤ lambda := by
    intro z hz
    have h1 := hsourceOne.2.2.1 ⟨z,hz⟩
    have hL := hsourceLambda.2.2.1 ⟨z,hz⟩
    change 0 ≤ POne z ∧ POne z ≤ 1 at h1
    change 0 ≤ PLambda z ∧ PLambda z ≤ lambda at hL
    have hprod0 : 0 ≤ lambda * POne z := mul_nonneg hlambda.1.le h1.1
    have hprod1 : lambda * POne z ≤ lambda := by
      nlinarith [mul_nonneg hlambda.1.le (sub_nonneg.mpr h1.2)]
    change |lambda * POne z - PLambda z| ≤ lambda
    apply abs_le.mpr
    constructor <;> nlinarith [hprod0,hprod1,hL.1,hL.2]
  have hPhiBound : ∀ z ∈ Ω, |phiOne z| ≤ lambda := by
    intro z hz
    calc
      |phiOne z| = lambda * |q z| := by
        dsimp [phiOne]
        rw [abs_mul,abs_neg,abs_of_pos hlambda.1]
      _ ≤ lambda * lambda := mul_le_mul_of_nonneg_left (hQbound z hz) hlambda.1.le
      _ ≤ lambda := by nlinarith [hlambda.1,hlambda.2]
  have hQE (T : ℝ) (hT : d.bottom < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T q QGrad := by
    obtain ⟨_w1,_hm1,_hv1,_hg1,hE1⟩ := hOneProfiles T hT
    obtain ⟨_wL,_hmL,_hvL,_hgL,hEL⟩ := hLambdaProfiles T hT
    exact hasEnergyOn_scaled_sub p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
      (PParabolic.Analysis.isBounded_euclideanBall d.radius) POne PLambda HOne HLambda lambda hE1 hEL
  have hPhiE (T : ℝ) (hT : d.bottom < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T phiOne PhiGrad :=
    hasEnergyOn_const_mul q QGrad (-lambda) (hQE T hT)
  refine ⟨HOne,HLambda,hOne,hLambda,?_⟩
  intro τ t hτ ht
  have hqv := PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom lambda q hQmeas hQbound hτ ht.le
  have hqg := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom QGrad hQLp.1 hQInt hτ ht.le
  have hqw := exponential_future_weak_gradient p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom lambda q QGrad hQmeas hQbound hQLp.1 hQInt hQE hτ ht
  have hpv := PParabolic.Capacity.Internal.Necessity.exponential_future_value_integrable (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom lambda phiOne hPhiMeas hPhiBound hτ ht.le
  have hpg := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom PhiGrad hPhiLp.1 hPhiInt hτ ht.le
  have hpw := exponential_future_weak_gradient p (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    d.bottom lambda phiOne PhiGrad hPhiMeas hPhiBound hPhiLp.1 hPhiInt hPhiE hτ ht
  exact ⟨hqv,hqg,hqw,hpv,hpg,hpw⟩

end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
section Average
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
private theorem average_bound (p : PParabolic.Exponent) {F : A × B → X}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top), p.q_toReal, one_div]
  apply (ENNReal.rpow_inv_le_iff p.pos).2
  calc
    ∫⁻ t, ‖∫ s, F (t, s) ∂ν‖ₑ ^ p.val ∂μ ≤
        ∫⁻ t, ∫⁻ s, ‖F (t, s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t, s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t, s)) p.q ν :=
        (enorm_integral_le_lintegral_enorm _).trans
          (by simpa only [eLpNorm_one_eq_lintegral_enorm] using
            eLpNorm_le_eLpNorm_of_exponent_le (show 1 ≤ p.q from Fact.out) ht)
      convert ENNReal.rpow_le_rpow hn p.pos.le using 1
      rw [eLpNorm_eq_eLpNorm'
        (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top),
        p.q_toReal, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
    _ = ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ^ p.val ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const _)
    _ ≤ ∫⁻ _s, C ^ p.val ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hC] with s hs
      rw [eLpNorm_eq_eLpNorm' (show p.q ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
        (show p.q ≠ ∞ from ENNReal.ofReal_ne_top), p.q_toReal] at hs
      rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos]
      exact ENNReal.rpow_le_rpow hs p.pos.le
    _ = C ^ p.val := by simp only [lintegral_const, measure_univ, mul_one]
end Average
private theorem timeShiftMeasurable {α : Type*} [MeasurableSpace α] :
    Measurable (fun z : (α × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
  let f : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hfirst : Measurable (fun z : (α × ℝ) × ℝ => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hsecond : Measurable (fun z : (α × ℝ) × ℝ => z.1.2 + z.2) :=
    (measurable_snd.comp measurable_fst).add measurable_snd
  exact Measurable.prod (f := f) hfirst hsecond

omit [NormedSpace ℝ X] in
private theorem vectorTimeShift_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (f : α × ℝ → X) (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => f (z.1.1, z.1.2 + z.2))
      ((μ.prod volume).prod ν) := by
  let f₀ : α × ℝ → X := AEStronglyMeasurable.mk f hf
  have hEq : f =ᵐ[μ.prod volume] f₀ := hf.ae_eq_mk
  have hbad : (μ.prod volume) {z : α × ℝ | f z ≠ f₀ z} = 0 := by
    simpa [ne_eq] using (ae_iff.mp hEq)
  obtain ⟨N, hbadN, hNm, hN0⟩ := exists_measurable_superset_of_null hbad
  have hnotN : ∀ᵐ z ∂μ.prod volume, z ∉ N := by
    apply ae_iff.mpr
    simpa using hN0
  let shear : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hshearMeas : Measurable shear := timeShiftMeasurable
  have hpreSwap : MeasurableSet {w : ℝ × (α × ℝ) | shear (w.2, w.1) ∉ N} := by
    exact hNm.compl.preimage (hshearMeas.comp measurable_swap)
  have hnotPreSwap : ∀ᵐ w ∂ν.prod (μ.prod volume), shear (w.2, w.1) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hpreSwap).2
    filter_upwards [] with r
    have htr : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μ)
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
      change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) at h
      exact h
    exact htr.quasiMeasurePreserving.ae hnotN
  have hnotPre : ∀ᵐ z ∂(μ.prod volume).prod ν, shear z ∉ N := by
    have hswapBack : MeasurePreserving Prod.swap
        ((μ.prod volume).prod ν) (ν.prod (μ.prod volume)) :=
      MeasureTheory.Measure.measurePreserving_swap
        (μ := μ.prod (volume : Measure ℝ)) (ν := ν)
    simpa [Function.comp_def, Prod.swap] using
      hswapBack.quasiMeasurePreserving.ae hnotPreSwap
  have hEqShift :
      (fun z : (α × ℝ) × ℝ => f (shear z)) =ᵐ[(μ.prod volume).prod ν]
        fun z => f₀ (shear z) := by
    filter_upwards [hnotPre] with z hz
    by_contra hneq
    exact hz (hbadN hneq)
  have hf₀strong : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  have hcomp : StronglyMeasurable (fun z : (α × ℝ) × ℝ => f₀ (shear z)) :=
    hf₀strong.comp_measurable hshearMeas
  exact hcomp.aestronglyMeasurable.congr hEqShift.symm

/-- Probability averaging of time translates preserves the joint spatial-time Lp class. -/
private theorem memLp_probability_forward_time_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : PParabolic.Exponent) {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume)) :
    MemLp (fun y => ∫ r, f (y.1,y.2+r) ∂ν) p.q (μ.prod volume) := by
  have hm := vectorTimeShift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  have hb := average_bound p hm (C := eLpNorm f p.q (μ.prod volume))
    (Eventually.of_forall fun r => (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ r)).le)
  exact ⟨hm.integral_prod_right', hb.trans_lt hf.eLpNorm_lt_top⟩
private theorem integrableOn_future_exp_base {τ : ℝ} (hτ : 0 < τ) (b : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s / τ)) (Ioi b) := by
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / τ)) atTop (𝓝 0) := by
    have hm : Tendsto (fun s : ℝ => τ⁻¹ * s) atTop atTop :=
      (tendsto_id.const_mul_atTop (inv_pos.mpr hτ))
    have heq : (fun s : ℝ => Real.exp (-s / τ)) =
        (fun s => Real.exp (-(τ⁻¹ * s))) := by
      funext s
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have ht' : Tendsto (fun s : ℝ => -τ * Real.exp (-s / τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (-τ)
  apply integrableOn_Ioi_deriv_of_nonneg (g := fun s => -τ * Real.exp (-s / τ))
    (l := 0) ?_ ?_ (fun s _ => (Real.exp_pos _).le) ht'
  · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).continuousWithinAt)
  · intro s _
    have hd := ((Real.hasDerivAt_exp (-s/τ)).comp s
      ((hasDerivAt_id s).neg.div_const τ)).const_mul (-τ)
    have htau : τ ≠ 0 := ne_of_gt hτ
    have hd' : HasDerivAt (fun s : ℝ => -τ * Real.exp (-s / τ))
        (-τ * (Real.exp (-s / τ) * (-1 / τ))) s := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq] using hd
    convert hd' using 1
    field_simp

private theorem kernel_mass_one {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    τ⁻¹ * (∫ s in Ioi t, Real.exp ((t-s)/τ)) = 1 := by
  have he (s : ℝ) : Real.exp ((t-s)/τ) =
      Real.exp (t/τ) * Real.exp (-s/τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : IntegrableOn (fun s : ℝ => Real.exp ((t-s)/τ)) (Ioi t) := by
    have heq : (fun s : ℝ => Real.exp ((t-s)/τ)) =
        (fun s => Real.exp (t/τ) * Real.exp (-s/τ)) := funext he
    rw [heq]
    exact (integrableOn_future_exp_base hτ t).const_mul (Real.exp (t/τ))
  have ht : Tendsto (fun s : ℝ => Real.exp (-s/τ)) atTop (𝓝 0) := by
    have hm : Tendsto (fun s : ℝ => τ⁻¹*s) atTop atTop :=
      tendsto_id.const_mul_atTop (inv_pos.mpr hτ)
    have heq : (fun s : ℝ => Real.exp (-s/τ)) =
        (fun s => Real.exp (-(τ⁻¹*s))) := by
      funext s
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have hlim : Tendsto (fun s : ℝ => -τ * Real.exp ((t-s)/τ)) atTop (𝓝 0) := by
    have h := (ht.const_mul (Real.exp (t/τ))).const_mul (-τ)
    simpa only [mul_zero, he] using h
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => -τ * Real.exp ((t-s)/τ))
      (Real.exp ((t-s)/τ)) s := by
    have hh := ((Real.hasDerivAt_exp ((t-s)/τ)).comp s
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).div_const τ)).const_mul (-τ)
    have hh' : HasDerivAt (fun s : ℝ => -τ * Real.exp ((t-s)/τ))
        (-τ * (Real.exp ((t-s)/τ) * (-1/τ))) s := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub] using hh
    have hτne : τ ≠ 0 := ne_of_gt hτ
    convert hh' using 1
    field_simp
  have hc : Continuous (fun s : ℝ => -τ * Real.exp ((t-s)/τ)) := by fun_prop
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun s _ => hd s) hi hlim
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hI' : (∫ s in Ioi t, Real.exp ((t-s)/τ)) = τ := by
    simpa using hI
  rw [hI', inv_mul_cancel₀ hτne]

/-- The exponential density on positive time increments. -/
def _root_.PParabolic.Capacity.Internal.forwardExponentialKernel (τ : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s / τ))

private theorem kernel_properties {τ : ℝ} (hτ : 0 < τ) :
    Measurable (PParabolic.Capacity.Internal.forwardExponentialKernel τ) ∧
    Integrable (PParabolic.Capacity.Internal.forwardExponentialKernel τ) ∧
    (∀ s, 0 ≤ PParabolic.Capacity.Internal.forwardExponentialKernel τ s) ∧
    (∫ s, PParabolic.Capacity.Internal.forwardExponentialKernel τ s) = 1 := by
  have hc : Continuous (fun s : ℝ => τ⁻¹ * Real.exp (-s / τ)) := by fun_prop
  have hi : IntegrableOn (fun s : ℝ => τ⁻¹ * Real.exp (-s / τ)) (Ioi 0) :=
    (integrableOn_future_exp_base hτ 0).const_mul _
  refine ⟨hc.measurable.indicator measurableSet_Ioi, (integrable_indicator_iff measurableSet_Ioi).2 hi, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · simpa only [PParabolic.Capacity.Internal.forwardExponentialKernel, indicator_of_mem hs] using
        mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
    · simp [PParabolic.Capacity.Internal.forwardExponentialKernel, hs]
  · rw [PParabolic.Capacity.Internal.forwardExponentialKernel, integral_indicator measurableSet_Ioi, integral_const_mul]
    simpa using kernel_mass_one hτ 0

/-- Forward exponential averaging preserves the full joint Lp class. -/
private theorem memLp_forward_exponential_time_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (fun y => ∫ r, PParabolic.Capacity.Internal.forwardExponentialKernel τ r • f (y.1,y.2+r))
      p.q (μ.prod volume) := by
  obtain ⟨hm,hi,hn,hint⟩ := kernel_properties hτ
  let ν := volume.withDensity (fun r => ENNReal.ofReal (PParabolic.Capacity.Internal.forwardExponentialKernel τ r))
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = volume.withDensity (fun r => ENNReal.ofReal (PParabolic.Capacity.Internal.forwardExponentialKernel τ r)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), hint, ENNReal.ofReal_one]
  have h := memLp_probability_forward_time_average μ ν p hf
  have heq (y : α × ℝ) : (∫ r, f (y.1,y.2+r) ∂ν) =
      ∫ r, PParabolic.Capacity.Internal.forwardExponentialKernel τ r • f (y.1,y.2+r) := by
    rw [show ν = volume.withDensity (fun r => ENNReal.ofReal (PParabolic.Capacity.Internal.forwardExponentialKernel τ r)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _)]
  simpa only [heq] using h

/-- The increment form is the literal future-time exponential integral. -/
theorem _root_.PParabolic.Capacity.Internal.forward_exponential_increment_eq_future {α : Type*}
    (τ : ℝ) (f : α × ℝ → X) (x : α) (t : ℝ) :
    (∫ r, PParabolic.Capacity.Internal.forwardExponentialKernel τ r • f (x,t+r)) =
      ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • f (x,s) := by
  let F : ℝ → X := (Ioi t).indicator (fun s =>
    (τ⁻¹ * Real.exp ((t-s)/τ)) • f (x,s))
  have heq : (fun r : ℝ => PParabolic.Capacity.Internal.forwardExponentialKernel τ r • f (x,t+r)) =
      fun r => F (t+r) := by
    funext r
    by_cases hr : 0 < r
    · have hs : t+r ∈ Ioi t := by simp only [mem_Ioi]; linarith
      have hs0 : r ∈ Ioi (0 : ℝ) := hr
      simp only [PParabolic.Capacity.Internal.forwardExponentialKernel, indicator_of_mem hs0, F, indicator_of_mem hs]
      congr 2
      ring
    · have hs : t+r ∉ Ioi t := by simp only [mem_Ioi]; linarith
      simp [PParabolic.Capacity.Internal.forwardExponentialKernel, hr, F, hs]
  rw [heq, integral_add_left_eq_self]
  exact integral_indicator measurableSet_Ioi

/-- The actual future integral of a joint Lp field remains in the joint Lp class. -/
theorem _root_.PParabolic.Capacity.Internal.memLp_forward_exponential_future {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (fun y => ∫ s in Ioi y.2,
      (τ⁻¹ * Real.exp ((y.2-s)/τ)) • f (y.1,s)) p.q (μ.prod volume) := by
  simpa only [PParabolic.Capacity.Internal.forward_exponential_increment_eq_future] using
    Wiener.memLp_forward_exponential_time_average μ p hf hτ
end Wiener
end

@[expose] public section
noncomputable section
open MeasureTheory Set Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual global compact-potential gradient has an Lp forward average on every slab. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_actual_future_gradient_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, P (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • H (x,s)) i)) ∧
      ∀ τ T : ℝ, 0 < τ → d.bottom < T →
        MemLp (fun z => ∫ s in Ioi z.2,
          (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H (z.1,s)) p.q
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioo d.bottom T))) := by
  dsimp only
  obtain ⟨H,hRaw,hInt,hprofiles⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_energy_and_profiles hn p hp d
  have hsource := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hbound : ∀ z ∈ PParabolic.Capacity.continuation d,
      |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal| ≤ d.height := by
    intro z hz
    have h := hsource.2.2.1 ⟨z,hz⟩
    rw [abs_of_nonneg h.1]
    exact h.2
  have hE (T : ℝ) (hT : d.bottom < T) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall d.radius) d.bottom T
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H := by
    obtain ⟨_w,_hw,_hval,_hgrad,hEnergy⟩ := hprofiles T hT
    exact hEnergy
  refine ⟨H,hRaw,hInt,?_,?_⟩
  · intro τ t hτ ht
    exact Wiener.Necessity.exponential_future_weak_gradient p (PParabolic.euclideanBall d.radius)
      (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius)
      d.bottom d.height _ H hRaw.1.1 hbound hRaw.1.2.1 hInt hE hτ ht
  · intro τ T hτ hT
    let D := PParabolic.euclideanBall (n := n) d.radius
    let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
    let Hext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := S.indicator H
    have hmeasure : ((volume.restrict D).prod volume).restrict S =
        volume.restrict (PParabolic.Capacity.continuation d) := by
      rw [← Measure.prod_restrict (μ := volume.restrict D) (ν := volume)
        (s := univ) (t := Ioi d.bottom)]
      simp only [Measure.restrict_univ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hH : MemLp H p.q (volume.restrict (PParabolic.Capacity.continuation d)) := by
      apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
      simpa only [p.q_toReal] using hInt
    have hext : MemLp Hext p.q ((volume.restrict D).prod volume) := by
      change MemLp (S.indicator H) p.q ((volume.restrict D).prod volume)
      rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi),hmeasure]
      exact hH
    have havg := PParabolic.Capacity.Internal.memLp_forward_exponential_future (volume.restrict D) p hext hτ
    have hrestrict : ((volume.restrict D).prod (volume.restrict (Ioo d.bottom T))) ≤
        ((volume.restrict D).prod volume) := Measure.prod_mono le_rfl Measure.restrict_le_self
    apply (memLp_congr_ae ?_).mp (havg.mono_measure hrestrict)
    have htime : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo d.bottom T))),
        z.2 ∈ Ioo d.bottom T := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo)] with z hz
      exact hz.2
    filter_upwards [htime] with z hz
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (z.1,s) ∈ S := ⟨mem_univ _, lt_trans hz.1 hs⟩
    simp [Hext, indicator_of_mem hs']
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Both actual height potentials have jointly Lp future-averaged gradients. -/
private theorem compactPotential_height_future_gradient_memLp {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∃ HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne HOne ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda HLambda ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, POne (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HOne (x,s)) i) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, PLambda (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HLambda (x,s)) i)) ∧
      ∀ τ T : ℝ, 0 < τ → d.bottom < T →
        let ν := (volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioo d.bottom T))
        let AOne : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ s in Ioi z.2,
          (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HOne (z.1,s)
        let ALambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ s in Ioi z.2,
          (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HLambda (z.1,s)
        MemLp AOne p.q ν ∧ MemLp ALambda p.q ν ∧
        MemLp (fun z => lambda • AOne z - ALambda z) p.q ν ∧
        MemLp (fun z => (-lambda) • (lambda • AOne z - ALambda z)) p.q ν := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  obtain ⟨H1,h1,_,h1weak,h1avg⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_future_gradient_memLp hn p (Or.inr hp) dOne
  obtain ⟨H2,h2,_,h2weak,h2avg⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_future_gradient_memLp hn p (Or.inr hp) dLambda
  refine ⟨H1,H2,h1,h2,?_,?_⟩
  · intro τ t hτ ht
    exact ⟨h1weak τ t hτ ht,h2weak τ t hτ ht⟩
  · intro τ T hτ hT
    have a := h1avg τ T hτ hT
    have b := h2avg τ T hτ hT
    have c := (a.const_smul lambda).sub b
    exact ⟨a,b,c,c.const_smul (-lambda)⟩
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A single strong Lp approximating sequence remains strong after fixed scaling. -/
private theorem tendsto_eLpNorm_sub_const_smul {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (μ : Measure α) (r : ℝ≥0∞)
    (f : ℕ → α → X) (g : α → X) (c : ℝ)
    (h : Tendsto (fun k => eLpNorm (f k - g) r μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (c • f k - c • g) r μ) atTop (𝓝 0) := by
  have hm := ((ENNReal.continuous_const_mul (by simp : ‖c‖ₑ ≠ ∞)).continuousAt.tendsto).comp h
  have hm' : Tendsto (fun k => ‖c‖ₑ * eLpNorm (f k - g) r μ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hm
  convert hm' using 1
  funext k
  rw [← smul_sub, eLpNorm_const_smul]

/-- Spatial and temporal derivatives of a fixed scaled smooth test are scaled together. -/
private theorem smoothTest_derivatives_const_smul {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (ψ : PParabolic.Analysis.smoothTestSubmodule U) (c : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (c • ψ).val = c • PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val ∧
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (c • ψ).val = c • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val := by
  have hd (z : PParabolic.Space n × ℝ) := (ψ.property.1.differentiable (by norm_num)) z
  constructor
  · funext z
    change fderiv ℝ (c • ψ.val) z (0,1) = c * fderiv ℝ ψ.val z (0,1)
    rw [fderiv_const_smul (hd z) c]
    rfl
  · funext z
    apply PiLp.ext
    intro i
    change fderiv ℝ (c • ψ.val) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = c * fderiv ℝ ψ.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [fderiv_const_smul (hd z) c]
    rfl

/-- Fixed scalar multiplication preserves uniform convergence on a set. -/
private theorem tendstoUniformlyOn_const_mul {α : Type*} {S : Set α}
    (f : ℕ → α → ℝ) (g : α → ℝ) (c : ℝ)
    (h : TendstoUniformlyOn f g atTop S) :
    TendstoUniformlyOn (fun k x => c * f k x) (fun x => c * g x) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  let δ := ε / (|c|+1)
  have hd : 0 < δ := div_pos hε (by positivity)
  filter_upwards [h δ hd] with k hk
  intro x hx
  have hcx := hk x hx
  rw [Real.dist_eq] at hcx ⊢
  have hc : 0 ≤ |c| := abs_nonneg _
  have hden : 0 < |c|+1 := by positivity
  have hbound : |c| * |g x - f k x| < ε := by
    have hm : |c| * |g x - f k x| ≤ (|c|+1) * |g x - f k x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hlt : (|c|+1) * |g x - f k x| < (|c|+1) * δ :=
      mul_lt_mul_of_pos_left hcx hden
    have he : (|c|+1) * δ = ε := by dsimp [δ]; field_simp
    linarith
  have heq : c * g x - c * f k x = c * (g x - f k x) := by ring
  rw [heq, abs_mul]
  exact hbound

/-- The same smooth sequence and its derivatives work after fixed scaling. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smoothTest_strong_approximation_const_smul {n : ℕ}
    (U Q : Set (PParabolic.Space n × ℝ)) (K : Set U) (μ : Measure (PParabolic.Space n × ℝ))
    (p : PParabolic.Exponent) (ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U) (v : U → ℝ)
    (T : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (c : ℝ)
    (hs : ∀ j, tsupport (ψ j).val ⊆ Q)
    (hu : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) v atTop K)
    (hT : MemLp T 2 μ) (hH : MemLp H p.q μ)
    (hTs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 μ)
    (hHs : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q μ)
    (ht : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - T) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - H) p.q μ) atTop (𝓝 0)) :
    (∀ j, tsupport (c • ψ j).val ⊆ Q) ∧
    TendstoUniformlyOn (fun j (z : U) => (c • ψ j).val z.val) (fun z => c * v z) atTop K ∧
    MemLp (c • T) 2 μ ∧ MemLp (c • H) p.q μ ∧
    (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (c • ψ j).val) 2 μ) ∧
    (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (c • ψ j).val) p.q μ) ∧
    Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (c • ψ j).val - c • T) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (c • ψ j).val - c • H) p.q μ) atTop (𝓝 0) := by
  refine ⟨?_,?_,hT.const_smul c,hH.const_smul c,?_,?_,?_,?_⟩
  · intro j
    exact (tsupport_smul_subset_right (fun _ => c) (ψ j).val).trans (hs j)
  · exact Wiener.Necessity.tendstoUniformlyOn_const_mul (fun j z => (ψ j).val z.val) v c hu
  · intro j
    rw [(Wiener.Necessity.smoothTest_derivatives_const_smul U (ψ j) c).1]
    exact (hTs j).const_smul c
  · intro j
    rw [(Wiener.Necessity.smoothTest_derivatives_const_smul U (ψ j) c).2]
    exact (hHs j).const_smul c
  · simpa only [(Wiener.Necessity.smoothTest_derivatives_const_smul U _ c).1] using
      Wiener.Necessity.tendsto_eLpNorm_sub_const_smul μ 2 (fun j => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) T c ht
  · simpa only [(Wiener.Necessity.smoothTest_derivatives_const_smul U _ c).2] using
      Wiener.Necessity.tendsto_eLpNorm_sub_const_smul μ p.q (fun j => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) H c hg

/-- For genuinely integrable sections, the weighted difference of gradients is
exactly the difference of their weighted averages. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.integral_weighted_gradient_difference_ae {α β X : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (A B : α × β → X) (c : ℝ)
    (hA : Integrable A (μ.prod ν)) (hB : Integrable B (μ.prod ν)) :
    ∀ᵐ x ∂μ, (∫ s, c • A (x,s) - B (x,s) ∂ν) =
      c • (∫ s, A (x,s) ∂ν) - ∫ s, B (x,s) ∂ν := by
  filter_upwards [hA.prod_right_ae, hB.prod_right_ae] with x ha hb
  have he := integral_sub (ha.smul c) hb
  simpa only [Pi.smul_apply, integral_smul] using he
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The weighted gradient of the actual height difference is the difference
of the two weighted source-gradient integrals. -/
private theorem compactPotential_height_forward_gradient_difference_ae
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∃ HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne HOne ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda HLambda ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
          (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) •
              (lambda • HOne (x,s) - HLambda (x,s))) =
            lambda • (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HOne (x,s)) -
              ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HLambda (x,s)) ∧
      (∀ τ T : ℝ, 0 < τ → d.bottom < T →
        MemLp (fun z => lambda •
          (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HOne (z.1,s)) -
          ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • HLambda (z.1,s)) p.q
          ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioo d.bottom T)))) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  obtain ⟨H1,hRaw1,hInt1,_hWeak1,hLp1⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_actual_future_gradient_memLp hn p (Or.inr hp) dOne
  obtain ⟨H2,hRaw2,hInt2,_hWeak2,hLp2⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_actual_future_gradient_memLp hn p (Or.inr hp) dLambda
  refine ⟨H1,H2,hRaw1,hRaw2,?_,?_⟩
  · intro τ t hτ ht
    have h1 := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p (PParabolic.euclideanBall d.radius)
      (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom H1 hRaw1.1.2.1 hInt1 hτ ht.le
    have h2 := PParabolic.Capacity.Internal.Necessity.exponential_future_gradient_integrable p (PParabolic.euclideanBall d.radius)
      (PParabolic.Analysis.isBounded_euclideanBall d.radius) d.bottom H2 hRaw2.1.2.1 hInt2 hτ ht.le
    have he := PParabolic.Capacity.Internal.Necessity.integral_weighted_gradient_difference_ae
      (volume.restrict (PParabolic.euclideanBall d.radius)) (volume.restrict (Ioi t))
      (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • H1 z)
      (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • H2 z) lambda h1 h2
    filter_upwards [he] with x hx
    convert hx using 1
    apply integral_congr_ae
    filter_upwards with s
    rw [smul_sub, smul_comm (τ⁻¹ * Real.exp ((t-s)/τ)) lambda]
  · intro τ T hτ hT
    exact ((hLp1 τ T hτ hT).const_smul lambda).sub (hLp2 τ T hτ hT)
end Wiener.Necessity
end

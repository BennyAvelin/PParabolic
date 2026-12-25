/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.Analysis.SmoothApproximation.RangePreservingMollifier
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Density Wiener.SpatialLpMollification
open scoped ENNReal NNReal Topology
namespace Wiener

private theorem compact_support_distribution_extension {n : ℕ}
    {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f d : PParabolic.Space n × ℝ → ℝ} (w : PParabolic.Space n × ℝ)
    (hfK : ∀ᵐ z ∂volume.restrict U, z ∉ K → f z = 0)
    (hdloc : LocallyIntegrableOn d U volume)
    (hw : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, f z * fderiv ℝ φ z w ∂volume.restrict U) =
        -(∫ z, d z * φ z ∂volume.restrict U)) :
    ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, U.indicator f z * fderiv ℝ φ z w) = -(∫ z, U.indicator d z * φ z) := by
  have hV : IsOpen (U \ K) := hU.sdiff hK.isClosed
  have hd0 : ∀ᵐ z ∂volume, z ∈ U \ K → d z = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdloc.mono_set sdiff_subset)
    intro φ hφ hc hs
    have hsU : tsupport φ ⊆ U := hs.trans sdiff_subset
    have hl : (∫ z, f z*fderiv ℝ φ z w ∂volume.restrict U) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hfK] with z hz
      change f z*fderiv ℝ φ z w = 0
      by_cases hzK : z ∈ K
      · have hzS : z ∉ tsupport φ := fun hh => (hs hh).2 hzK
        rw [fderiv_of_notMem_tsupport ℝ hzS,zero_apply,mul_zero]
      · rw [hz hzK,zero_mul]
    have he := hw φ hφ hc hsU
    rw [hl] at he
    have hr : (∫ z, d z*φ z ∂volume.restrict U) = 0 := by linarith only [he]
    have hout : ∀ z, z ∉ U → φ z*d z = 0 := by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hsU hh)),zero_mul]
    rw [show (fun z => φ z • d z) = (fun z => φ z*d z) by rfl,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    simpa only [mul_comm] using hr
  have hdK : ∀ᵐ z ∂volume.restrict U, z ∉ K → d z = 0 := by
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [hd0] with z hz hzU hzK
    exact hz ⟨hzU,hzK⟩
  obtain ⟨χ,hχ,hχc,hχU,_hχ01,hχK⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  intro φ hφ _hc
  have hs : tsupport (fun z => χ z*φ z) ⊆ U := tsupport_mul_subset_left.trans hχU
  have he := hw (fun z => χ z*φ z) (hχ.mul hφ) hχc.mul_right hs
  have hl : (∫ z, f z*fderiv ℝ (fun y => χ y*φ y) z w ∂volume.restrict U) =
      ∫ z, f z*fderiv ℝ φ z w ∂volume.restrict U := by
    apply integral_congr_ae
    filter_upwards [hfK] with z hz
    by_cases hzK : z ∈ K
    · have heq : (fun y => χ y*φ y) =ᶠ[𝓝 z] φ := by
        filter_upwards [hχK.filter_mono (nhds_le_nhdsSet hzK)] with y hy
        rw [hy,one_mul]
      rw [heq.fderiv_eq]
    · rw [hz hzK,zero_mul,zero_mul]
  have hr : (∫ z, d z*(χ z*φ z) ∂volume.restrict U) =
      ∫ z, d z*φ z ∂volume.restrict U := by
    apply integral_congr_ae
    filter_upwards [hdK] with z hz
    by_cases hzK : z ∈ K
    · rw [hχK.self_of_nhdsSet z hzK,one_mul]
    · rw [hz hzK,zero_mul,zero_mul]
  rw [hl,hr] at he
  have hli : (fun z => U.indicator f z*fderiv ℝ φ z w) =
      U.indicator (fun z => f z*fderiv ℝ φ z w) := by
    funext z; exact (indicator_mul_left U f (fun z => fderiv ℝ φ z w)).symm
  have hri : (fun z => U.indicator d z*φ z) = U.indicator (fun z => d z*φ z) := by
    funext z; exact (indicator_mul_left U d φ).symm
  rw [hli,hri,integral_indicator hU.measurableSet,integral_indicator hU.measurableSet]
  exact he

private theorem mixed_time_coordinate {n : ℕ} {f h : PParabolic.Space n × ℝ → ℝ}
    (hw : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z*fderiv ℝ φ z (0,1)) = -(∫ z, h z*φ z)) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn univ 0
      (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
      (fun y => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) := by
  intro η hη hcη _hsη
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let φ : PParabolic.Space n × ℝ → ℝ := fun z => η (e z)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hη.comp e.contDiff
  have hcφ : HasCompactSupport φ := hcη.comp_homeomorph e.toHomeomorph
  have hsource := hw φ hφ hcφ
  have hmp : MeasurePreserving e volume volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  have hderiv (z : PParabolic.Space n × ℝ) :
      fderiv ℝ φ z (0,1) = fderiv ℝ η (e z) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.fderiv_spaceTimeCoordinate_pullback_apply ((hη.differentiable (by norm_num)).differentiableAt)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [PParabolic.FunctionSpaces.Internal.basisVec]
  rw [Measure.restrict_univ]
  calc
    (∫ y, f (e.symm y)*fderiv ℝ η y (PParabolic.FunctionSpaces.Internal.basisVec 0)) =
        ∫ z, f z*fderiv ℝ φ z (0,1) := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      simp only [e.symm_apply_apply,hderiv]
    _ = -(∫ z, h z*φ z) := hsource
    _ = -(∫ y, h (e.symm y)*η y) := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
      simp only [e.symm_apply_apply,φ]


private theorem memLp_product_locallyIntegrableOn {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f q (volume.restrict U)) : LocallyIntegrableOn f U volume := by
  have hh := (hf.locallyIntegrable hq).locallyIntegrableOn U
  have hmeasure : volume.restrict U ≤ (volume.restrict U).restrict U := by
    rw [Measure.restrict_restrict hU.measurableSet]
    simp
  exact hh.mono_measure' hmeasure

private theorem joint_time_derivative {n : ℕ} (p : PParabolic.Exponent)
    {f h : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume)
    (hw : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z*fderiv ℝ φ z (0,1)) = -(∫ z, h z*φ z))
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (z : PParabolic.Space n × ℝ) :
    fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) z (0,1) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (fun y => h (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) := by
  have hfc := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hb : Fin.cons (1 : ℝ) (0 : PParabolic.Space n) = PParabolic.FunctionSpaces.Internal.basisVec (0 : Fin (n+1)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [PParabolic.FunctionSpaces.Internal.basisVec]
  change fderiv ℝ (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z (0,1) = _
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.fderiv_spaceTimeCoordinate_pullback_apply
    (((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfc r).differentiable (by norm_num)).differentiableAt),hb,
    PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hfc (mixed_time_coordinate hw)]

theorem _root_.PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_compact_approximation
    {n : ℕ} (p : PParabolic.Exponent) {U K : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict U))
    (hg : MemLp g p.q (volume.restrict U)) (hh : Integrable h (volume.restrict U))
    (hfK : ∀ᵐ z ∂volume.restrict U, z ∉ K → f z = 0)
    (hfM : ∀ᵐ z ∂volume.restrict U, |f z| ≤ M)
    (hspace : ∀ i : Fin n, ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) ∂volume.restrict U) =
        -(∫ z, g z i * φ z ∂volume.restrict U))
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, f z * fderiv ℝ φ z (0, 1) ∂volume.restrict U) =
        -(∫ z, h z * φ z ∂volume.restrict U)) :
    ∃ (L : Set (PParabolic.Space n × ℝ)) (a : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact L ∧ L ⊆ U ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ L ∧ ∀ z, |a k z| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun z => a k z - f z) p.q (volume.restrict U))
        atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (a k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) p.q (volume.restrict U))
        atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (a k) z (0, 1) - h z) 1 (volume.restrict U))
        atTop (𝓝 0) ∧
      ((∀ᵐ z ∂volume.restrict U, 0 ≤ f z) → ∀ k z, 0 ≤ a k z) := by
  classical
  let F : PParabolic.Space n × ℝ → ℝ := K.indicator (fun z => max (-M) (min (f z) M))
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := U.indicator g
  let H : PParabolic.Space n × ℝ → ℝ := U.indicator h
  have hFae : F =ᵐ[volume] U.indicator f := by
    have ha := (ae_restrict_iff' hU.measurableSet).1 hfK
    have hb := (ae_restrict_iff' hU.measurableSet).1 hfM
    filter_upwards [ha,hb] with z hzK hzM
    by_cases hzU : z ∈ U
    · by_cases hz : z ∈ K
      · have hb := abs_le.mp (hzM hzU)
        simp only [F,indicator_of_mem hz,min_eq_left hb.2,max_eq_right hb.1,indicator_of_mem hzU]
      · simp only [F,indicator_of_notMem hz,indicator_of_mem hzU,hzK hzU hz]
    · have hzK' : z ∉ K := fun hh => hzU (hKU hh)
      simp only [F,indicator_of_notMem hzK',indicator_of_notMem hzU]
  have hFmem : MemLp F p.q volume :=
    (memLp_congr_ae hFae).2 ((memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hf)
  have hGmem : MemLp G p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hg
  have hHmem : MemLp H 1 volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2
    (memLp_one_iff_integrable.mpr hh)
  have hFsupport : Function.support F ⊆ K := by
    intro z hz
    by_contra hzK
    exact hz (by simp only [F,indicator_of_notMem hzK])
  have hFbound (z : PParabolic.Space n × ℝ) : |F z| ≤ M := by
    by_cases hzK : z ∈ K
    · rw [show F z = max (-M) (min (f z) M) by exact indicator_of_mem hzK _]
      exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
    · simpa only [F,indicator_of_notMem hzK,abs_zero] using hM
  have hGcoord (z : PParabolic.Space n × ℝ) (i : Fin n) :
      G z i = U.indicator (fun y => g y i) z := by
    by_cases hz : z ∈ U <;> simp [G,hz]
  have hsp : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient F G := by
    intro i φ hφ hc
    have hdloc := Wiener.memLp_product_locallyIntegrableOn hU
      (inferInstance : Fact (1 ≤ p.q)).out (hg.eval_piLp i)
    calc
      (∫ z, F z*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) =
          ∫ z, U.indicator f z*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
        apply integral_congr_ae
        filter_upwards [hFae] with z hz
        rw [hz]
      _ = -(∫ z, U.indicator (fun y => g y i) z*φ z) :=
        Wiener.compact_support_distribution_extension hU hK hKU (PParabolic.FunctionSpaces.Internal.basisVec i,0) hfK hdloc
          (hspace i) φ hφ hc
      _ = -(∫ z, G z i*φ z) := by simp only [hGcoord]
  have htm : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, F z*fderiv ℝ φ z (0,1)) = -(∫ z, H z*φ z) := by
    intro φ hφ hc
    have hdloc := Wiener.memLp_product_locallyIntegrableOn hU le_rfl
      (memLp_one_iff_integrable.mpr hh)
    calc
      (∫ z, F z*fderiv ℝ φ z (0,1)) = ∫ z, U.indicator f z*fderiv ℝ φ z (0,1) := by
        apply integral_congr_ae
        filter_upwards [hFae] with z hz
        rw [hz]
      _ = -(∫ z, H z*φ z) :=
        Wiener.compact_support_distribution_extension hU hK hKU (0,1) hfK hdloc htime φ hφ hc
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  have hKc : IsCompact (e '' K) := hK.image e.continuous
  have hΩ : IsOpen (e '' interior L) := e.toHomeomorph.isOpenMap _ isOpen_interior
  obtain ⟨δ,hδ,hδΩ⟩ := hKc.exists_cthickening_subset_open hΩ (image_mono hKL)
  let a := PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence F δ hδ
  have has (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_contDiff_compact p K F hK hFsupport hFmem δ hδ k).1
  have hac (k : ℕ) : HasCompactSupport (a k) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_contDiff_compact p K F hK hFsupport hFmem δ hδ k).2
  have had (k : ℕ) : tsupport (a k) ⊆ L :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_support (interior L) K isOpen_interior hK hKL F hFsupport
      δ hδ hδΩ k).trans interior_subset
  let fc : PParabolic.Space (n+1) → ℝ := fun y => F (e.symm y)
  let gc : Fin n → PParabolic.Space (n+1) → ℝ := fun i y => G (e.symm y) i
  let hc : PParabolic.Space (n+1) → ℝ := fun y => H (e.symm y)
  have hfcm : MemLp fc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hFmem
  have hgcm (i : Fin n) : MemLp (gc i) p.q volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp (hGmem.eval_piLp i)
  have hhcm : MemLp hc 1 volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hHmem
  have hgradformula (k : ℕ) (z : PParabolic.Space n × ℝ) (i : Fin n) :
      fderiv ℝ (a k) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) (gc i) (e z) := by
    change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) fc (e z)) z i = _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_pullback (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hfcm (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)),
      PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hfcm (hsp.coordinate i)]
  have htimeformula (k : ℕ) (z : PParabolic.Space n × ℝ) :
      fderiv ℝ (a k) z (0,1) = PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hc (e z) :=
    Wiener.joint_time_derivative p hFmem htm (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) z
  have hgradlim (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun z => fderiv ℝ (a k) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G z i) p.q volume) atTop (𝓝 0) := by
    have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p (hgcm i)
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius_tendsto δ hδ)
      (fun k _y hy => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hy)
    apply ht.congr
    intro k
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
      ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p (hgcm i) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).aestronglyMeasurable.sub (hgcm i).aestronglyMeasurable)
    change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) (gc i) (e z)-gc i (e z))
      p.q volume = eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) (gc i) y-gc i y)
        p.q volume at he
    simp_rw [← hgradformula] at he
    simpa only [gc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,PParabolic.Analysis.Internal.SpatialLpMollification.smooth,Pi.sub_apply] using he.symm
  have htimelim : Tendsto (fun k => eLpNorm
      (fun z => fderiv ℝ (a k) z (0,1)-H z) 1 volume) atTop (𝓝 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub_l1 hhcm
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel (n+1) (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius_tendsto δ hδ)
      (fun k _y hy => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hy)
    apply ht.congr
    intro k
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := 1)
      ((PParabolic.FunctionSpaces.Internal.SpatialLpMollification.memLp_smooth_l1 hhcm (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k)).aestronglyMeasurable.sub hhcm.aestronglyMeasurable)
    change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hc (e z)-hc (e z))
      1 volume = eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) hc y-hc y)
        1 volume at he
    simp_rw [← htimeformula] at he
    simpa only [hc,e,PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply,PParabolic.Analysis.Internal.SpatialLpMollification.smooth,Pi.sub_apply] using he.symm
  have hFaeU : F =ᵐ[volume.restrict U] f := by
    filter_upwards [ae_restrict_of_ae hFae,ae_restrict_mem hU.measurableSet] with z hz hzU
    simpa only [indicator_of_mem hzU] using hz
  have hGaeU : G =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simp only [G,indicator_of_mem hz]
  have hHaeU : H =ᵐ[volume.restrict U] h := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simp only [H,indicator_of_mem hz]
  refine ⟨L,a,hL,hLU,fun k => ⟨has k,hac k,had k,
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_abs_le p hFmem hFbound δ hδ k⟩,?_,?_,?_,?_⟩
  · have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global
      (fun k => ((has k).continuous.aestronglyMeasurable).sub hFmem.aestronglyMeasurable)
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedJointSmoothSequence_tendsto_value p hFmem δ hδ) U
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hFaeU)
  · intro i
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global
      (fun k => ((((has k).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable).sub
        (hGmem.eval_piLp i).aestronglyMeasurable) (hgradlim i) U
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hGaeU.fun_comp (fun v : PParabolic.HilbertVec n => v i)))
  · have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global
      (fun k => ((((has k).continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable).sub
        hHmem.aestronglyMeasurable) htimelim U
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hHaeU)
  · intro hnonneg k z
    have hposU := (ae_restrict_iff' hU.measurableSet).1 hnonneg
    have hFpos : ∀ᵐ y ∂volume, 0 ≤ F y := by
      filter_upwards [hFae,hposU] with y hy hp
      rw [hy]
      by_cases hyU : y ∈ U
      · rw [indicator_of_mem hyU]; exact hp hyU
      · rw [indicator_of_notMem hyU]
    have hfcpos : ∀ᵐ y ∂volume, 0 ≤ fc y :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving.symm e.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving.ae hFpos
    exact PParabolic.Analysis.Internal.spatial_mollification_preserves_ae_nonneg p hfcm hfcpos (PParabolic.Regularity.Internal.LocalEnergy.Weak.Density.boundedBufferRadius δ hδ k) (e z)

end Wiener
end

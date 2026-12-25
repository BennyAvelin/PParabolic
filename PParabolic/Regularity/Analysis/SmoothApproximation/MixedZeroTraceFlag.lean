/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteSelectionRealization
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
public import PParabolic.Regularity.Analysis.SmoothApproximation.FiniteSelectionProducer
public import PParabolic.Comparison.DifferenceEnergy.PositiveSimple
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Wiener.LocalEnergy.Weak
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation_flag
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (b T : ℝ) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (h : PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hf1source : Integrable f (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : Integrable h (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0, 1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T)))
    (nonneg : Bool)
    (hflag : nonneg = true → ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z) :
    ∃ (a c : ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ), b < a ∧ a < c ∧ c < T ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D ×ˢ Icc a c ∧ ∀ z, |v k z| ≤ M) ∧
      Tendsto (fun k => eLpNorm (fun z => v k z - f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun z => fderiv ℝ (v k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) - g z i) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (v k) z (0, 1) - h z) 1
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (nonneg = true → ∀ k z, 0 ≤ v k z) := by
  classical
  have _hinterval := hbt
  obtain ⟨a,c,hba,hac,hcT,hfs⟩ := htsupport
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  have hU : MeasurableSet U := (hD.prod isOpen_Ioo).measurableSet
  have hraw : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let F := U.indicator f
  let G := U.indicator g
  let H := U.indicator h
  have hFp : MemLp F p.q volume := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hf
  have hGp : MemLp G p.q volume := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hg
  have hF1 : Integrable F volume := (integrable_indicator_iff hU).mpr
    hf1source
  have hH1 : Integrable H volume := (integrable_indicator_iff hU).mpr hh
  have hFM : ∀ᵐ z ∂volume, ‖F z‖ ≤ M := by
    have hhf := (ae_restrict_iff' hU).mp hfM
    filter_upwards [hhf] with z hz
    by_cases hzU : z ∈ U
    · rw [show F z = f z from indicator_of_mem hzU _,Real.norm_eq_abs]
      exact hz hzU
    · rw [show F z = 0 from indicator_of_notMem hzU _,norm_zero]
      exact hM
  have hFs : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → F z = 0 := by
    have hs := (ae_restrict_iff' hU).mp hfs
    filter_upwards [hs] with z hz
    intro hzt
    by_cases hzU : z ∈ U
    · rw [show F z = f z from indicator_of_mem hzU _]
      exact hz hzU hzt
    · exact indicator_of_notMem hzU _
  have htimeF : ∀ ψ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ z, F z*fderiv ℝ ψ z (0,1)) = -(∫ z, H z*ψ z) :=
    PParabolic.Equation.Internal.compact_time_weak_derivative_zeroExtension p hD b T a c hba hac.le hcT hf hh hfs htime
  have hweak := PParabolic.Equation.Internal.spatial_distribution_zeroExtension_of_zeroTrace_slices p hD b T hf hg hslices
  have hGstrip : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → G z = 0 := by
    have hzero (j : Fin n) : ∀ᵐ z ∂volume, z.2 ∉ Icc a c → G z j = 0 := by
      have hfs' : ∀ᵐ z ∂volume.restrict (univ : Set (PParabolic.Space n × ℝ)),
          z ∉ univ ×ˢ Icc a c → F z = 0 := by
        simp only [Measure.restrict_univ]
        filter_upwards [hFs] with z hz hn
        exact hz (fun ht => hn ⟨mem_univ _,ht⟩)
      have he := PParabolic.Analysis.Internal.weak_directional_derivative_zero_off_closed isOpen_univ
        (isClosed_univ.prod isClosed_Icc) (PParabolic.FunctionSpaces.Internal.basisVec j,0) hfs'
        (((hGp.eval_piLp j).locallyIntegrable Fact.out).locallyIntegrableOn univ) (by
          intro ψ hψ hcψ _hsψ
          simpa only [Measure.restrict_univ] using hweak j ψ hψ hcψ)
      simp only [Measure.restrict_univ] at he
      filter_upwards [he] with z hz ht
      exact hz (fun hm => ht hm.2)
    filter_upwards [Filter.eventually_all.2 hzero] with z hz ht
    apply PiLp.ext
    intro j
    exact hz j ht
  have hgstrip : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, z.2 ∉ Icc a c → g z = 0 := by
    rw [hraw]
    filter_upwards [ae_mono Measure.restrict_le_self hGstrip,ae_restrict_mem hU] with z hz hzU
    intro ht
    have he := hz ht
    rwa [show G z = g z from indicator_of_mem hzU _] at he
  obtain ⟨Z,hZp,hZ1,hZsec,s,hs,hsp,hs1⟩ :=
    PParabolic.Equation.Internal.exists_raw_capped_spatial_simultaneous_simple_approximation
      p hD b T f g M hM nonneg hf hg hf1source hfM hslices hflag
  have hfv : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hraw ▸ hf
  have hgv : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hraw ▸ hg
  have hf1v : MemLp f 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    hraw ▸ memLp_one_iff_integrable.mpr hf1source
  have hZfv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((Z t).1.1 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t.val) := hZsec.mono (fun _ ht => ht.1)
  have hZgv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((Z t).1.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t.val) := hZsec.mono (fun _ ht => ht.2.1)
  have hZ1v : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((Z t).2 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t.val) := hZsec.mono (fun _ ht => ht.2.2)
  have hZf0 := PParabolic.Equation.Internal.Lp_time_profile_zero_off_strip (fun t => (Z t).1.1) hZfv (hraw ▸ hfs)
  have hZg0 := PParabolic.Equation.Internal.Lp_time_profile_zero_off_strip (fun t => (Z t).1.2) hZgv hgstrip
  have hZ10 := PParabolic.Equation.Internal.Lp_time_profile_zero_off_strip (fun t => (Z t).2) hZ1v (hraw ▸ hfs)
  choose K v hK hKD hv using fun k =>
    PParabolic.Equation.Internal.exists_common_compact_of_capped_spatial_simple_function p D M nonneg (s k) (hs k)
  let A := fun k => PParabolic.Equation.Internal.simpleSelectionTimeSet (s k) a c
  have hv0 (k : ℕ) (i : {z // z ∈ (s k).range}) (x : PParabolic.Space n) (hx : x ∉ D) : v k i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hKD k ((hv k i).2.2.1 hm)))
  have hvg0 (k : ℕ) (i : {z // z ∈ (s k).range}) (x : PParabolic.Space n) (hx : x ∉ D) :
      PParabolic.FunctionSpaces.smoothSpatialGradient (v k i) x = 0 := by
    have hn : x ∉ tsupport (v k i) := fun hm => hx (hKD k ((hv k i).2.2.1 hm))
    apply PiLp.ext
    intro j
    change fderiv ℝ (v k i) x (PParabolic.FunctionSpaces.Internal.basisVec j) = 0
    rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]
  have hR (k : ℕ) := PParabolic.Equation.Internal.finiteSpatialSectionProfile_full_error_le hD.measurableSet hba hcT
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) (s k) (fun z => z.1.1) (v k)
    (fun i => (hv k i).1.continuous.aestronglyMeasurable.restrict) (hv0 k)
    (fun i => (hv k i).2.2.2.2.2.1) (fun t => (Z t).1.1) hfv hZfv hZf0
  have hR1 (k : ℕ) := PParabolic.Equation.Internal.finiteSpatialSectionProfile_full_error_le hD.measurableSet hba hcT
    ENNReal.one_ne_top (s k) (fun z => z.2) (v k)
    (fun i => (hv k i).1.continuous.aestronglyMeasurable.restrict) (hv0 k)
    (fun i => (hv k i).2.2.2.2.2.2.2) (fun t => (Z t).2) hf1v hZ1v hZ10
  have hS (k : ℕ) := PParabolic.Equation.Internal.finiteSpatialSectionProfile_full_error_le hD.measurableSet hba hcT
    (show p.q ≠ ∞ from ENNReal.ofReal_ne_top) (s k) (fun z => z.1.2)
    (fun i => PParabolic.FunctionSpaces.smoothSpatialGradient (v k i))
    (fun i => (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hv k i).1
      (hv k i).2.1).aestronglyMeasurable) (hvg0 k)
    (fun i => (hv k i).2.2.2.2.2.2.1) (fun t => (Z t).1.2) hgv hZgv hZg0
  have hdiffMeas (k : ℕ) : AEStronglyMeasurable (fun t => (s k t).1 - (Z t).1)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (s k).stronglyMeasurable.aestronglyMeasurable.fst.sub hZp.aestronglyMeasurable
  simp_rw [PParabolic.Equation.Internal.finiteSpatialSectionProfile_real_eq] at hR hR1
  have hRlim : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k) (v k) z-F z) p.q volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsp (fun _ => zero_le)
    intro k
    exact (hR k).2.trans (eLpNorm_mono (hdiffMeas k).fst (fun t => norm_fst_le ((s k t).1-(Z t).1)))
  have hR1lim : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k) (v k) z-F z) 1 volume) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs1
      (fun _ => zero_le) (fun k => (hR1 k).2)
  have hSp (k : ℕ) (j : Fin n) : MemLp (PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k)
      (fun i x => fderiv ℝ (v k i) x (PParabolic.FunctionSpaces.Internal.basisVec j))) p.q volume := by
    have he := (hS k).1.eval_piLp j
    simpa only [PParabolic.Equation.Internal.finiteSpatialSectionProfile_gradient_coord] using he
  have hSlim (j : Fin n) : Tendsto (fun k => eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialTimeProfile (A k)
      (fun i x => fderiv ℝ (v k i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) z-G z j) p.q volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsp (fun _ => zero_le)
    intro k
    calc
      _ ≤ eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialSectionProfile (A k) (fun i => PParabolic.FunctionSpaces.smoothSpatialGradient (v k i)) z-G z) p.q volume := by
        apply eLpNorm_mono ((hSp k j).sub (hGp.eval_piLp j)).aestronglyMeasurable
        intro z
        simpa only [Pi.sub_apply, PiLp.sub_apply,PParabolic.Equation.Internal.finiteSpatialSectionProfile_gradient_coord] using
          PiLp.norm_apply_le (PParabolic.Equation.Internal.finiteSpatialSectionProfile (A k) (fun i => PParabolic.FunctionSpaces.smoothSpatialGradient (v k i)) z-G z) j
      _ ≤ _ := (hS k).2.trans (eLpNorm_mono (hdiffMeas k).snd (fun t => norm_snd_le ((s k t).1-(Z t).1)))
  obtain ⟨a',c',φ,hba',ha'c',hc'T,hφ,hφF,hφG,hφH,hφpos⟩ :=
    PParabolic.Regularity.Internal.exists_smooth_mixed_approximation_of_finite_spatial_selections p b T a c hba hac hcT
      hFp hGp hF1 hH1 hM hFM htimeF (fun k => {z // z ∈ (s k).range}) A v K
      (fun k => PParabolic.Equation.Internal.measurableSet_simpleSelectionTimeSet (s k) a c)
      (fun k => PParabolic.Equation.Internal.simpleSelectionTimeSet_subset (s k) a c)
      (fun k => PParabolic.Equation.Internal.sum_timeIndicators_le_one_of_pairwise_disjoint _ (PParabolic.Equation.Internal.pairwise_disjoint_simpleSelectionTimeSet (s k)))
      (fun k i => (hv k i).1) (fun k i => (hv k i).2.1) hK hKD
      (fun k i => (hv k i).2.2.1) (fun k i => (hv k i).2.2.2.1)
      (fun k => (hR k).1) hSp hRlim hSlim hR1lim nonneg
      (fun hn k i => (hv k i).2.2.2.2.1 hn)
  have restrict_limit {q : ℝ≥0∞} {B C : PParabolic.Space n × ℝ → ℝ}
      (he : B =ᵐ[volume.restrict U] C) {w : ℕ → PParabolic.Space n × ℝ → ℝ}
      (hw : Tendsto (fun k => eLpNorm (fun z => w k z-B z) q volume) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (fun z => w k z-C z) q (volume.restrict U)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm (fun z => w k z-B z) q (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => zero_le)
        (fun k => eLpNorm_mono_measure _ Measure.restrict_le_self)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hFeq : F =ᵐ[volume.restrict U] f := indicator_ae_eq_restrict hU.nullMeasurableSet
  have hGeq : G =ᵐ[volume.restrict U] g := indicator_ae_eq_restrict hU.nullMeasurableSet
  have hHeq : H =ᵐ[volume.restrict U] h := indicator_ae_eq_restrict hU.nullMeasurableSet
  exact ⟨a',c',φ,hba',ha'c',hc'T,hφ,restrict_limit hFeq hφF,
    fun j => restrict_limit (hGeq.fun_comp fun z => z j) (hφG j),restrict_limit hHeq hφH,hφpos⟩

end Wiener
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Analysis.SmoothApproximation.TemporalL1
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener

private theorem exists_smooth_cutoff_exhaustion {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    ∃ χ : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k) ∧ HasCompactSupport (χ k) ∧
        tsupport (χ k) ⊆ D ∧ ∀ x, χ k x ∈ Icc 0 1) ∧
      ∀ x ∈ D, Tendsto (fun k => χ k x) atTop (𝓝 1) := by
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let K := CompactExhaustion.choice D
  have hK (k : ℕ) : IsCompact (Subtype.val '' K k) :=
    (K.isCompact k).image continuous_subtype_val
  have hKD (k : ℕ) : Subtype.val '' K k ⊆ D := by
    rintro x ⟨y,_hy,rfl⟩
    exact y.property
  choose χ hχ hcχ hsχ hχ01 hχ1 using
    fun k => PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK k) hD (hKD k)
  refine ⟨χ,fun k => ⟨hχ k,hcχ k,hsχ k,hχ01 k⟩,?_⟩
  intro x hx
  have hmem : (⟨x,hx⟩ : D) ∈ ⋃ k, K k := by rw [K.iUnion_eq]; exact mem_univ _
  obtain ⟨N,hN⟩ := mem_iUnion.mp hmem
  have he : ∀ᶠ k in atTop, χ k x = 1 := by
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hχ1 k).self_of_nhdsSet x ⟨⟨x,hx⟩,K.subset hk hN,rfl⟩
  exact tendsto_const_nhds.congr' (he.mono (fun _ hk => hk.symm))

private theorem tendsto_integral_cutoff_exhaustion {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ} (hD : IsOpen D)
    {χ : ℕ → PParabolic.Space n → ℝ} (hχ : ∀ k, Continuous (χ k))
    (hχ01 : ∀ k x, χ k x ∈ Icc 0 1)
    (hχlim : ∀ x ∈ D, Tendsto (fun k => χ k x) atTop (𝓝 1))
    {F : PParabolic.Space n × ℝ → ℝ} (hF : Integrable F (volume.restrict (D ×ˢ Ioo b T))) :
    Tendsto (fun k => ∫ z, χ k z.1*F z ∂volume.restrict (D ×ˢ Ioo b T))
      atTop (𝓝 (∫ z, F z ∂volume.restrict (D ×ˢ Ioo b T))) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
    (fun k => (((hχ k).comp continuous_fst).aestronglyMeasurable.restrict).mul hF.1) hF.norm
  · intro k
    exact Eventually.of_forall fun z => by
      change ‖χ k z.1*F z‖ ≤ ‖F z‖
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hχ01 k z.1).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 k z.1).2
  · filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    change Tendsto (fun k => χ k z.1*F z) atTop (𝓝 (F z))
    simpa only [one_mul] using (hχlim z.1 hz.1).mul_const (F z)

theorem _root_.PParabolic.Equation.Internal.compact_time_weak_derivative_zeroExtension {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T a c : ℝ)
    (hba : b < a) (_hac : a ≤ c) (hcT : c < T)
    {f h : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : Integrable h (volume.restrict (D ×ˢ Ioo b T)))
    (hs : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z*fderiv ℝ φ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z*φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, (D ×ˢ Ioo b T).indicator f z*fderiv ℝ φ z (0,1)) =
        -(∫ z, (D ×ˢ Ioo b T).indicator h z*φ z) := by
  let U := D ×ˢ Ioo b T
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hfs : ∀ᵐ z ∂volume.restrict U, z ∉ univ ×ˢ Icc a c → f z = 0 := by
    filter_upwards [hs] with z hz hn
    exact hz (fun ht => hn ⟨mem_univ _,ht⟩)
  have hhs : ∀ᵐ z ∂volume.restrict U, z.2 ∉ Icc a c → h z = 0 := by
    have he := PParabolic.Analysis.Internal.weak_directional_derivative_zero_off_closed hU
      (isClosed_univ.prod isClosed_Icc) (0,1) hfs
      (PParabolic.Analysis.Internal.mixed_memLp_locallyIntegrableOn hU le_rfl (memLp_one_iff_integrable.mpr hh)) htime
    filter_upwards [he] with z hz ht
    exact hz (fun hmem => ht hmem.2)
  obtain ⟨χ,hχ,hχlim⟩ := Wiener.exists_smooth_cutoff_exhaustion hD
  have htimeK : Icc a c ⊆ Ioo b T := fun t ht => ⟨hba.trans_le ht.1,ht.2.trans_lt hcT⟩
  obtain ⟨θ,hθ,hcθ,hsθ,_hθ01,hθ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_Ioo htimeK
  have hθval (t : ℝ) (ht : t ∈ Icc a c) : θ t = 1 := hθ1.self_of_nhdsSet t ht
  have hθder (t : ℝ) (ht : t ∈ Icc a c) : deriv θ t = 0 := by
    have he : θ =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := hθ1.filter_mono (nhds_le_nhdsSet ht)
    rw [he.deriv_eq]
    exact deriv_const t 1
  intro φ hφ hcφ
  let L : PParabolic.Space n × ℝ → ℝ := fun z => f z*fderiv ℝ φ z (0,1)
  let R : PParabolic.Space n × ℝ → ℝ := fun z => h z*φ z
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hL : Integrable L (volume.restrict U) := hf.integrable_mul
    (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1)) |>.restrict U : MemLp _ p.dual.q (volume.restrict U))
  obtain ⟨C,hC⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hR : Integrable R (volume.restrict U) := hh.mul_bdd hφ.continuous.aestronglyMeasurable.restrict
    (Eventually.of_forall (fun z => hC (mem_range_self z)))
  have hEq (k : ℕ) : (∫ z, χ k z.1*L z ∂volume.restrict U) =
      -(∫ z, χ k z.1*R z ∂volume.restrict U) := by
    let q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest (χ k) θ
    let ψ : PParabolic.Space n × ℝ → ℝ := fun z => q z*φ z
    have hq : ContDiff ℝ (⊤ : ℕ∞) q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest (hχ k).1 hθ
    have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest (hχ k).2.1 hcθ
    have hsψ : tsupport ψ ⊆ U := by
      apply tsupport_mul_subset_left.trans
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest.trans (prod_mono (hχ k).2.2.1 hsθ)
    have he := htime ψ (hq.mul hφ) hcq.mul_right hsψ
    have hl : (∫ z, f z*fderiv ℝ ψ z (0,1) ∂volume.restrict U) =
        ∫ z, χ k z.1*L z ∂volume.restrict U := by
      apply integral_congr_ae
      filter_upwards [hs] with z hz
      change f z*fderiv ℝ ψ z (0,1) = χ k z.1*(f z*fderiv ℝ φ z (0,1))
      by_cases ht : z.2 ∈ Icc a c
      · have hd : fderiv ℝ ψ z (0,1) = q z*fderiv ℝ φ z (0,1)+φ z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z := by
          rw [show ψ = q*φ from rfl,
            fderiv_mul ((hq.differentiable (by norm_num)).differentiableAt)
              ((hφ.differentiable (by norm_num)).differentiableAt)]
          rfl
        rw [hd,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative (hχ k).1 hθ]
        simp only [q,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,hθval _ ht,hθder _ ht,mul_one,mul_zero,add_zero]
        ring
      · rw [hz ht]
        simp only [zero_mul,mul_zero]
    have hr : (∫ z, h z*ψ z ∂volume.restrict U) =
        ∫ z, χ k z.1*R z ∂volume.restrict U := by
      apply integral_congr_ae
      filter_upwards [hhs] with z hz
      change h z*ψ z = χ k z.1*(h z*φ z)
      by_cases ht : z.2 ∈ Icc a c
      · simp only [ψ,q,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,hθval _ ht,mul_one]
        ring
      · rw [hz ht]
        simp only [zero_mul,mul_zero]
    rw [hl,hr] at he
    exact he
  have hLi := Wiener.tendsto_integral_cutoff_exhaustion hD (fun k => (hχ k).1.continuous)
    (fun k => (hχ k).2.2.2) hχlim hL
  have hRi := Wiener.tendsto_integral_cutoff_exhaustion hD (fun k => (hχ k).1.continuous)
    (fun k => (hχ k).2.2.2) hχlim hR
  have hEqLimit : (∫ z, L z ∂volume.restrict U) = -(∫ z, R z ∂volume.restrict U) :=
    tendsto_nhds_unique (hLi.congr hEq) hRi.neg
  have hl : (fun z => U.indicator f z*fderiv ℝ φ z (0,1)) = U.indicator L := by
    funext z
    exact (indicator_mul_left U f (fun z => fderiv ℝ φ z (0,1))).symm
  have hr : (fun z => U.indicator h z*φ z) = U.indicator R := by
    funext z
    exact (indicator_mul_left U h φ).symm
  rw [hl,hr,integral_indicator hU.measurableSet,integral_indicator hU.measurableSet]
  exact hEqLimit

theorem _root_.PParabolic.Equation.Internal.integrable_of_weak_timeDerivative_and_compact_time_support {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    {f h : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hh : Integrable h (volume.restrict (D ×ˢ Ioo b T)))
    (htsupport : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a c → f z = 0)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z*fderiv ℝ φ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z*φ z ∂volume.restrict (D ×ˢ Ioo b T))) :
    Integrable f (volume.restrict (D ×ˢ Ioo b T)) := by
  obtain ⟨a,c,hba,hac,hcT,hs⟩ := htsupport
  let U := D ×ˢ Ioo b T
  have hU : IsOpen U := hD.prod isOpen_Ioo
  let C := D ×ˢ Icc a c
  have hCU : C ⊆ U := fun z hz => ⟨hz.1,hba.trans_le hz.2.1,hz.2.2.trans_lt hcT⟩
  let F : PParabolic.Space n × ℝ → ℝ := C.indicator f
  let H : PParabolic.Space n × ℝ → ℝ := U.indicator h
  have hFae : F =ᵐ[volume] U.indicator f := by
    have hsg := (ae_restrict_iff' hU.measurableSet).mp hs
    filter_upwards [hsg] with z hz
    by_cases hzU : z ∈ U
    · by_cases ht : z.2 ∈ Icc a c
      · simp only [F,C,indicator_of_mem (show z ∈ D ×ˢ Icc a c from ⟨hzU.1,ht⟩),indicator_of_mem hzU]
      · have hzC : z ∉ C := fun hc => ht hc.2
        simp only [F,indicator_of_notMem hzC,indicator_of_mem hzU,hz hzU ht]
    · have hzC : z ∉ C := fun hc => hzU (hCU hc)
      simp only [F,indicator_of_notMem hzC,indicator_of_notMem hzU]
  have hFmem : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hf |>.ae_eq hFae.symm
  have hH : Integrable H volume := (integrable_indicator_iff hU.measurableSet).mpr hh
  have hFs : Function.support F ⊆ univ ×ˢ Icc a c := by
    intro z hz
    have hzC : z ∈ C := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    exact ⟨mem_univ _,hzC.2⟩
  have hglobal : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, F z*fderiv ℝ φ z (0,1)) = -(∫ z, H z*φ z) := by
    intro φ hφ hcφ
    calc
      _ = ∫ z, U.indicator f z*fderiv ℝ φ z (0,1) :=
        integral_congr_ae (hFae.mul EventuallyEq.rfl)
      _ = _ := PParabolic.Equation.Internal.compact_time_weak_derivative_zeroExtension p hD b T a c hba hac.le hcT
        hf hh hs htime φ hφ hcφ
  obtain ⟨hFi,_hbound⟩ := PParabolic.Equation.Internal.integrable_of_global_weak_timeDerivative_and_compact_time_support
    p hFmem hH a c hac.le hFs hglobal
  exact (integrable_indicator_iff hU.measurableSet).mp (hFi.congr hFae)

theorem _root_.PParabolic.Equation.Internal.spatial_distribution_zeroExtension_of_zeroTrace_slices {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient ((D ×ˢ Ioo b T).indicator f)
      ((D ×ˢ Ioo b T).indicator g) := by
  let U := D ×ˢ Ioo b T
  have hU : IsOpen U := hD.prod isOpen_Ioo
  let F := U.indicator f
  let G := U.indicator g
  have hF : MemLp F p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hf
  have hG : MemLp G p.q volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hg
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  intro i φ hφ hcφ
  have hL : Integrable (fun z => F z*fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) volume :=
    hF.integrable_mul (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)) : MemLp _ p.dual.q volume)
  have hR : Integrable (fun z => G z i*φ z) volume :=
    (hG.eval_piLp i).integrable_mul (hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp _ p.dual.q volume)
  rw [Measure.volume_eq_prod] at hL hR ⊢
  rw [integral_prod_symm _ hL,integral_prod_symm _ hR,← integral_neg]
  have hsg := (ae_restrict_iff' measurableSet_Ioo).mp hslices
  apply integral_congr_ae
  filter_upwards [hsg] with t hst
  by_cases ht : t ∈ Ioo b T
  · obtain ⟨u,hu,hgu⟩ := hst ht
    let w := PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) (hUD := Set.subset_univ D) u
    have hFsec : (fun x => F (x,t)) =ᵐ[volume] w.toFun := by
      have hi := (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hu
      filter_upwards [hi] with x hx
      by_cases hxD : x ∈ D
      · simpa only [F,U,indicator_of_mem (show (x,t) ∈ D ×ˢ Ioo b T from ⟨hxD,ht⟩),
          w,PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,indicator_of_mem hxD] using hx
      · simp only [F,U,indicator_of_notMem (show (x,t) ∉ D ×ˢ Ioo b T from fun h => hxD h.1),
          w,PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,indicator_of_notMem hxD]
    have hGsec : (fun x => G (x,t) i) =ᵐ[volume] (fun x => w.grad x i) := by
      have hgi : (fun x => g (x,t) i) =ᵐ[volume.restrict D] (fun x => u.grad x i) :=
        hgu.fun_comp (fun v : PParabolic.HilbertVec n => v i)
      have hi := (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp hgi
      filter_upwards [hi] with x hx
      by_cases hxD : x ∈ D
      · simpa only [G,U,indicator_of_mem (show (x,t) ∈ D ×ˢ Ioo b T from ⟨hxD,ht⟩),
          w,PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,indicator_of_mem hxD] using hx
      · simp only [G,U,indicator_of_notMem (show (x,t) ∉ D ×ˢ Ioo b T from fun h => hxD h.1),
          PiLp.zero_apply,w,PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness,indicator_of_notMem hxD]
    have hsect : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ (x,t)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    have he := w.hasWeakGradient i (fun x => φ (x,t)) hsect
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcφ t) (Set.subset_univ _)
    rw [Measure.restrict_univ] at he
    have hd (x : PParabolic.Space n) : fderiv ℝ (fun x => φ (x,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section (hφ.differentiable (by norm_num)) x t (PParabolic.FunctionSpaces.Internal.basisVec i)
    simp_rw [hd] at he
    calc
      _ = ∫ x, w.toFun x*fderiv ℝ φ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) :=
        integral_congr_ae (hFsec.mul EventuallyEq.rfl)
      _ = -(∫ x, w.grad x i*φ (x,t)) := he
      _ = _ := congrArg Neg.neg (integral_congr_ae (hGsec.mul EventuallyEq.rfl)).symm
  · have hF0 (x : PParabolic.Space n) : F (x,t) = 0 := indicator_of_notMem (s := U) (fun h => ht h.2) _
    have hG0 (x : PParabolic.Space n) : G (x,t) = 0 := indicator_of_notMem (s := U) (fun h => ht h.2) _
    simp only [hF0,hG0,PiLp.zero_apply,zero_mul,integral_zero,neg_zero]

end Wiener
end

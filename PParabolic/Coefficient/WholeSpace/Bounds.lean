/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Basic
public import PParabolic.Coefficient.Capacity.Reference
public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Equation.Weak.Testing.TestDerivatives
public import PParabolic.Regularity.Coefficient.Harnack.Tests

@[expose] public section

/-! Zero prehistory and centered-ball exhaustion in `subsec:whole-space-potentials`. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)
open Analysis (smoothTransitionPrimitive hasDerivAt_smoothTransitionPrimitive)
open Coefficient.Internal (ambientCompactBalayage)
open Equation.Internal.Comparison (comparisonBox_closure spatialBox_closure_isCompact spatialBox_isOpen)
open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient)
open Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative
  testSpatialGradient_mul_time testTimeDerivative_mul_time)

variable {n : ℕ}

private theorem falling_time_deriv (T t : ℝ) :
    deriv (fun r => expNegInvGlue (T - r)) t = -((T - t)⁻¹ ^ 2 * expNegInvGlue (T - t)) := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (T - t)
  simp at h
  simpa only [Function.comp_def, zero_sub, mul_neg, mul_one, inv_pow] using
    (h.comp t ((hasDerivAt_const t T).sub (hasDerivAt_id t))).deriv

private theorem primitive_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    smoothTransitionPrimitive r = 0 := by
  rw [smoothTransitionPrimitive, intervalIntegral.integral_symm, neg_eq_zero,
    intervalIntegral.integral_of_le hr]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc r 0) measurableSet_Ioc] with t ht
  exact Real.smoothTransition.zero_of_nonpos ht.2

/-- The box maximum principle against a constant for the ambient majorant test.
Use a smooth positive-level test whose cutoff falls on the compact active set. -/
private theorem comparison_box_le_height {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {lo hi : Space n} {s t c : ℝ} (hst : s < t)
    {u : Space n × ℝ → ℝ} (hcont : ContinuousOn u (closure (comparisonBox lo hi s t)))
    (hu : Coefficient.IsParabolic p A (comparisonBox lo hi s t) u)
    (hbd : ∀ y ∈ comparisonBoundary lo hi s t, u y ≤ c) :
    ∀ z ∈ comparisonBox lo hi s t, u z ≤ c := by
  intro z hz
  by_contra! hcz
  obtain ⟨k, hck, hkz⟩ := exists_between hcz
  obtain ⟨T, hzT, hTt⟩ := exists_between hz.2.2
  let D := spatialBox lo hi
  let B := comparisonBox lo hi s t
  let K := (closure D ×ˢ Icc s T) ∩ u ⁻¹' Ici k
  have hD : IsOpen D := spatialBox_isOpen lo hi
  have hKbox : closure D ×ˢ Icc s T ⊆ closure B := by
    rw [show closure B = closure D ×ˢ Icc s t from comparisonBox_closure lo hi hst]
    exact prod_mono Subset.rfl (Icc_subset_Icc_right hTt.le)
  have hC : IsCompact (closure D ×ˢ Icc s T) :=
    (spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  have hK : IsCompact K := hC.of_isClosed_subset
    ((hcont.mono hKbox).preimage_isClosed_of_isClosed hC.isClosed isClosed_Ici) inter_subset_left
  have hzK : z ∈ K := ⟨⟨subset_closure hz.1, hz.2.1.le, hzT.le⟩, hkz.le⟩
  have hKinside : K ⊆ D ×ˢ Ioc s T := by
    rintro y ⟨⟨hyD, hys, hyT⟩, hyk⟩
    have hb : y ∉ comparisonBoundary lo hi s t := fun hy => (hck.trans_le hyk).not_ge (hbd y hy)
    refine ⟨?_, ?_, hyT⟩
    · by_contra hy
      exact hb (Or.inr ⟨⟨hyD, by simpa only [(spatialBox_isOpen lo hi).interior_eq] using hy⟩, hys, hyT.trans hTt.le⟩)
    · exact lt_of_le_of_ne hys (fun he => hb (Or.inl ⟨hyD, mem_singleton_iff.mpr he.symm⟩))
  obtain ⟨L, hL, hproj, hLD⟩ := exists_compact_between (hK.image continuous_fst) hD
    (show Prod.fst '' K ⊆ D from by
      rintro x ⟨y, hy, rfl⟩
      exact (hKinside hy).1)
  let V := interior L
  have hV : IsOpen V := isOpen_interior
  have hVL : closure V ⊆ L := closure_minimal interior_subset hL.isClosed
  have hcV : IsCompact (closure V) := hL.of_isClosed_subset isClosed_closure hVL
  have hbV : Bornology.IsBounded V := hcV.isBounded.subset subset_closure
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn ⟨z, hzK⟩ continuous_snd.continuousOn
  obtain ⟨d, hsd, hd₀⟩ := exists_between (hKinside hy₀).2.1
  obtain ⟨e, hTe, het⟩ := exists_between hTt
  obtain ⟨b, heb, hbt⟩ := exists_between het
  have hde : d < e := hd₀.trans ((hKinside hy₀).2.2.trans_lt hTe)
  have hKinner : K ⊆ spaceTimeCylinder V d e := fun y hy =>
    ⟨hproj ⟨y, hy, rfl⟩, hd₀.trans_le (hmin hy), (hKinside hy).2.2.trans_lt hTe⟩
  have hbuffer : closure V ×ˢ Icc d b ⊆ B := fun y hy =>
    ⟨hLD (hVL hy.1), hsd.trans_le hy.2.1, hy.2.2.trans_lt hbt⟩
  have hsub : spaceTimeCylinder V d b ⊆ B := fun y hy =>
    hbuffer ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hinner : spaceTimeCylinder V d e ⊆ B :=
    (prod_mono Subset.rfl (Ioo_subset_Ioo_right heb.le)).trans hsub
  obtain ⟨χ, hχ, hcχ, hsχ, hχrange, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hK (hV.prod isOpen_Ioo) hKinner
  let θ (r : ℝ) := expNegInvGlue (T - r)
  let φ (y : Space n × ℝ) := θ y.2 * χ y
  have hθ : ContDiff ℝ ∞ θ := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hφ : ContDiff ℝ ∞ φ := (hθ.comp contDiff_snd).mul hχ
  have hsφχ : tsupport φ ⊆ tsupport χ := closure_mono fun y hy hzero => hy (mul_eq_zero_of_right _ hzero)
  have hcφ : HasCompactSupport φ := hcχ.of_isClosed_subset isClosed_closure hsφχ
  have hφ0 (y : Space n × ℝ) : 0 ≤ φ y := mul_nonneg (expNegInvGlue.nonneg _) (hχrange y).1
  have hder (y : Space n × ℝ) (hy : y ∈ K) :
      testSpatialGradient φ y = 0 ∧ testTimeDerivative φ y = deriv θ y.2 := by
    have heq : χ =ᶠ[𝓝 y] fun _ => 1 := (nhds_le_nhdsSet hy) hχone
    have hf : fderiv ℝ χ y = 0 := by simpa only [fderiv_const_apply] using heq.fderiv_eq (𝕜 := ℝ)
    have hv := heq.eq_of_nhds
    rw [testSpatialGradient_mul_time θ χ hθ hχ, testTimeDerivative_mul_time θ χ hθ hχ, hv]
    have hspace : testSpatialGradient χ y = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ χ y _ = 0
      rw [hf]
      rfl
    have htime : testTimeDerivative χ y = 0 := by
      change fderiv ℝ χ y _ = 0
      rw [hf]
      rfl
    simp only [hspace, htime, smul_zero, mul_one, mul_zero, add_zero, and_self]
  have hθzero (r : ℝ) (hr : T ≤ r) : θ r = 0 ∧ deriv θ r = 0 := by
    have hzero := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hr)
    change expNegInvGlue (T - r) = 0 ∧ deriv (fun x => expNegInvGlue (T - x)) r = 0
    simp only [falling_time_deriv, hzero, mul_zero, neg_zero, and_self]
  have hφsign (y : Space n × ℝ) (hy : y ∈ spaceTimeCylinder V d e) (hky : k < u y) :
      testSpatialGradient φ y = 0 ∧ testTimeDerivative φ y ≤ 0 := by
    by_cases hyT : y.2 ≤ T
    · have hyB := hinner hy
      have hyK : y ∈ K := ⟨⟨subset_closure hyB.1, hyB.2.1.le, hyT⟩, hky.le⟩
      refine ⟨(hder y hyK).1, ?_⟩
      rw [(hder y hyK).2, show deriv θ y.2 = _ from falling_time_deriv T y.2]
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
    · obtain ⟨hval, hdval⟩ := hθzero y.2 (le_of_not_ge hyT)
      rw [testSpatialGradient_mul_time θ χ hθ hχ, testTimeDerivative_mul_time θ χ hθ hχ,
        hval, hdval, zero_smul, zero_mul, zero_mul, add_zero]
      exact ⟨rfl, le_rfl⟩
  let w (y : Space n × ℝ) := u y + (-k)
  obtain ⟨G, hG⟩ := hu.2
  have hsol := hG.add_const (-k)
  have hweak : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder V d b) w G := by
    have hr := hsol.restrict (hV.prod isOpen_Ioo) hsub
    exact ⟨hr.1, fun ψ _ => (hr.2 ψ).le⟩
  have hE := hsol.1.rawEnergy.2.2 V hV hcV d b (hde.trans heb) hbuffer
  have hEe := hsol.1.rawEnergy.2.2 V hV hcV d e hde
    (fun y hy => hbuffer ⟨hy.1, hy.2.1, hy.2.2.trans heb.le⟩)
  let J := smoothTransitionPrimitive
  have hJ' (r : ℝ) : HasDerivAt J (Real.smoothTransition r) r :=
    hasDerivAt_smoothTransitionPrimitive r
  have hJ : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hJ' r).differentiableAt, by
      simpa only [funext fun r => (hJ' r).deriv] using Real.smoothTransition.continuous⟩
  obtain ⟨M, _, hM⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hineq := Harnack.Internal.renormalized_sub_nonpos_of_bounded_multiplier
    (ν := ν) (Λ := Λ) hV hbV
    le_rfl hde heb hweak hE hφ1 hcφ (hsφχ.trans hsχ) hφ0 Real.smoothTransition.contDiff hJ hJ'
    Real.smoothTransition.nonneg Real.smoothTransition.le_one hM
  obtain ⟨hTi, _⟩ := Harnack.renormalized_pairings_integrable (ν := ν) (Λ := Λ) (A := A)
    hbV hEe.value_memLp hEe.gradient_memLp hφ1 hcφ Real.smoothTransition.contDiff hJ hJ'
    (fun r => (abs_of_nonneg (Real.smoothTransition.nonneg r)).trans_le
      (Real.smoothTransition.le_one r)) hM
  let μ := cylinderMeasure V d e
  have hμ : μ = volume.restrict (spaceTimeCylinder V d e) := Measure.prod_restrict _ _
  have hmem : ∀ᵐ y ∂μ, y ∈ spaceTimeCylinder V d e :=
    hμ.symm ▸ ae_restrict_mem (hV.prod isOpen_Ioo).measurableSet
  have htime : ∀ᵐ y ∂μ, J (w y) * testTimeDerivative φ y ≤ 0 := by
    filter_upwards [hmem] with y hy
    by_cases hw : 0 < w y
    · have hj : 0 ≤ J (w y) :=
        intervalIntegral.integral_nonneg_of_forall hw.le Real.smoothTransition.nonneg
      exact mul_nonpos_of_nonneg_of_nonpos hj (hφsign y hy (by linarith only [hw])).2
    · rw [show J (w y) = 0 from primitive_zero_of_nonpos (le_of_not_gt hw), zero_mul]
  have hflux : ∀ᵐ y ∂μ, 0 ≤ inner ℝ (A y (G y)) (nonlinearGradient φ Real.smoothTransition w G y) := by
    filter_upwards [hmem, Harnack.ae_flux_bounds p (ν := ν) (Λ := Λ) A
      (hμ.symm ▸ Measure.restrict_le_self)] with y hy hAy
    have hmain : 0 ≤ (φ y * deriv Real.smoothTransition (w y)) * inner ℝ (A y (G y)) (G y) :=
      mul_nonneg (mul_nonneg (hφ0 y) Real.smoothTransition.monotone.deriv_nonneg)
        ((mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
          (Real.rpow_nonneg (norm_nonneg _) _)).trans (hAy (G y) 0).1)
    have hcross : Real.smoothTransition (w y) • testSpatialGradient φ y = 0 := by
      by_cases hw : 0 < w y
      · rw [(hφsign y hy (by linarith only [hw])).1, smul_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (le_of_not_gt hw), zero_smul]
    simpa only [nonlinearGradient, hcross, add_zero, real_inner_smul_right] using hmain
  have hzero : (∫ y, -(J (w y) * testTimeDerivative φ y) ∂μ) = 0 := by
    rw [integral_neg]
    have hnonneg := integral_nonneg_of_ae hflux
    exact le_antisymm (by linarith only [hineq, hnonneg])
      (neg_nonneg.mpr (integral_nonpos_of_ae htime))
  have hae := (integral_eq_zero_iff_of_nonneg_ae (htime.mono fun _ hy => neg_nonneg.mpr hy)
    hTi.neg).mp hzero
  have hcontW : ContinuousOn w (spaceTimeCylinder V d e) :=
    (hcont.mono (hinner.trans subset_closure)).add continuousOn_const
  have hcontD : Continuous (testTimeDerivative φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcontT : ContinuousOn (fun y => -(J (w y) * testTimeDerivative φ y))
      (spaceTimeCylinder V d e) :=
    ((hJ.continuous.comp_continuousOn hcontW).mul hcontD.continuousOn).neg
  rw [hμ] at hae
  have hat := Measure.eqOn_open_of_ae_eq hae (hV.prod isOpen_Ioo) hcontT continuousOn_const (hKinner hzK)
  have hJz : 0 < J (w z) := by
    have hwz : 0 < w z := by dsimp [w]; linarith only [hkz]
    apply intervalIntegral.integral_pos hwz Real.smoothTransition.continuous.continuousOn
    · exact fun r _ => Real.smoothTransition.nonneg r
    · exact ⟨w z, right_mem_Icc.mpr hwz.le, Real.smoothTransition.pos_of_pos hwz⟩
  have hdtz : testTimeDerivative φ z < 0 := by
    rw [(hder z hzK).2, show deriv θ z.2 = _ from falling_time_deriv T z.2]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (sub_pos.mpr hzT).ne'))
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hzT)))
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg hJz hdtz)).ne' hat

/-- A parabolic function on a comparison box is bounded above by its boundary height. -/
theorem _root_.PParabolic.Coefficient.Internal.comparisonBox_le_height
    {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] {lo hi : Space n} {s t c : ℝ} (hst : s < t)
    {u : Space n × ℝ → ℝ} (hcont : ContinuousOn u (closure (comparisonBox lo hi s t)))
    (hu : Coefficient.IsParabolic p A (comparisonBox lo hi s t) u)
    (hbd : ∀ y ∈ comparisonBoundary lo hi s t, u y ≤ c) :
    ∀ z ∈ comparisonBox lo hi s t, u z ≤ c :=
  PParabolic.Coefficient.Internal.comparison_box_le_height (ν := ν) (Λ := Λ) hst hcont hu hbd

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, the structural whole-space potential of
the height obstacle on a compact set vanishes at points strictly earlier than every source time. -/
theorem wholeSpaceZeroPrehistory (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (z : Space n × ℝ)
    (hz : ∀ y ∈ K, z.2 < y.2) : ambientCompactBalayage p A K a z = 0 := by
  classical
  let v (y : Space n × ℝ) : EReal := if z.2 < y.2 then (a : EReal) else 0
  have haE : (0 : EReal) ≤ a := by exact_mod_cast ha.le
  have hv0 (y : Space n × ℝ) : 0 ≤ v y := by
    dsimp [v]
    split_ifs
    · exact haE
    · exact le_rfl
  have hsuper : Internal.IsSuperparabolic p A univ v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y _ r hr
      by_cases hy : z.2 < y.2
      · apply mem_nhdsWithin_of_mem_nhds
        filter_upwards [continuous_snd.continuousAt (Ioi_mem_nhds hy)] with x hx
        change z.2 < x.2 at hx
        simpa only [v, if_pos hx] using (show r < (a : EReal) by simpa only [v, if_pos hy] using hr)
      · have hr0 : r < 0 := by simpa only [v, if_neg hy] using hr
        exact Eventually.of_forall fun x => hr0.trans_le (hv0 x)
    · intro y _
      by_cases hy : z.2 < y.2
      · simpa only [v, if_pos hy] using EReal.coe_ne_bot a
      · simpa only [v, if_neg hy, EReal.coe_zero] using EReal.coe_ne_bot (0 : ℝ)
    · intro y _
      apply subset_closure
      refine ⟨mem_univ _, ?_⟩
      by_cases hy : z.2 < y.2
      · simpa only [v, if_pos hy] using EReal.coe_ne_top a
      · simpa only [v, if_neg hy, EReal.coe_zero] using EReal.coe_ne_top (0 : ℝ)
    · intro lo hi s t _ hst _ u huc hu hbd y hy
      by_cases hzy : z.2 < y.2
      · rw [show v y = (a : EReal) from if_pos hzy]
        apply EReal.coe_le_coe_iff.mpr
        refine comparison_box_le_height (ν := ν) (Λ := Λ) hst huc hu ?_ y hy
        intro x hx
        apply EReal.coe_le_coe_iff.mp ((hbd x hx).trans ?_)
        dsimp [v]
        split_ifs
        · exact le_rfl
        · exact haE
      · let b := min t z.2
        have hsb : s < b := lt_min hst (hy.2.1.trans_le (le_of_not_gt hzy))
        have hsub : comparisonBox lo hi s b ⊆ comparisonBox lo hi s t :=
          fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le (min_le_left _ _)⟩
        have hcont := huc.mono (closure_mono hsub)
        have hsmall : Coefficient.IsParabolic p A (comparisonBox lo hi s b) u :=
          ⟨hu.1.mono hsub, hu.2.restrict ((spatialBox_isOpen lo hi).prod isOpen_Ioo) hsub⟩
        have hbd0 (x : Space n × ℝ) (hx : x ∈ comparisonBoundary lo hi s b) : u x ≤ 0 := by
          have hx' : x ∈ comparisonBoundary lo hi s t := by
            rcases hx with hx | hx
            · exact Or.inl hx
            · exact Or.inr ⟨hx.1, hx.2.1, hx.2.2.trans (min_le_left _ _)⟩
          have hxb : x.2 ≤ b := by
            rcases hx with hx | hx
            · exact (mem_singleton_iff.mp hx.2).trans_le hsb.le
            · exact hx.2.2
          apply (EReal.coe_le_coe_iff.mp ?_)
          simpa only [v, if_neg (not_lt.mpr (hxb.trans (min_le_right _ _))), EReal.coe_zero] using hbd x hx'
        have hle := comparison_box_le_height (ν := ν) (Λ := Λ) hsb hcont hsmall hbd0
        have hycl : y ∈ closure (comparisonBox lo hi s b) := by
          rw [comparisonBox_closure lo hi hsb]
          exact ⟨subset_closure hy.1, hy.2.1.le, le_min hy.2.2.le (le_of_not_gt hzy)⟩
        have hyle := closure_minimal
          (s := comparisonBox lo hi s b) (t := closure (comparisonBox lo hi s b) ∩ u ⁻¹' Iic 0)
          (fun x hx => ⟨subset_closure hx, hle x hx⟩)
          (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic) hycl
        rw [show v y = 0 from if_neg hzy, ← EReal.coe_zero]
        exact EReal.coe_le_coe_iff.mpr hyle.2
  have hv : v ∈ Internal.pointwiseMajorants p A univ (K.indicator fun _ => a) := by
    refine ⟨hsuper, fun y _ => ⟨hv0 y, ?_⟩⟩
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, show v y = (a : EReal) from if_pos (hz y hy)]
    · simpa only [indicator_of_notMem hy, EReal.coe_zero] using hv0 y
  unfold ambientCompactBalayage
  have hreg := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope univ isOpen_univ
    (Internal.pointwiseReduction p A univ (K.indicator fun _ => a))
  apply le_antisymm
  · have hupper := iInf_le (fun w : Internal.pointwiseMajorants p A univ (K.indicator fun _ => a) => w.val z)
      ⟨v, hv⟩
    apply (hreg.2.1 z (mem_univ z)).trans
    change (⨅ w : Internal.pointwiseMajorants p A univ (K.indicator fun _ => a), w.val z) ≤ 0
    simpa only [v, if_neg (lt_irrefl _)] using hupper
  · exact hreg.2.2 (fun _ => 0) lowerSemicontinuousOn_const
      (fun y hy => le_iInf fun w => (w.property.2 y hy).1) z (mem_univ z)

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, the structural compact balayages on a
cofinal increasing sequence of centered-ball references with common bottom, height and compact
obstacle increase to the whole-space compact balayage at points in every reference cylinder. -/
theorem monotone_and_tendsto_wholeSpaceCompactBalayage (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (z : Space n × ℝ)
    (b₀ : ℝ) (hb₀ : K ⊆ {y | b₀ < y.2}) (hbz : b₀ < z.2) (d : ℕ → CapacityDatum n)
    (hKj : ∀ i, (d i).compactSet = K) (haj : ∀ i, (d i).height = a)
    (hbottom : ∀ i, (d i).bottom = b₀)
    (hs : ∀ i, ∃ R : ℝ, 0 < R ∧ (d i).domain.carrier = euclideanBall R)
    (hz : ∀ i, z ∈ cylinder (d i).toReferenceCylinder)
    (hmono : Monotone (fun i => continuation (d i).domain (d i).bottom))
    (hcover : ∀ R : ℝ, 0 < R → ∃ i,
      (euclideanBall R ×ˢ Ioi b₀ : Set (Space n × ℝ)) ⊆ continuation (d i).domain (d i).bottom) :
    Monotone (fun i => Internal.cylinderReduction p A (d i) ⟨z, hz i⟩) ∧
    Tendsto (fun i => Internal.cylinderReduction p A (d i) ⟨z, hz i⟩) atTop
      (𝓝 (Internal.wholeSpaceCompactBalayage p A b₀ K hK hb₀ a ha ⟨z, hbz⟩)) := by
  let ψ := K.indicator (fun _ => a)
  have hsupport : tsupport ψ = K := by
    refine le_antisymm (closure_minimal Set.support_indicator_subset hK.isClosed) ?_
    intro y hy
    apply subset_closure
    exact Function.mem_support.mpr (by simpa only [ψ, indicator_of_mem hy] using ha.ne')
  let ray (i : ℕ) := continuation (d i).domain (d i).bottom
  let ballRay (R : {R : ℝ // 0 < R}) : Set (Space n × ℝ) :=
    continuation (ReferenceDomain.ofBall R.val R.property) b₀
  let I := {R : {R : ℝ // 0 < R} // tsupport ψ ⊆ ballRay R ∧ z ∈ ballRay R}
  let value (U : Set (Space n × ℝ)) := Analysis.Comparison.lowerRegularization U
    (Internal.pointwiseReduction p A U ψ) z
  let u (i : ℕ) := Internal.cylinderReduction p A (d i) ⟨z, hz i⟩
  have hu (i : ℕ) : u i = value (ray i) := by
    change Analysis.Comparison.lowerRegularization (ray i)
      (Internal.pointwiseReduction p A (ray i) ((d i).compactSet.indicator fun _ => (d i).height)) z = _
    rw [hKj, haj]
  have hzRay (i : ℕ) : z ∈ ray i := cylinder_subset_continuation _ (hz i)
  have hKRay (i : ℕ) : K ⊆ ray i := by
    rw [← hKj i]
    exact (d i).subset.trans (cylinder_subset_continuation _)
  have hle (e : CapacityDatum n) (heK : e.compactSet = K) (hea : e.height = a)
      (hez : z ∈ continuation e.domain e.bottom) {V : Set (Space n × ℝ)}
      (hV : IsOpen V) (hsub : continuation e.domain e.bottom ⊆ V) :
      value (continuation e.domain e.bottom) ≤ value V := by
    have h := compactBalayageMonoReference hn p hp ν Λ ν₁ A e V hV hsub ⟨z, hez⟩
    change Analysis.Comparison.lowerRegularization _
      (Internal.pointwiseReduction p A _ (e.compactSet.indicator fun _ => e.height)) z ≤
      Analysis.Comparison.lowerRegularization V
        (Internal.pointwiseReduction p A V (e.compactSet.indicator fun _ => e.height)) z at h
    simpa only [heK, hea, value, ψ] using h
  have hMonotone : Monotone u := by
    intro i j hij
    rw [hu i, hu j]
    exact hle (d i) (hKj i) (haj i) (hzRay i) (isOpen_continuation _ _) (hmono hij)
  have hsup : (⨆ i, u i) = ⨆ R : I, value (ballRay R.val) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      obtain ⟨R, hR, hcarrier⟩ := hs i
      have hball : ray i = ballRay ⟨R, hR⟩ := by
        change (d i).domain.carrier ×ˢ Ioi (d i).bottom = euclideanBall R ×ˢ Ioi b₀
        rw [hcarrier, hbottom]
      let r : I := ⟨⟨R, hR⟩, hsupport.symm ▸ hball ▸ hKRay i, hball ▸ hzRay i⟩
      exact le_iSup_of_le r ((hu i).trans (congrArg value hball)).le
    · refine iSup_le fun R => ?_
      obtain ⟨i, hi⟩ := hcover R.val.val R.val.property
      have hKball : K ⊆ ballRay R.val := hsupport ▸ R.property.1
      have hbt : b₀ < (d 0).top := by
        rw [← hbottom 0]
        exact (d 0).bottom_lt_top
      -- The first datum's top already lies strictly after every point of K.
      have hKtop (y : Space n × ℝ) (hy : y ∈ K) : y.2 < (d 0).top :=
        ((d 0).subset (hKj 0 ▸ hy)).2.2
      let ballDatum : CapacityDatum n :=
        ⟨⟨ReferenceDomain.ofBall R.val.val R.val.property, b₀, (d 0).top, hbt⟩,
          a, K, ha, hK, fun y hy => ⟨(hKball hy).1, (hKball hy).2, hKtop y hy⟩⟩
      have hleBall := hle ballDatum rfl rfl R.property.2 (isOpen_continuation _ _) hi
      exact le_iSup_of_le i (hleBall.trans_eq (hu i).symm)
  refine ⟨hMonotone, ?_⟩
  change Tendsto u atTop (𝓝 (⨆ R : I, value (ballRay R.val)))
  rw [← hsup]
  exact tendsto_atTop_iSup hMonotone

end PParabolic.Coefficient.Internal

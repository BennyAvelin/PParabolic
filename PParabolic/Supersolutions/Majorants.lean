/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.RawCoherentAdapters

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal
namespace Wiener.Comparison


private theorem comparisonBox_high_set_compact {n : ℕ} (a b : PParabolic.Space n)
    {s t T c ε : ℝ} (hst : s < t) (hT : T ≤ t) (hε : 0 < ε)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hh : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hb : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, h z ≤ c) :
    IsCompact ((closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s T) ∩ h ⁻¹' Ici (c+ε)) ∧
    ((closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s T) ∩ h ⁻¹' Ici (c+ε)) ⊆
      PParabolic.Analysis.Comparison.spatialBox a b ×ˢ Ioc s T := by
  have hcompact := (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).prod (isCompact_Icc (a := s) (b := T))
  have hsub : closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s T ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact prod_mono Subset.rfl (Icc_subset_Icc_right hT)
  refine ⟨hcompact.of_isClosed_subset
    ((hh.mono hsub).preimage_isClosed_of_isClosed hcompact.isClosed isClosed_Ici)
    inter_subset_left, ?_⟩
  rintro z ⟨⟨hz, hsz, hzT⟩, hhigh⟩
  have hnot : z ∉ PParabolic.Analysis.Comparison.comparisonBoundary a b s t := by
    intro hmem
    have hc := hb z hmem
    change c+ε ≤ h z at hhigh
    linarith only [hc, hhigh, hε]
  have hlt : s < z.2 := by
    apply lt_of_le_of_ne hsz
    intro heq
    apply hnot
    exact Or.inl ⟨hz, mem_singleton_iff.mpr heq.symm⟩
  have hx : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox a b := by
    by_contra houtside
    apply hnot
    apply Or.inr
    refine ⟨?_, hsz, hzT.trans hT⟩
    rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).frontier_eq]
    exact ⟨hz, houtside⟩
  exact ⟨hx, hlt, hzT⟩

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.compact_spatial_cutoff {n : ℕ} {K V : Set (PParabolic.Space n)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (χ : PParabolic.Space n → ℝ) (L : ℝ≥0), LipschitzWith L χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1) := by
  rcases K.eq_empty_or_nonempty with hzero | hne
  · subst K
    refine ⟨fun _ => 0, 0, LipschitzWith.const 0, ?_, ?_, ?_, ?_⟩
    · change HasCompactSupport (0 : PParabolic.Space n → ℝ)
      exact HasCompactSupport.zero
    · change tsupport (0 : PParabolic.Space n → ℝ) ⊆ V
      rw [tsupport_zero]
      exact empty_subset V
    · intro x; exact ⟨le_rfl, zero_le_one⟩
    · intro x hx; exact False.elim hx
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  let α : ℝ := 2/δ
  have hα : 0 < α := div_pos (by norm_num) hδ
  have hαδ : α*δ = 2 := div_mul_cancel₀ 2 hδ.ne'
  let f : PParabolic.Space n → ℝ := fun x => 2-α*Metric.infDist x K
  have hf : LipschitzWith ⟨α, hα.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := (Metric.lipschitz_infDist_pt K).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    change |f x-f y| ≤ α*dist x y
    rw [show f x-f y = -(α*(Metric.infDist x K-Metric.infDist y K)) by dsimp only [f]; ring,
      abs_neg, abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left hd hα.le
  let χ : PParabolic.Space n → ℝ := fun x => max (min (f x) 1) 0
  have hχ : LipschitzWith ⟨α, hα.le⟩ χ := (hf.min_const 1).max_const 0
  have hs : Function.support χ ⊆ Metric.thickening δ K := by
    intro x hx
    apply (Metric.mem_thickening_iff_infDist_lt hne).mpr
    have hfpos : 0 < f x := by
      by_contra hbad
      have hz : χ x = 0 := by
        exact max_eq_right ((min_le_left _ _).trans (le_of_not_gt hbad))
      exact hx hz
    dsimp only [f] at hfpos
    nlinarith only [hfpos, hα, hαδ]
  have hts : tsupport χ ⊆ Metric.cthickening δ K :=
    (closure_mono hs).trans (Metric.closure_thickening_subset_cthickening _ _)
  refine ⟨χ, ⟨α, hα.le⟩, hχ,
    (hK.cthickening).of_isClosed_subset isClosed_closure hts, hts.trans hδV, ?_, ?_⟩
  · intro x
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  · intro x hx
    have hn : Metric.thickening (δ/2) K ∈ 𝓝 x :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (half_pos hδ) K hx)
    filter_upwards [hn] with y hy
    have hd := (Metric.mem_thickening_iff_infDist_lt hne).mp hy
    have hf1 : 1 ≤ f y := by
      dsimp only [f]
      nlinarith only [hd, hα, hαδ]
    exact (congrArg (fun r : ℝ => max r 0) (min_eq_right hf1)).trans (max_eq_left zero_le_one)

private theorem affine_real_lipschitz (α β : ℝ) :
    LipschitzWith ‖α‖₊ (fun t : ℝ => α*t+β) := by
  apply LipschitzWith.of_dist_le_mul
  intro t r
  rw [Real.dist_eq, Real.dist_eq,
    show (α*t+β)-(α*r+β) = α*(t-r) by ring, abs_mul]
  rfl

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow (A d B t : ℝ) : ℝ :=
  max (min ((t-A)/d) 1) 0 * max (min ((B-t)/(B-A)) 1) 0

private theorem fallingTimeWindow_unit (A d B t : ℝ) :
    0 ≤ PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B t ∧ PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B t ≤ 1 := by
  have hleft : 0 ≤ max (min ((t-A)/d) 1) 0 := le_max_right _ _
  have hright : 0 ≤ max (min ((B-t)/(B-A)) 1) 0 := le_max_right _ _
  exact ⟨mul_nonneg hleft hright,
    mul_le_one₀ (max_le (min_le_right _ _) zero_le_one) hright
      (max_le (min_le_right _ _) zero_le_one)⟩

private theorem fallingTimeWindow_lipschitz (A d B : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B) := by
  have hl : LipschitzWith ‖d⁻¹‖₊ (fun t : ℝ => (t-A)/d) := by
    convert affine_real_lipschitz d⁻¹ (-A/d) using 1
    funext t; ring
  have hr : LipschitzWith ‖(-(B-A)⁻¹)‖₊ (fun t : ℝ => (B-t)/(B-A)) := by
    convert affine_real_lipschitz (-(B-A)⁻¹) (B/(B-A)) using 1
    funext t; ring
  exact ⟨_, PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs
    ((hl.min_const 1).max_const 0) ((hr.min_const 1).max_const 0)
    (fun _ => ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩)
    (fun _ => ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩)⟩

private theorem fallingTimeWindow_zero {A d B t : ℝ} (hd : 0 < d) (hAB : A < B)
    (ht : t ≤ A ∨ B ≤ t) : PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B t = 0 := by
  rcases ht with ht | ht
  · have hh : (t-A)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le
    exact mul_eq_zero_of_left (max_eq_right ((min_le_left _ _).trans hh)) _
  · have hh : (B-t)/(B-A) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hAB).le
    exact mul_eq_zero_of_right _ (max_eq_right ((min_le_left _ _).trans hh))

private theorem fallingTimeWindow_support {A d B : ℝ} (hd : 0 < d) (hAB : A < B) :
    tsupport (PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B) ⊆ Icc A B ∧
      HasCompactSupport (PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B) := by
  have hs : Function.support (PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B) ⊆ Icc A B := by
    intro t ht
    by_contra hbad
    exact ht (fallingTimeWindow_zero hd hAB (by
      rcases not_and_or.mp hbad with h | h
      · exact Or.inl (le_of_not_ge h)
      · exact Or.inr (le_of_not_ge h)))
  have hts := closure_minimal hs isClosed_Icc
  exact ⟨hts, isCompact_Icc.of_isClosed_subset isClosed_closure hts⟩

private theorem fallingTimeWindow_affine {A d B t : ℝ} (hd : 0 < d)
    (ht : A+d < t) (htB : t < B) :
    PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B =ᶠ[𝓝 t] (fun r => (B-r)/(B-A)) := by
  filter_upwards [Ioo_mem_nhds ht htB] with r hr
  have hAr : A < r := lt_trans (lt_add_of_pos_right A hd) hr.1
  have hAB : A < B := hAr.trans hr.2
  have hleft : 1 ≤ (r-A)/d := (le_div_iff₀ hd).mpr (by linarith only [hr.1])
  have hright0 : 0 ≤ (B-r)/(B-A) := div_nonneg (sub_pos.mpr hr.2).le (sub_pos.mpr hAB).le
  have hright1 : (B-r)/(B-A) ≤ 1 :=
    (div_le_one (sub_pos.mpr hAB)).mpr (by linarith only [hAr])
  simp only [PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow, min_eq_right hleft, max_eq_left zero_le_one,
    min_eq_left hright1, max_eq_left hright0, one_mul]

open LocalEnergy.Weak in
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    0 < PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M r := by
  apply intervalIntegral.integral_pos hr (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.continuousOn
  · intro x _
    exact le_min hM.le (le_max_right _ _)
  · exact ⟨r, ⟨hr.le, le_rfl⟩, lt_min hM ((le_max_left r 0).trans_lt' hr)⟩

open LocalEnergy.Weak in
private theorem raw_falling_cutoff_forces_inactive {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k M : ℝ) (hM : 0 < M) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hη : LipschitzWith L η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hsp : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      u y < k → PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0)
    (htime : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      u y < k → PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ≤ 0) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      u y < k → PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = 0 := by
  obtain ⟨hTi, hAi, hXi, hineq⟩ :=
    (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) D hD hc a b hab hQ k M hM c hcb η L hη hcη hsη hη01)
  dsimp only at hTi hAi hXi hineq
  have hXzero : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] 0 := by
    filter_upwards [hsp] with y hy
    by_cases hactive : u y < k
    · simp only [hy hactive, inner_zero_right, mul_zero, Pi.zero_apply]
    · have hz : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y) = 0 := by
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart, max_eq_right (sub_nonpos.mpr (le_of_not_gt hactive)), min_eq_right hM.le]
      rw [hz, zero_mul]; rfl
  have hTnonpos : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ≤ 0 := by
    filter_upwards [htime] with y hy
    by_cases hactive : u y < k
    · exact mul_nonpos_of_nonneg_of_nonpos (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hM.le _) (hy hactive)
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos hM.le (sub_nonpos.mpr (le_of_not_gt hactive)), zero_mul]
  have hTnonneg : 0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    have hA0 : 0 ≤ ∫ y, (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*η y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := integral_nonneg (fun y => by
          have hy := (hη01 y).1
          split_ifs <;> positivity)
    rw [integral_congr_ae hXzero] at hineq
    simp only [Pi.zero_apply, integral_zero, add_zero] at hineq
    exact hA0.trans hineq
  have hTzero : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 :=
    le_antisymm (integral_nonpos_of_ae hTnonpos) hTnonneg
  have hnegzero : (∫ y, -(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by rw [integral_neg, hTzero, neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hTnonpos.mono fun _ h => neg_nonneg.mpr h) hTi.neg).mp hnegzero
  filter_upwards [hae] with y hy hactive
  have hepos := PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos hM (sub_pos.mpr hactive)
  have hprod : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = 0 := neg_eq_zero.mp hy
  exact (mul_eq_zero.mp hprod).resolve_left hepos.ne'

open LocalEnergy.Weak in
private theorem cutoff_affine_time_derivatives {n : ℕ} (η : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) (A B : ℝ)
    (he : η =ᶠ[𝓝 y] (fun z => (B-z.2)/(B-A))) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = -1/(B-A) := by
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) B y).sub hasFDerivAt_snd).const_smul ((B-A)⁻¹)
  have hfun : (fun z : PParabolic.Space n × ℝ => (B-A)⁻¹ • (B-z.2)) =
      (fun z => (B-z.2)/(B-A)) := by
    funext z
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  change HasFDerivAt (fun z : PParabolic.Space n × ℝ => (B-A)⁻¹ • (B-z.2)) _ y at hd
  rw [hfun] at hd
  have hder : fderiv ℝ η y = (B-A)⁻¹ • (0-ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) :=
    he.fderiv_eq.trans hd.fderiv
  constructor
  · apply PiLp.ext
    intro i
    change fderiv ℝ η y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
    rw [hder]
    change (B-A)⁻¹*(0-0) = 0
    ring
  · change fderiv ℝ η y (0, 1) = -1/(B-A)
    rw [hder]
    change (B-A)⁻¹*(0-1) = -1/(B-A)
    ring

open LocalEnergy.Weak in
private theorem cutoff_zero_derivatives {n : ℕ} (η : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) (he : η =ᶠ[𝓝 y] (fun _ => 0)) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = 0 := by
  have hd : fderiv ℝ η y = 0 := he.fderiv_eq.trans (fderiv_const_apply 0)
  constructor
  · apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, hd,
      zero_apply, PiLp.zero_apply]
  · exact congrArg (fun f : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => f (0,1)) hd

private theorem compact_box_cutoff_buffer {n : ℕ} (a b : PParabolic.Space n) (s : ℝ)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKs : K ⊆ PParabolic.Analysis.Comparison.spatialBox a b ×ˢ Ioi s) :
    ∃ (V : Set (PParabolic.Space n)) (A d : ℝ) (χ : PParabolic.Space n → ℝ) (L : ℝ≥0),
      IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ PParabolic.Analysis.Comparison.spatialBox a b ∧
      s < A ∧ 0 < d ∧ (∀ y ∈ K, A+d < y.2) ∧
      LipschitzWith L χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ y ∈ K, y.1 ∈ V ∧ χ =ᶠ[𝓝 y.1] (fun _ => 1)) := by
  obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨A, hsA, hAm⟩ := exists_between (show s < y0.2 from (hKs hy0).2)
  let d := (y0.2-A)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hAm)
  have hAd (y) (hy : y ∈ K) : A+d < y.2 := by
    have hh : y0.2 ≤ y.2 := hmin hy
    dsimp only [d]
    linarith only [hh, hAm]
  have hcproj : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hproj : Prod.fst '' K ⊆ PParabolic.Analysis.Comparison.spatialBox a b := by
    rintro x ⟨y, hy, rfl⟩
    exact (hKs hy).1
  obtain ⟨δ, hδ, hδV⟩ := hcproj.exists_cthickening_subset_open (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b) hproj
  let V := Metric.thickening (δ/2) (Prod.fst '' K)
  have hcl : closure V ⊆ Metric.cthickening (δ/2) (Prod.fst '' K) :=
    Metric.closure_thickening_subset_cthickening _ _
  have hcV : IsCompact (closure V) := hcproj.cthickening.of_isClosed_subset isClosed_closure hcl
  have hVsub : closure V ⊆ PParabolic.Analysis.Comparison.spatialBox a b :=
    hcl.trans ((Metric.cthickening_mono (half_le_self hδ.le) _).trans hδV)
  have hKV : Prod.fst '' K ⊆ V := Metric.self_subset_thickening (half_pos hδ) _
  obtain ⟨χ, L, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.compact_spatial_cutoff hcproj Metric.isOpen_thickening hKV
  refine ⟨V, A, d, χ, L, Metric.isOpen_thickening, hcV, hVsub, hsA, hd,
    hAd, hχ, hcχ, hsχ, hχ01, ?_⟩
  intro y hy
  exact ⟨hKV ⟨y, hy, rfl⟩, hχone y.1 ⟨y, hy, rfl⟩⟩

open LocalEnergy.Weak in
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant {n : ℕ} (p : PParabolic.Exponent) (a b : PParabolic.Space n)
    (s t c : ℝ) (hst : s < t) (h : PParabolic.Space n × ℝ → ℝ)
    (hh : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hp : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hb : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, h y ≤ c) :
    ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, h z ≤ c := by
  intro z hz
  by_contra hbad
  have hcz : c < h z := lt_of_not_ge hbad
  let ε := (h z-c)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hcz)
  let l := c+ε
  have hlz : l < h z := by dsimp only [l, ε]; linarith only [hcz]
  obtain ⟨B, hzB, hBt⟩ := exists_between hz.2.2
  let K := (closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s B) ∩ h ⁻¹' Ici l
  have hgeom := Wiener.Comparison.comparisonBox_high_set_compact a b hst hBt.le hε h hh hb
  have hcK : IsCompact K := hgeom.1
  have hzK : z ∈ K := ⟨⟨subset_closure hz.1, hz.2.1.le, hzB.le⟩, hlz.le⟩
  have hKsub : K ⊆ PParabolic.Analysis.Comparison.spatialBox a b ×ˢ Ioi s := by
    intro y hy
    exact ⟨(hgeom.2 hy).1, (hgeom.2 hy).2.1⟩
  obtain ⟨V, A, d, χ, L, hV, hcV, hVbox, hsA, hd, hAd,
    hχ, hcχ, hsχ, hχ01, hKχ⟩ := Wiener.Comparison.compact_box_cutoff_buffer a b s hcK ⟨z, hzK⟩ hKsub
  have hAB : A < B := (lt_add_of_pos_right A hd).trans ((hAd z hzK).trans hzB)
  obtain ⟨σ, hsσ, hσA⟩ := exists_between hsA
  obtain ⟨τ, hBτ, hτt⟩ := exists_between hBt
  obtain ⟨C, hBC, hCτ⟩ := exists_between hBτ
  have hστ : σ < τ := hσA.trans (hAB.trans hBτ)
  have hQ : closure V ×ˢ Icc σ τ ⊆ PParabolic.Analysis.Comparison.comparisonBox a b s t := by
    rintro y ⟨hyV, hyσ, hyτ⟩
    exact ⟨hVbox hyV, hsσ.trans_le hyσ, hyτ.trans_lt hτt⟩
  obtain ⟨G, hraw⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw hp.2
  let θ := PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B
  obtain ⟨J, hθ⟩ := Wiener.Comparison.fallingTimeWindow_lipschitz A d B
  have hθsupport := Wiener.Comparison.fallingTimeWindow_support hd hAB
  let η : PParabolic.Space n × ℝ → ℝ := fun y => χ y.1*θ y.2
  have hηlip : LipschitzWith (L*1+J*1) η :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs (hχ.comp LipschitzWith.prod_fst)
      (hθ.comp LipschitzWith.prod_snd) (fun y => hχ01 y.1)
      (fun y => Wiener.Comparison.fallingTimeWindow_unit A d B y.2)
  have hη01 (y) : 0 ≤ η y ∧ η y ≤ 1 := by
    exact ⟨mul_nonneg (hχ01 y.1).1 (Wiener.Comparison.fallingTimeWindow_unit A d B y.2).1,
      mul_le_one₀ (hχ01 y.1).2 (Wiener.Comparison.fallingTimeWindow_unit A d B y.2).1
        (Wiener.Comparison.fallingTimeWindow_unit A d B y.2).2⟩
  have hsη : tsupport η ⊆ tsupport χ ×ˢ Icc A B := by
    apply closure_minimal _ (isClosed_closure.prod isClosed_Icc)
    intro y hy
    exact ⟨subset_tsupport χ (left_ne_zero_of_mul hy),
      hθsupport.1 (subset_tsupport θ (right_ne_zero_of_mul hy))⟩
  have hcη : HasCompactSupport η :=
    (hcχ.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsη
  have hηsupport : tsupport η ⊆ PParabolic.spaceTimeCylinder V σ C := by
    rintro y hy
    have hh := hsη hy
    exact ⟨hsχ hh.1, hσA.trans_le hh.2.1, hh.2.2.trans_lt hBC⟩
  have hder (y : PParabolic.Space n × ℝ) (hy : y ∈ PParabolic.spaceTimeCylinder V σ τ) (hne : y.2 ≠ B)
      (hact : -h y < -l) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ≤ 0 ∧
        (y.2 < B → PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = -1/(B-A)) := by
    rcases lt_or_gt_of_ne hne with hyB | hyB
    · have hyK : y ∈ K :=
        ⟨⟨subset_closure (hVbox (subset_closure hy.1)),
          (hsσ.trans hy.2.1).le, hyB.le⟩, (neg_lt_neg_iff.mp hact).le⟩
      have hχone := (hKχ y hyK).2
      have hθaff := Wiener.Comparison.fallingTimeWindow_affine hd (hAd y hyK) hyB
      have he : η =ᶠ[𝓝 y] (fun w => (B-w.2)/(B-A)) := by
        filter_upwards [hχone.comp_tendsto continuous_fst.continuousAt,
          hθaff.comp_tendsto continuous_snd.continuousAt] with w hwχ hwθ
        change χ w.1 = 1 at hwχ
        change θ w.2 = (B-w.2)/(B-A) at hwθ
        change χ w.1*θ w.2 = _
        rw [hwχ, hwθ, one_mul]
      have hds := Wiener.Comparison.cutoff_affine_time_derivatives η y A B he
      exact ⟨hds.1, hds.2.trans_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr hAB).le),
        fun _ => hds.2⟩
    · have he : η =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [continuous_snd.continuousAt (Ioi_mem_nhds hyB)] with w hw
        change B < w.2 at hw
        change χ w.1*PParabolic.Supersolutions.Internal.Comparison.fallingTimeWindow A d B w.2 = 0
        rw [Wiener.Comparison.fallingTimeWindow_zero hd hAB (Or.inr hw.le), mul_zero]
      have hds := Wiener.Comparison.cutoff_zero_derivatives η y he
      exact ⟨hds.1, hds.2.le, fun hlt => False.elim ((not_lt_of_ge hyB.le) hlt)⟩
  have htimeNe : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V σ τ, y.2 ≠ B := by
    exact (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton B).compl.preimage measurable_snd)).mpr
      (Eventually.of_forall fun _ => (volume.restrict (Ioo σ τ)).ae_ne B)
  have hcyl : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V σ τ, y ∈ PParabolic.spaceTimeCylinder V σ τ := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V σ τ = volume.restrict (PParabolic.spaceTimeCylinder V σ τ) from Measure.prod_restrict _ _]
    exact ae_restrict_mem (hV.prod isOpen_Ioo).measurableSet
  have hsp : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V σ τ, -h y < -l → PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 := by
    filter_upwards [hcyl, htimeNe] with y hy hn ha
    exact (hder y hy hn ha).1
  have htime : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V σ τ, -h y < -l → PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ≤ 0 := by
    filter_upwards [hcyl, htimeNe] with y hy hn ha
    exact (hder y hy hn ha).2.1
  have hinactive := Wiener.Comparison.raw_falling_cutoff_forces_inactive hraw V hV hcV σ τ hστ hQ
    (-l) 1 (by norm_num) C hCτ η (L*1+J*1) hηlip hcη hηsupport hη01 hsp htime
  let O := V ×ˢ Ioo (A+d) B
  have hOopen : IsOpen O := hV.prod isOpen_Ioo
  have hOcyl : O ⊆ PParabolic.spaceTimeCylinder V σ τ := by
    rintro y ⟨hyV, hyAd, hyB⟩
    exact ⟨hyV, hσA.trans ((lt_add_of_pos_right A hd).trans hyAd), hyB.trans hBτ⟩
  have hOcl : O ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) :=
    (fun y hy => subset_closure (hQ ⟨subset_closure (hOcyl hy).1,
      (hOcyl hy).2.1.le, (hOcyl hy).2.2.le⟩))
  have hae : ∀ᵐ y ∂volume.restrict O, h y ≤ l := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V σ τ = volume.restrict (PParabolic.spaceTimeCylinder V σ τ) from Measure.prod_restrict _ _] at hinactive
    have hres := ae_restrict_of_ae_restrict_of_subset hOcyl hinactive
    filter_upwards [hres, ae_restrict_mem hOopen.measurableSet] with y hy hyO
    by_contra hgt
    have ha : -h y < -l := neg_lt_neg (lt_of_not_ge hgt)
    have hzdt := hy ha
    rw [(hder y (hOcyl hyO) (ne_of_lt hyO.2.2) ha).2.2 hyO.2.2] at hzdt
    exact (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (sub_pos.mpr hAB)).ne hzdt
  have heq : (fun y => min (h y) l) =ᵐ[volume.restrict O] h :=
    hae.mono (fun y hy => min_eq_left hy)
  have hevery := Measure.eqOn_open_of_ae_eq heq hOopen
    ((hh.mono hOcl).inf continuousOn_const) (hh.mono hOcl)
  have hzO : z ∈ O := ⟨(hKχ z hzK).1, hAd z hzK, hzB⟩
  have hzle : h z ≤ l := (min_eq_left_iff.mp (hevery hzO))
  exact (not_le_of_gt hlz) hzle

theorem _root_.PParabolic.IsSuperparabolic.const {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (c : ℝ) :
    PParabolic.IsSuperparabolic p U (fun _ => (c : EReal)) := by
  have _ := hU
  refine ⟨continuousOn_const.lowerSemicontinuousOn, ?_, ?_, ?_⟩
  · intro z hz
    exact EReal.coe_ne_bot c
  · intro z hz
    exact subset_closure ⟨hz, EReal.coe_ne_top c⟩
  · intro a b s t _hab hst _hcl h hh hp hb z hz
    exact EReal.coe_le_coe_iff.mpr
      (PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant p a b s t c hst h hh hp
        (fun y hy => EReal.coe_le_coe_iff.mp (hb y hy)) z hz)

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (ψ : PParabolic.Space n × ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hψ : ∀ z ∈ U, ψ z ≤ c) :
    (fun _ => (c : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ := by
  refine ⟨PParabolic.IsSuperparabolic.const p U hU c, ?_⟩
  intro z hz
  exact ⟨EReal.coe_le_coe_iff.mpr hc, EReal.coe_le_coe_iff.mpr (hψ z hz)⟩

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.pointwiseMajorants_nonempty {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (hR : 0 < R) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : PParabolic.Analysis.Comparison.IsBalayageObstacle R b ψ) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ z, ψ z ≤ c) ∧
      (fun _ => (c : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ := by
  have _ := hR
  obtain ⟨M, hM⟩ := hψ.2.1
  let c := max 0 M
  have hc : 0 ≤ c := le_max_left _ _
  have hbound (z : PParabolic.Space n × ℝ) : ψ z ≤ c :=
    (hM (mem_range_self z)).trans (le_max_right _ _)
  refine ⟨c, hc, hbound, ?_⟩
  exact PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p _
    ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi) ψ c hc (fun z _ => hbound z)


/-- the constant height is
a nonnegative pointwise superparabolic majorant of `a · 1_K` on `U`, and the
literal raw reduction takes values in `[0,a]` there. The same statement
specializes to full spacetime and to every open continuation.-/
theorem _root_.PParabolic.Supersolutions.Comparison.pointwiseReduction_indicator_bounds {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U)
    (a : ℝ) (ha : 0 < a) :
    (fun _ : PParabolic.Space n × ℝ => (a : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
          (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) ∧
      ∀ z ∈ U,
        (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p U
            (fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y) z ∧
          PParabolic.Supersolutions.Comparison.pointwiseReduction p U
              (fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y) z ≤ (a : EReal) := by
  classical
  have hconstant :=
    PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants
      p U hU (fun z => a * Set.indicator K (fun _ => (1 : ℝ)) z) a ha.le
      (by
        intro z _hz
        by_cases hzK : z ∈ K
        · simp [Set.indicator_of_mem hzK]
        · simp [Set.indicator_of_notMem hzK, ha.le])
  refine ⟨hconstant, ?_⟩
  intro z hz
  constructor
  · change (0 : EReal) ≤
      ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
          (fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y), v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  · change
      (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
          (fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y), v.val z) ≤ (a : EReal)
    exact iInf_le_of_le ⟨(fun _ => (a : EReal)), hconstant⟩ le_rfl

end Wiener.Comparison

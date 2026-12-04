/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import Mathlib.Tactic
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology
namespace Wiener

/-- Inward dilations converge in L¹ on the literal coordinate cube. -/
private theorem cube_inward_dilation_l1 {n : ℕ} (a : ℝ) (ha : 0 < a)
    {f : PParabolic.Space n → ℝ} (hf : IntegrableOn f {x : PParabolic.Space n | ∀ i, |x i| < a})
    {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Icc ((1:ℝ)/2) 1)
    (hrlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
      ‖f (r k • x)-f x‖) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
      ‖r k * f (r k • x)-f x‖) atTop (𝓝 0) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < a}
  let R : ℝ := (n : ℝ)*a+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hDopen : IsOpen D := by
    have heq : D = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < a} := by
      ext x
      simp [D]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (continuous_apply i).abs continuous_const
  have hsub : D ⊆ PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R := by
    intro x hx
    have hn := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs x
    have hsum : (∑ i : Fin n, |x i|) ≤ (n : ℝ)*a := by
      calc
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => (hx i).le)
        _ = (n : ℝ)*a := by simp
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < R
    simp only [sub_zero]
    dsimp [R]
    linarith
  let F := D.indicator f
  have hFi : Integrable F volume := (integrable_indicator_iff hDopen.measurableSet).mpr hf
  have hDscale (k : ℕ) {x : PParabolic.Space n} (hx : x ∈ D) : r k • x ∈ D := by
    intro i
    change |r k * x i| < a
    rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) (hr k).1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hr k).2) (hx i)
  have hh := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_ball_contraction_of_integrable (0 : PParabolic.Space n) hR hFi hr hrlim
  have hg := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_scaled_ball_contraction_of_integrable (0 : PParabolic.Space n) hR hFi hr hrlim
  have heq (k : ℕ) (c : ℝ) :
      (∫ x in D, ‖c * F (r k • x)-F x‖) = ∫ x in D, ‖c * f (r k • x)-f x‖ := by
    apply setIntegral_congr_fun hDopen.measurableSet
    intro x hx
    dsimp only
    rw [show F (r k • x) = f (r k • x) from indicator_of_mem (hDscale k hx) _,
      show F x = f x from indicator_of_mem hx _]
  have hint (k : ℕ) (c : ℝ) : Integrable (fun x : PParabolic.Space n => ‖c * F (r k • x)-F x‖) volume := by
    have hc := PParabolic.FunctionSpaces.Internal.integrable_affine_comp hFi (0 : PParabolic.Space n) (lt_of_lt_of_le (by norm_num) (hr k).1)
    simp only [zero_add] at hc
    exact ((hc.const_mul c).sub hFi).norm
  constructor
  · have ht : Tendsto (fun k => ∫ x in D, ‖F (r k • x)-F x‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
        (fun k => integral_nonneg (fun x => norm_nonneg _))
      intro k
      simpa only [zero_add, sub_zero, one_mul] using
        (setIntegral_mono_set (s := D) (t := PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R) (hint k 1).restrict (Eventually.of_forall (fun x => norm_nonneg _)) (Eventually.of_forall (fun x hx => hsub hx)))
    apply ht.congr
    intro k
    simpa only [one_mul] using heq k 1
  · have ht : Tendsto (fun k => ∫ x in D, ‖r k * F (r k • x)-F x‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
        (fun k => integral_nonneg (fun x => norm_nonneg _))
      intro k
      simpa only [zero_add, sub_zero, smul_eq_mul] using
        (setIntegral_mono_set (s := D) (t := PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R) (hint k (r k)).restrict (Eventually.of_forall (fun x => norm_nonneg _)) (Eventually.of_forall (fun x hx => hsub hx)))
    exact ht.congr (fun k => heq k (r k))
/-- Smooth approximation on a cube strictly inside the domain of a W¹,¹ field. -/
private theorem cube_smaller_smooth_approximation {n : ℕ} {R S : ℝ} (hRS : R < S)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < S}) :
    ∃ F : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (F k)) ∧
      Tendsto (fun k => ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < R}, ‖F k x-u x‖)
        atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < R},
        ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 0) := by
  let B : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < S}
  have hopen (r : ℝ) : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < r} := by
    have heq : {x : PParabolic.Space n | ∀ i, |x i| < r} = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < r} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)
  have hBm : MeasurableSet B := (hopen R).measurableSet
  have hDm : MeasurableSet D := (hopen S).measurableSet
  have hsub : B ⊆ D := fun _ hx i => lt_trans (hx i) hRS
  let f := D.indicator u.toFun
  have hf : MemLp f 1 volume := memLp_one_iff_integrable.mpr
    ((integrable_indicator_iff hDm).mpr (memLp_one_iff_integrable.mp u.memLp))
  let F : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    exact PParabolic.FunctionSpaces.Internal.contDiff_smooth_of_integrable (memLp_one_iff_integrable.mp hf)
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  · have ht := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 hf B
    apply ht.congr
    intro k
    apply setIntegral_congr_fun hBm
    intro x hx
    change ‖F k x-D.indicator u.toFun x‖ = ‖F k x-u x‖
    rw [Set.indicator_of_mem (hsub hx)]
  · intro i
    let g := D.indicator (fun x => u.grad x i)
    have hg : MemLp g 1 volume := memLp_one_iff_integrable.mpr
      ((integrable_indicator_iff hDm).mpr (memLp_one_iff_integrable.mp (u.gradMemLp i)))
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 hg B
    apply ht.congr'
    have hr : ∀ᶠ k : ℕ in atTop, (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val < S-R :=
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.eventually (gt_mem_nhds (sub_pos.mpr hRS))
    filter_upwards [hr] with k hk
    apply setIntegral_congr_fun hBm
    intro x hx
    have hc : ∀ y : PParabolic.Space n, ‖x-y‖ ≤ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val → y ∈ D := by
      intro y hy j
      have hcoord : |x j-y j| ≤ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val := by
        have hh := norm_le_pi_norm (x-y) j
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hh.trans hy
      have hy' : |y j| ≤ |x j| + |x j-y j| := by
        have hh := abs_add_le (x j) (y j-x j)
        rw [add_sub_cancel] at hh
        simpa only [abs_sub_comm] using hh
      exact lt_of_le_of_lt hy' (by linarith [hx j])
    have hd := PParabolic.FunctionSpaces.Internal.fderiv_smooth_indicator_w11 hDm u
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) x hc i
    change ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) g x-
      D.indicator (fun y => u.grad y i) x‖ = ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖
    rw [Set.indicator_of_mem (hsub hx)]
    rw [← hd]

/-- Smooth functions are dense in W¹,¹ on a positive coordinate cube. -/
theorem _root_.PParabolic.Regularity.Internal.cube_w11_smooth_density {n : ℕ} {a : ℝ} (ha : 0 < a)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a}) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, ‖f x-u x‖) +
        (∑ i : Fin n, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < a}
  have hopen (r : ℝ) : IsOpen {x : PParabolic.Space n | ∀ i, |x i| < r} := by
    have heq : {x : PParabolic.Space n | ∀ i, |x i| < r} = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < r} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)
  have hDm : MeasurableSet D := (hopen a).measurableSet
  let r : ℕ → ℝ := fun k => 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val
  have hr (k : ℕ) : r k ∈ Icc ((1:ℝ)/2) 1 := by
    have hk : (2:ℝ) ≤ ((k+1:ℕ):ℝ)+1 := by
      exact_mod_cast (show (2:ℕ) ≤ k+1+1 from by omega)
    have hrad : (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ≤ (1:ℝ)/2 := by
      change 1/(((k+1:ℕ):ℝ)+1) ≤ 1/2
      exact one_div_le_one_div_of_le (by norm_num) hk
    have hpos := (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).property
    change (1:ℝ)/2 ≤ 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ∧
      1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ≤ 1
    constructor <;> linarith only [hrad, hpos]
  have hr1 (k : ℕ) : r k < 1 := by
    have hh := (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).property
    change 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val < 1
    linarith only [hh]
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.comp (tendsto_add_atTop_nat 1)
    have hh := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub ht
    simpa only [sub_zero, Function.comp_def, r] using! hh
  have hv := (Wiener.cube_inward_dilation_l1 a ha (memLp_one_iff_integrable.mp u.memLp) hr hrlim).1
  have hg (i : Fin n) := (Wiener.cube_inward_dilation_l1 a ha
    (memLp_one_iff_integrable.mp (u.gradMemLp i)) hr hrlim).2
  have hgs : Tendsto (fun k => ∑ i : Fin n, ∫ x in D,
      ‖r k*u.grad (r k • x) i-u.grad x i‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hg i)
  have hd : Tendsto (fun k => (∫ x in D, ‖u (r k • x)-u x‖) +
      ∑ i : Fin n, ∫ x in D, ‖r k*u.grad (r k • x) i-u.grad x i‖)
      atTop (𝓝 (0:ℝ)) := by simpa only [zero_add] using hv.add hgs
  obtain ⟨k,hk⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  have hr0 : 0 < r k := lt_of_lt_of_le (by norm_num) (hr k).1
  have hpre : ((fun x : PParabolic.Space n => (0 : PParabolic.Space n)+r k • x) ⁻¹' D) =
      {x : PParabolic.Space n | ∀ i, |x i| < a / r k} := by
    ext x
    simp only [mem_preimage, zero_add, D, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos hr0, lt_div_iff₀ hr0, mul_comm]
  have hex := PParabolic.FunctionSpaces.Internal.exists_w11_affine_smul hDm u (0 : PParabolic.Space n) hr0
  rw [hpre] at hex
  obtain ⟨v,hv,hgv⟩ := hex
  have hRS : a < a/(r k) := sub_pos.mp (PParabolic.FunctionSpaces.Internal.dilation_buffer_pos ha hr0 (hr1 k))
  have hsub : D ⊆ {x : PParabolic.Space n | ∀ i, |x i| < a/(r k)} :=
    fun _ hx i => lt_trans (hx i) hRS
  have hvx (x : PParabolic.Space n) : v x = u (r k • x) := by simpa only [zero_add] using congrFun hv x
  have hgx (x : PParabolic.Space n) (i : Fin n) : v.grad x i = r k*u.grad (r k • x) i := by
    simpa only [zero_add, Pi.smul_apply, smul_eq_mul] using congrFun (congrFun hgv x) i
  have hdu : (∫ x in D, ‖v x-u x‖)+
      (∑ i : Fin n, ∫ x in D, ‖v.grad x i-u.grad x i‖) < ε/2 := by
    simpa only [hvx, hgx] using hk
  obtain ⟨F,hF,hFv,hFg⟩ := Wiener.cube_smaller_smooth_approximation hRS v
  have hs : Tendsto (fun j => ∑ i : Fin n, ∫ x in D,
      ‖fderiv ℝ (F j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-v.grad x i‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hFg i)
  have hh : Tendsto (fun j => (∫ x in D, ‖F j x-v x‖)+
      ∑ i : Fin n, ∫ x in D, ‖fderiv ℝ (F j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-v.grad x i‖)
      atTop (𝓝 (0:ℝ)) := by simpa only [zero_add] using hFv.add hs
  obtain ⟨j,hj⟩ := (hh.eventually (gt_mem_nhds (half_pos hε))).exists
  have hbounded : Bornology.IsBounded D := by
    have hball : D = Metric.ball (0 : PParabolic.Space n) a := by
      ext x
      simp only [D, mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff ha, Pi.zero_apply,
        Real.dist_eq, sub_zero]
    rw [hball]
    exact Metric.isBounded_ball
  have hint (f : PParabolic.Space n → ℝ) (hf : Continuous f) : IntegrableOn f D := by
    have hc : IsCompact (closure D) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
    exact (hf.continuousOn.integrableOn_compact hc).mono_set subset_closure
  have hval := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle (hint (F j) (hF j).continuous)
    (IntegrableOn.mono_set (memLp_one_iff_integrable.mp v.memLp) hsub) (memLp_one_iff_integrable.mp u.memLp)
  have hgrad (i : Fin n) : (∫ x in D,
      ‖fderiv ℝ (F j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) ≤
      (∫ x in D, ‖fderiv ℝ (F j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-v.grad x i‖)+
        (∫ x in D, ‖v.grad x i-u.grad x i‖) := by
    have hdf : Continuous (fun x => fderiv ℝ (F j) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      ((hF j).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle (hint _ hdf)
      (IntegrableOn.mono_set (memLp_one_iff_integrable.mp (v.gradMemLp i)) hsub)
      (memLp_one_iff_integrable.mp (u.gradMemLp i))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hgrad i)
  rw [Finset.sum_add_distrib] at hsum
  refine ⟨F j, hF j, ?_⟩
  linarith only [hval, hsum, hdu, hj]

/-- Fundamental theorem along one literal coordinate line. -/
theorem _root_.PParabolic.Regularity.Internal.smooth_coordinate_fundamental {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : PParabolic.Space n) (i : Fin n) (h : ℝ) :
    |f (x+h • PParabolic.FunctionSpaces.Internal.basisVec i)-f x| ≤
      |h| * ∫ t : ℝ in 0..1,
        |fderiv ℝ f (AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t) (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
  have hh := PParabolic.FunctionSpaces.Internal.smooth_segment_abs_sub_le f hf x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i)
  have hdiff : x+h • PParabolic.FunctionSpaces.Internal.basisVec i-x = h • PParabolic.FunctionSpaces.Internal.basisVec i := by abel
  simp only [hdiff, map_smul, smul_eq_mul, abs_mul, intervalIntegral.integral_const_mul] at hh
  exact hh

/-- Zero-set reduction of the mean oscillation on any finite-measure domain. -/
theorem _root_.PParabolic.Regularity.Internal.zero_set_mean_oscillation {n : ℕ} (D E : Set (PParabolic.Space n))
    (hD : volume D ≠ ⊤) (hED : E ⊆ D) (β : ℝ) (hβ : 0 < β)
    (hsize : β * (volume D).toReal ≤ (volume E).toReal)
    (u : PParabolic.FunctionSpaces.Internal.W11Function D) (hzero : ∀ᵐ x ∂volume.restrict E, u x = 0)
    (m : ℝ) :
    (∫ x in D, |u x|) ≤ (1+β⁻¹) * ∫ x in D, |u x-m| := by
  let O := ∫ x in D, |u x-m|
  let b := (volume D).toReal
  let z := (volume E).toReal
  have hui : IntegrableOn u.toFun D := memLp_one_iff_integrable.mp u.memLp
  have hconst : IntegrableOn (fun _ : PParabolic.Space n => |m|) D := integrableOn_const hD
  have hOi : IntegrableOn (fun x => |u x-m|) D :=
    (hui.sub (integrableOn_const hD)).abs
  have hzeroInt : (∫ x in E, |u x-m|) = z*|m| := by
    calc
      (∫ x in E, |u x-m|) = ∫ _x in E, |m| := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        simp only [hx, zero_sub, abs_neg]
      _ = z*|m| := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, z]
  have hrestrict : (∫ x in E, |u x-m|) ≤ O :=
    setIntegral_mono_set hOi (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (Filter.Eventually.of_forall fun x hx => hED hx)
  have hmass : β*b*|m| ≤ O := by
    have hv := mul_le_mul_of_nonneg_right hsize (abs_nonneg m)
    rw [hzeroInt] at hrestrict
    exact hv.trans hrestrict
  have hp (x : PParabolic.Space n) : |u x| ≤ |u x-m|+|m| := by
    simpa only [sub_add_cancel] using abs_add_le (u x-m) m
  have htri := integral_mono hui.abs (hOi.add hconst) hp
  change (∫ x in D, |u x|) ≤ ∫ x in D, |u x-m|+|m| at htri
  rw [integral_add (f := fun x => |u x-m|) (g := fun _ => |m|) hOi hconst,
    integral_const] at htri
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at htri
  have hdiv : b*|m| ≤ β⁻¹*O := by
    rw [mul_comm (β⁻¹), ← div_eq_mul_inv]
    apply (le_div_iff₀ hβ).mpr
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmass
  have htri' : (∫ x in D, |u x|) ≤ O+b*|m| := htri
  change (∫ x in D, |u x|) ≤ (1+β⁻¹)*O
  nlinarith only [htri', hdiv]

/-- Jensen's double-integral bound for the actual mean on a finite positive domain. -/
theorem _root_.PParabolic.Regularity.Internal.mean_oscillation_le_double_integral {n : ℕ} (D : Set (PParabolic.Space n))
    (hDm : MeasurableSet D) (hDfinite : volume D ≠ ⊤) (hDpos : volume D ≠ 0)
    (u : PParabolic.FunctionSpaces.Internal.W11Function D) :
    (∫ x in D, |u x - (volume D).toReal⁻¹ * ∫ y in D, u y|) ≤
      (volume D).toReal⁻¹ * ∫ x in D, ∫ y in D, |u x-u y| := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDfinite
  let m := (volume D).toReal
  let c := m⁻¹ * ∫ x in D, u x
  have hm : m ≠ 0 := (ENNReal.toReal_pos hDpos hDfinite).ne'
  have hu : Integrable u.toFun μ := memLp_one_iff_integrable.mp u.memLp
  have hO : Integrable (fun x => |u x-c|) μ := (hu.sub (integrable_const c)).abs
  have hprod : Integrable (fun z : PParabolic.Space n × PParabolic.Space n => |u z.1-u z.2|) (μ.prod μ) :=
    ((hu.comp_fst μ).sub (hu.comp_snd μ)).abs
  have hL : Integrable (fun x => ∫ y in D, |u x-u y|) μ := hprod.integral_prod_left
  have hpoint (x : PParabolic.Space n) : |u x-c| ≤ m⁻¹ * ∫ y in D, |u x-u y| := by
    have hc : IntegrableOn (fun _ : PParabolic.Space n => u x) D := integrableOn_const hDfinite
    have heq : u x-c = m⁻¹ * ∫ y in D, (u x-u y) := by
      rw [integral_sub hc hu, integral_const]
      simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_sub]
      change u x - m⁻¹ * (∫ y in D, u y) = m⁻¹ * (m*u x) - m⁻¹ * (∫ y in D, u y)
      rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hi := setIntegral_mono_on hO (hL.const_mul m⁻¹) hDm (fun x _ => hpoint x)
  change (∫ x in D, |u x-c|) ≤ ∫ x in D, m⁻¹*(∫ y in D, |u x-u y|) at hi
  rwa [integral_const_mul] at hi

end Wiener

namespace Wiener

/-- The density and coordinate-line calculus inputs used by the zero-set
Poincaré argument on the cube. -/
private theorem cube_w11_density_and_coordinate_fundamental {n : ℕ} {a : ℝ}
    (ha : 0 < a) (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a}) :
    (∀ ε : ℝ, 0 < ε →
      ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
        (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, ‖f x-u x‖) +
          (∑ i : Fin n, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
            ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε) ∧
      (∀ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
        ∀ x : PParabolic.Space n, ∀ i : Fin n, ∀ h : ℝ,
          |f (x+h • PParabolic.FunctionSpaces.Internal.basisVec i)-f x| ≤
            |h| * ∫ t : ℝ in 0..1,
              |fderiv ℝ f
                (AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t) (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by
  constructor
  · intro ε hε
    exact PParabolic.Regularity.Internal.cube_w11_smooth_density ha u hε
  · intro f hf x i h
    exact PParabolic.Regularity.Internal.smooth_coordinate_fundamental f hf x i h

end Wiener

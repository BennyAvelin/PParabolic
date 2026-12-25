/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardTimeChain
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic
public import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Joint time data for the actual bounded backward Steklov test.
 -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_window (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t = h⁻¹ * ∫ s in Ioc (t-h) t, f s := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage
  rw [← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_comp_sub_left, sub_zero,
    intervalIntegral.integral_of_le (sub_le_self t hh)]
  rfl

/-- A bounded original profile gives a uniformly Lipschitz backward mean. -/
private theorem backwardTimeAverage_lipschitz_of_ae_bound
    (p : PParabolic.Exponent) {f : ℝ → ℝ} (hf : MemLp f p.q volume)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ᵐ t ∂volume, ‖f t‖ ≤ B)
    {h : ℝ} (hh : 0 < h) :
    LipschitzWith ⟨|h⁻¹| * (2*B),mul_nonneg (abs_nonneg _) (by positivity)⟩
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f) := by
  have hs : ∀ᵐ t ∂volume, ‖f (t-h)‖ ≤ B := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (μ := (volume : Measure ℝ)) (-h)).quasiMeasurePreserving.ae hfB
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub_eq_integral p hf hh t s,abs_mul]
  have hi : ‖∫ r in t..s, f r-f (r-h)‖ ≤ (2*B)*|s-t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae (by
      filter_upwards [hfB,hs] with r hr hrh _
      exact (norm_sub_le _ _).trans (by linarith only [hr,hrh]))
  calc
    _ ≤ |h⁻¹| * ((2*B)*|s-t|) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    _ = _ := by
      change |h⁻¹| * ((2*B)*|s-t|) = (|h⁻¹| * (2*B))*dist s t
      rw [Real.dist_eq]
      ring

/-- The finite-measure L2 parameter and the window endpoint vary continuously. -/
private theorem continuous_l2_backward_window (ν : Measure ℝ)
    [IsFiniteMeasure ν] [NullSingletonClass ν] (h : ℝ) (hh : 0 ≤ h) :
    Continuous (fun y : Lp ℝ 2 ν × ℝ => h⁻¹ * ∫ s in Ioc (y.2-h) y.2, y.1 s ∂ν) := by
  let C : ℝ := |h⁻¹| * ‖Lp.const 2 ν (1 : ℝ)‖
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  apply continuous_prod_of_continuous_lipschitzWith _ ⟨C,hC⟩
  · intro f
    have hi : Integrable (f : ℝ → ℝ) ν := (Lp.memLp f).integrable (by norm_num)
    have hP := hi.continuous_primitive (0 : ℝ)
    have heq (t : ℝ) : (∫ s in Ioc (t-h) t, f s ∂ν) =
        (∫ s in (0 : ℝ)..t, f s ∂ν) - ∫ s in (0 : ℝ)..t-h, f s ∂ν := by
      rw [← intervalIntegral.integral_of_le (sub_le_self t hh)]
      exact (intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable).symm
    simp_rw [heq]
    exact (hP.sub (hP.comp (continuous_id.sub continuous_const))).const_mul _
  · intro t
    let K : Lp ℝ 2 ν := indicatorConstLp (s := Ioc (t-h) t) 2 measurableSet_Ioc
      (measure_ne_top _ _) (1 : ℝ)
    have hK : ‖K‖ ≤ ‖Lp.const 2 ν (1 : ℝ)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [indicatorConstLp_coeFn (s := Ioc (t-h) t) (p := (2 : ℝ≥0∞))
        (μ := ν) (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        Lp.coeFn_const 2 ν (1 : ℝ)] with s hs hc
      change ‖K s‖ ≤ ‖Lp.const 2 ν (1 : ℝ) s‖
      rw [hc]
      change ‖(indicatorConstLp (s := Ioc (t-h) t) 2 measurableSet_Ioc
        (measure_ne_top _ _) (1 : ℝ) : Lp ℝ 2 ν) s‖ ≤ ‖(1 : ℝ)‖
      rw [hs]
      by_cases hst : s ∈ Ioc (t-h) t
      · rw [indicator_of_mem hst]
      · rw [indicator_of_notMem hst,norm_zero]
        exact norm_nonneg _
    have hmean (f : Lp ℝ 2 ν) : (∫ s in Ioc (t-h) t, f s ∂ν) = inner ℝ K f := by
      simpa only [K,RCLike.inner_apply,conj_trivial,one_mul,mul_one] using
        (L2.inner_indicatorConstLp_eq_setIntegral_inner (s := Ioc (t-h) t) ℝ f
          measurableSet_Ioc (1 : ℝ) (measure_ne_top _ _)).symm
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [hmean f,hmean g,Real.dist_eq,dist_eq_norm]
    change |h⁻¹*inner ℝ K f-h⁻¹*inner ℝ K g| ≤ C*‖f-g‖
    rw [← mul_sub,← inner_sub_right,abs_mul]
    calc
      _ ≤ |h⁻¹| * (‖K‖*‖f-g‖) := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) K (f-g)) (abs_nonneg _)
      _ ≤ |h⁻¹| * (‖Lp.const 2 ν (1 : ℝ)‖*‖f-g‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) (abs_nonneg _)
      _ = C*‖f-g‖ := by dsimp only [C]; ring

private theorem continuous_l2_backward_window_of_eq (ν : Measure ℝ)
    [IsFiniteMeasure ν] [NullSingletonClass ν] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q = 2) (h : ℝ) (hh : 0 ≤ h) :
    Continuous (fun y : Lp ℝ q ν × ℝ => h⁻¹ * ∫ s in Ioc (y.2-h) y.2, y.1 s ∂ν) := by
  subst q
  exact continuous_l2_backward_window ν h hh

/-- Multiplication by the source unit time cutoff preserves a uniform
Lipschitz bound of the actual cap, including its two corner values. -/
private theorem lipschitz_capped_test_of_lipschitz_profile
    {v η : ℝ → ℝ} {C L : ℝ≥0} (hv : LipschitzWith C v) (hη : LipschitzWith L η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) {k : ℝ} (hk : 0 ≤ k) :
    LipschitzWith (C+L*⟨k,hk⟩) (fun t => η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (v t)) := by
  let r := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (v t)
  have hr : LipschitzWith C r := by
    simpa only [one_mul,Function.comp_def,r] using (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).comp hv
  have hrk (t : ℝ) : ‖r t‖ ≤ k := by
    change |min k (max (v t) 0)| ≤ k
    rw [abs_of_nonneg (le_min hk (le_max_right _ _))]
    exact min_le_left _ _
  have hηk (t : ℝ) : ‖η t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hη01 t).1]
    exact (hη01 t).2
  apply LipschitzWith.of_dist_le_mul
  intro t s
  change ‖η t*r t-η s*r s‖ ≤ (C+L*⟨k,hk⟩ : ℝ≥0)*dist t s
  calc
    _ = ‖η t*(r t-r s)+(η t-η s)*r s‖ := by congr 1; ring
    _ ≤ ‖η t*(r t-r s)‖+‖(η t-η s)*r s‖ := norm_add_le _ _
    _ = ‖η t‖*‖r t-r s‖+‖η t-η s‖*‖r s‖ := by rw [norm_mul,norm_mul]
    _ ≤ 1*((C:ℝ)*dist t s)+((L:ℝ)*dist t s)*k := by
      apply add_le_add
      · exact mul_le_mul (hηk t) (hr.dist_le_mul t s) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (hη.dist_le_mul t s) (hrk s) (norm_nonneg _) (by positivity)
    _ = _ := by
      change 1*((C:ℝ)*dist t s)+((L:ℝ)*dist t s)*k =
        ((C:ℝ)+(L:ℝ)*k)*dist t s
      ring


/-- Uniformly Lipschitz time sections with a jointly measurable derivative
supply the actual joint L1 time coefficient and its distribution identity. -/
private theorem joint_time_identity_of_lipschitz_sections
    {n : ℕ} (μ : Measure (PParabolic.Space n)) [IsFiniteMeasure μ]
    (b T : ℝ) (hbt : b < T) (f : PParabolic.Space n × ℝ → ℝ) (C : ℝ≥0)
    (hf : AEStronglyMeasurable f (μ.prod (volume.restrict (Ioo b T))))
    (hd : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2)
      (μ.prod (volume.restrict (Ioo b T))))
    (B : ℝ) (hfB : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo b T)), ‖f z‖ ≤ B)
    (hlip : ∀ᵐ x ∂μ, LipschitzWith C (fun t => f (x,t))) :
    Integrable (fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2)
      (μ.prod (volume.restrict (Ioo b T))) ∧
    ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ univ ×ˢ Ioo b T →
      (∫ z, f z*fderiv ℝ φ z (0,1) ∂μ.prod (volume.restrict (Ioo b T))) =
        -(∫ z, deriv (fun t => f (z.1,t)) z.2*φ z ∂μ.prod (volume.restrict (Ioo b T))) := by
  let ν := volume.restrict (Ioo b T)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi : Integrable (fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2)
      (μ.prod ν) := by
    apply (integrable_const (C:ℝ)).mono' hd
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlip] with z hz
    exact norm_deriv_le_of_lipschitz hz
  refine ⟨hi,?_⟩
  intro φ hφ hc hs
  have hfTop : MemLp f ∞ (μ.prod ν) := memLp_top_of_bound hf B hfB
  have hφd : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) 1 (μ.prod ν) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hc 1 _
  have hφTop : MemLp φ ∞ (μ.prod ν) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hiL := hfTop.integrable_mul hφd
  change Integrable (fun z => f z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) (μ.prod ν) at hiL
  have hiR : Integrable (fun z : PParabolic.Space n × ℝ =>
      deriv (fun t => f (z.1,t)) z.2*φ z) (μ.prod ν) := by
    have hr := hi.smul_of_top_right hφTop
    change Integrable (fun z => φ z*deriv (fun t => f (z.1,t)) z.2) (μ.prod ν) at hr
    simpa only [mul_comm] using hr
  change (∫ z, f z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z ∂μ.prod ν) =
    -(∫ z, deriv (fun t => f (z.1,t)) z.2*φ z ∂μ.prod ν)
  rw [integral_prod _ hiL,integral_prod _ hiR,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hlip] with x hx
  have hφx : ContDiff ℝ 1 (fun t : ℝ => φ (x,t)) :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hφb : φ (x,b) = 0 := image_eq_zero_of_notMem_tsupport
    (fun ht => lt_irrefl b (hs ht).2.1)
  have hφT : φ (x,T) = 0 := image_eq_zero_of_notMem_tsupport
    (fun ht => lt_irrefl T (hs ht).2.2)
  have he := (hx.lipschitzOnWith.absolutelyContinuousOnInterval (a := b) (b := T)).integral_mul_deriv_eq_deriv_mul
    hφx.contDiffOn.absolutelyContinuousOnInterval
  rw [hφb,hφT,mul_zero,mul_zero,sub_self,zero_sub] at he
  simp only [intervalIntegral.integral_of_le hbt.le,← restrict_Ioo_eq_restrict_Ioc] at he
  simpa only [ν,PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ x] using he



/-- A continuous measurable parameterization makes the time derivative jointly
measurable before applying the scalar Lipschitz integration by parts. -/
private theorem parametric_joint_time_identity
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (PParabolic.Space n)) [IsFiniteMeasure μ]
    (b T : ℝ) (hbt : b < T) (Z : PParabolic.Space n → E) (hZ : AEStronglyMeasurable Z μ)
    (F : E → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (C : ℝ≥0)
    (B : ℝ) (hFB : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo b T)), ‖F (Z z.1) z.2‖ ≤ B)
    (hlip : ∀ᵐ x ∂μ, LipschitzWith C (F (Z x))) :
    Integrable (fun z : PParabolic.Space n × ℝ => deriv (F (Z z.1)) z.2)
      (μ.prod (volume.restrict (Ioo b T))) ∧
    ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ univ ×ˢ Ioo b T →
      (∫ z, F (Z z.1) z.2*fderiv ℝ φ z (0,1) ∂μ.prod (volume.restrict (Ioo b T))) =
        -(∫ z, deriv (F (Z z.1)) z.2*φ z ∂μ.prod (volume.restrict (Ioo b T))) := by
  have hfm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => F (Z z.1) z.2)
      (μ.prod (volume.restrict (Ioo b T))) :=
    (hF.measurable.comp_aemeasurable
      (hZ.comp_fst.prodMk measurable_snd.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => deriv (F (Z z.1)) z.2)
      (μ.prod (volume.restrict (Ioo b T))) :=
    ((measurable_deriv_with_param hF).comp_aemeasurable
      (hZ.comp_fst.prodMk measurable_snd.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  exact joint_time_identity_of_lipschitz_sections μ b T hbt
    (fun z => F (Z z.1) z.2) C hfm hdm B hFB hlip



/-- The measurable-parameter theorem on the actual Lp time-section carrier. -/
private theorem lp_parametric_joint_time_identity
    {n : ℕ} (p : PParabolic.Exponent) (μ : Measure (PParabolic.Space n)) (ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b T : ℝ) (hbt : b < T) (Z : PParabolic.Space n → Lp ℝ p.q ν) (hZ : MemLp Z p.q μ)
    (F : Lp ℝ p.q ν → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (C : ℝ≥0)
    (B : ℝ) (hFB : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo b T)), ‖F (Z z.1) z.2‖ ≤ B)
    (hlip : ∀ᵐ x ∂μ, LipschitzWith C (F (Z x))) :
    Integrable (fun z : PParabolic.Space n × ℝ => deriv (F (Z z.1)) z.2)
      (μ.prod (volume.restrict (Ioo b T))) ∧
    ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ univ ×ˢ Ioo b T →
      (∫ z, F (Z z.1) z.2*fderiv ℝ φ z (0,1) ∂μ.prod (volume.restrict (Ioo b T))) =
        -(∫ z, deriv (F (Z z.1)) z.2*φ z ∂μ.prod (volume.restrict (Ioo b T))) := by
  borelize ↥(Lp ℝ p.q ν)
  exact parametric_joint_time_identity μ b T hbt Z hZ.aestronglyMeasurable F hF C B hFB hlip

/-- Time-first Lp section selection on a finite product, with the spatial
parameter retained as the outer measurable variable. -/
private theorem exists_scalar_time_sections
    {n : ℕ} (p : PParabolic.Exponent) (μ : Measure (PParabolic.Space n)) (ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (V : PParabolic.Space n × ℝ → ℝ) (hV : MemLp V p.q (μ.prod ν)) :
    ∃ Z : PParabolic.Space n → Lp ℝ p.q ν, MemLp Z p.q μ ∧
      ∀ᵐ x ∂μ, (Z x : ℝ → ℝ) =ᵐ[ν] fun t => V (x,t) := by
  exact PParabolic.Analysis.Internal.exists_lp_sections (μ := ν) (ν := μ) p (fun z : ℝ × PParabolic.Space n => V (z.2,z.1))
    (hV.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ)))


/-- Product-measure Lp membership of the literal raw backward average. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage
    {n : ℕ} (μ : Measure (PParabolic.Space n)) [SFinite μ] (p : PParabolic.Exponent)
    {V : PParabolic.Space n × ℝ → ℝ} (hV : MemLp V p.q (μ.prod volume))
    {h : ℝ} (hh : 0 < h) :
    MemLp (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => V (z.1,t)) z.2)
      p.q (μ.prod volume) := by
  let J : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,-z.2)
  have hJ : MeasurePreserving J (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μ p
    (hV.comp_measurePreserving hJ) hh
  have hr := hm.comp_measurePreserving hJ
  apply hr.ae_eq
  exact Eventually.of_forall fun z =>
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h (fun t => V (z.1,t)) z.2).symm

/-- The actual capped backward test of a bounded jointly measurable original
coefficient has an integrable joint time derivative and satisfies time integration by parts.
The backward average is part of the conclusion's literal function. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.capped_backward_test_joint_time_identity_of_bound
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (V : PParabolic.Space n × ℝ → ℝ)
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (B : ℝ) (hB : 0 ≤ B) (hVB : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V z‖ ≤ B)
    {h : ℝ} (hh : 0 < h) (k : ℝ) (hk : 0 ≤ k)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) :
    let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V
    let f := fun z : PParabolic.Space n × ℝ =>
      η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => v0 (z.1,t)) z.2)
    let q := fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2
    Integrable q (volume.restrict (D ×ˢ Ioo b T)) ∧
    ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z*fderiv ℝ φ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, q z*φ z ∂volume.restrict (D ×ˢ Ioo b T)) := by
  dsimp only
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let p2 : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hp2 : p2.q = 2 := by norm_num [p2,PParabolic.Exponent.q]
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  have hV2 : MemLp V p2.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := MemLp.of_bound hV B hVB
  obtain ⟨Z,hZ,hZs⟩ := Wiener.LocalEnergy.Weak.Testing.exists_scalar_time_sections p2 μ ν V hV2
  let av := fun (z : Lp ℝ p2.q ν) (t : ℝ) => h⁻¹ * ∫ s in Ioc (t-h) t, z s ∂ν
  let F := fun (z : Lp ℝ p2.q ν) (t : ℝ) => η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (av z t)
  let f := fun y : PParabolic.Space n × ℝ => F (Z y.1) y.2
  let d := fun y : PParabolic.Space n × ℝ => deriv (F (Z y.1)) y.2
  let v0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V
  let f0 := fun z : PParabolic.Space n × ℝ =>
    η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => v0 (z.1,t)) z.2)
  have hv0x (x : PParabolic.Space n) : (fun t => v0 (x,t)) = (Ioo b T).indicator (fun t => V (x,t)) := by
    funext t
    by_cases ht : t ∈ Ioo b T
    · simp only [v0,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
        indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo b T from ⟨mem_univ _,ht⟩),indicator_of_mem ht]
    · simp only [v0,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
        indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hmem => ht hmem.2),
        indicator_of_notMem ht]
  have hav (x : PParabolic.Space n) (hx : (Z x : ℝ → ℝ) =ᵐ[ν] fun t => V (x,t)) (t : ℝ) :
      av (Z x) t = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => v0 (x,s)) t := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_window _ hh.le t,hv0x]
    change h⁻¹ * (∫ s in Ioc (t-h) t, Z x s ∂ν) = _
    congr 1
    calc
      _ = ∫ s in Ioc (t-h) t, V (x,s) ∂ν := integral_congr_ae (ae_restrict_of_ae hx)
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
        change (∫ s, V (x,s) ∂(volume.restrict (Ioo b T)).restrict (Ioc (t-h) t)) = _
        rw [Measure.restrict_restrict measurableSet_Ioc,inter_comm]
  have hparam : Continuous (Function.uncurry F) :=
    (hη.continuous.comp continuous_snd).mul
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp (Wiener.LocalEnergy.Weak.Testing.continuous_l2_backward_window_of_eq ν p2.q hp2 h hh.le))
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcη hη (by simp)
  let C : ℝ≥0 := ⟨|h⁻¹| * (2*B),mul_nonneg (abs_nonneg _) (by positivity)⟩
  have hVBs : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, ‖V (x,t)‖ ≤ B := Measure.ae_ae_of_ae_prod hVB
  have hLip : ∀ᵐ x ∂μ, LipschitzWith (C+L*⟨k,hk⟩) (fun t => f (x,t)) := by
    filter_upwards [hZs,hVBs] with x hx hBx
    have hvs : MemLp (fun t => V (x,t)) p2.q ν := (Lp.memLp (Z x)).ae_eq hx
    have hvx : MemLp (fun t => v0 (x,t)) p2.q volume := by
      rw [hv0x]
      exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hvs
    have hvB : ∀ᵐ t ∂volume, ‖v0 (x,t)‖ ≤ B := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hBx] with t ht
      rw [congrFun (hv0x x) t]
      by_cases htime : t ∈ Ioo b T
      · rw [indicator_of_mem htime]
        exact ht htime
      · rw [indicator_of_notMem htime,norm_zero]
        exact hB
    have havLip : LipschitzWith C (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => v0 (x,t))) :=
      Wiener.LocalEnergy.Weak.Testing.backwardTimeAverage_lipschitz_of_ae_bound p2 hvx hB hvB hh
    have he : (fun t => f (x,t)) = fun t =>
        η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => v0 (x,s)) t) := by
      funext t
      dsimp only [f,F]
      rw [hav x hx t]
    rw [he]
    exact Wiener.LocalEnergy.Weak.Testing.lipschitz_capped_test_of_lipschitz_profile havLip hL hη01 hk
  have hfBound (z : PParabolic.Space n × ℝ) : 0 ≤ f z ∧ f z ≤ k := by
    have hc0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (av (Z z.1) z.2) := le_min hk (le_max_right _ _)
    exact ⟨mul_nonneg (hη01 z.2).1 hc0,
      (mul_le_mul_of_nonneg_right (hη01 z.2).2 hc0).trans
        (by simpa only [one_mul,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart] using (min_le_left k (max (av (Z z.1) z.2) 0)))⟩
  have hfi : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ k := Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hfBound z).1]
    exact (hfBound z).2
  dsimp only [f] at hfi hLip
  have hfEq : f0 =ᵐ[μ.prod ν] f := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hZs] with z hz
    dsimp only [f0,f,F]
    rw [hav z.1 hz z.2]
  have hdEq : d =ᵐ[μ.prod ν] fun z : PParabolic.Space n × ℝ => deriv (fun t => f0 (z.1,t)) z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hZs] with z hz
    have he : F (Z z.1) = fun t => f0 (z.1,t) := by
      funext t
      dsimp only [F,f0]
      rw [hav z.1 hz t]
    dsimp only [d]
    rw [he]
  have hmeasure : volume.restrict (D ×ˢ Ioo b T) = μ.prod ν := by
    dsimp only [μ,ν]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  change Integrable (fun z : PParabolic.Space n × ℝ => deriv (fun t => f0 (z.1,t)) z.2)
      (volume.restrict (D ×ˢ Ioo b T)) ∧ _
  rw [hmeasure]
  clear_value F av C
  have hID0 := Wiener.LocalEnergy.Weak.Testing.lp_parametric_joint_time_identity p2 μ ν b T hbt Z hZ F hparam
  have hID1 := hID0 (C+L*⟨k,hk⟩) k
  have hID2 := hID1 hfi
  have hID := hID2 hLip
  obtain ⟨hdi,hid⟩ := hID
  refine ⟨hdi.congr hdEq,?_⟩
  intro φ hφ hc hs
  calc
    _ = ∫ z, f z*fderiv ℝ φ z (0,1) ∂μ.prod ν := integral_congr_ae
      (hfEq.mono fun z hz => congrArg (fun a => a*fderiv ℝ φ z (0,1)) hz)
    _ = -(∫ z, d z*φ z ∂μ.prod ν) := hid φ hφ hc
      (fun z hz => ⟨mem_univ _,(hs hz).2⟩)
    _ = _ := by
      congr 1
      exact integral_congr_ae (hdEq.mono fun z hz => congrArg (fun a => a*φ z) hz)

end Wiener.LocalEnergy.Weak.Testing

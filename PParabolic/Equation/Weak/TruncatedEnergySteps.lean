/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Each theorem states its universally quantified hypotheses explicitly; all
objects are the original raw representatives. -/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Equation.Weak.TruncatedEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Weak


private theorem lower_positivePart_weakGradient {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) (k : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (k-w x) 0)
      (fun x i => if w x < k then -w.grad x i else 0) := by
  let F : ℝ → ℝ := fun r => max (k-r) 0
  have hs : LipschitzWith 1 (fun r : ℝ => k-r) := by
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show (k-r)-(k-s) = -(r-s) by ring, abs_neg]
  have hF : LipschitzWith 1 F := hs.max_const 0
  have hd (r : ℝ) (hr : r ≠ k) : deriv F r = if r < k then -1 else 0 := by
    rcases lt_or_gt_of_ne hr with hr | hr
    · have he : F =ᶠ[𝓝 r] (fun s => k-s) := by
        filter_upwards [Iio_mem_nhds hr] with s hs
        exact max_eq_left (sub_nonneg.mpr hs.le)
      have ha : HasDerivAt F (-1) r := by
        simpa only [zero_sub] using
          ((hasDerivAt_const r k).sub (hasDerivAt_id r)).congr_of_eventuallyEq he
      rw [ha.deriv, if_pos hr]
    · have he : F =ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact max_eq_right (sub_nonpos.mpr hs.le)
      rw [(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he |>.deriv, if_neg hr.not_gt]
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w F 1 hF)) EventuallyEq.rfl)
  intro i
  filter_upwards [PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {k}
    (measure_singleton k)] with x hx
  by_cases he : w x = k
  · have hz := hx (by simpa only [mem_singleton_iff] using he)
    simp only [hz, Pi.zero_apply, mul_zero, neg_zero, ite_self]
  · rw [hd (w x) he]
    split_ifs <;> simp only [neg_one_mul, zero_mul]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.lower_positivePart {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => max (k-u y) 0)
      (fun y => if u y < k then -G y else 0) := by
  have hs : Continuous (fun r : ℝ => max (k-r) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hm : NullMeasurableSet {y | u y < k} (volume.restrict U) :=
    nullMeasurableSet_lt hu.1.aemeasurable aemeasurable_const
  refine ⟨hs.comp_aestronglyMeasurable hu.1, hu.2.1.neg.indicator₀ hm, ?_⟩
  intro D hD hc a b hab hQ
  have hE := hu.2.2 D hD hc a b hab hQ
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hmD : NullMeasurableSet {y | u y < k} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hg : MemLp (fun y => if u y < k then -G y else 0) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply hE.gradient_memLp.norm.mono' (hE.gradient_memLp.aestronglyMeasurable.neg.indicator₀ hmD)
    filter_upwards with y
    change ‖if u y < k then -G y else 0‖ ≤ ‖G y‖
    split_ifs
    · exact (norm_neg _).le
    · simpa only [norm_zero] using norm_nonneg (G y)
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_lower_height p hE.value_memLp k, hg, ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t hvt hgt hwt
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => G (x,t) i
      memLp := hvt
      gradMemLp := fun i => hgt.eval_piLp i
      hasWeakGradient := hwt }
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (Wiener.LocalEnergy.Weak.lower_positivePart_weakGradient p D hD hb w k)) EventuallyEq.rfl)
  intro i
  filter_upwards with x
  split_ifs <;> rfl

private theorem lower_positivePart_principal {n : ℕ} (p : PParabolic.Exponent) (v : PParabolic.HilbertVec n) (r k : ℝ) :
    let H := if r < k then -v else 0
    (r < k → H = -v) ∧ -inner ℝ (PParabolic.Equation.pFlux p v) H = ‖H‖^p.val := by
  dsimp only
  by_cases hr : r < k
  · simp only [hr, ite_true, inner_neg_right, neg_neg, norm_neg, true_implies]
    exact ⟨trivial, (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p v)⟩
  · simp only [hr, ite_false, false_implies, inner_zero_right, neg_zero, norm_zero,
      Real.zero_rpow p.pos.ne', and_self]


theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_time_section {n : ℕ} {η : PParabolic.Space n × ℝ → ℝ} {C : ℝ≥0}
    (hη : LipschitzWith C η) (x : PParabolic.Space n) :
    LipschitzWith C (fun t => η (x,t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hη.dist_le_mul (x,s) (x,t)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_deriv_lipschitz_time_section {n : ℕ} {η : PParabolic.Space n × ℝ → ℝ} {C : ℝ≥0}
    (hη : LipschitzWith C η) (D : Set (PParabolic.Space n)) :
    ∀ᵐ x ∂volume.restrict D, ∀ᵐ t ∂volume,
      deriv (fun r => η (x,r)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hj : ∀ᵐ y ∂(volume.restrict D).prod volume, DifferentiableAt ℝ η y := by
    apply ae_mono (show (volume.restrict D).prod (volume : Measure ℝ) ≤ volume by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact hη.ae_differentiableAt
  filter_upwards [Measure.ae_ae_of_ae_prod hj] with x hx
  filter_upwards [hx] with t ht
  exact (ht.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
private theorem HasEnergyOn.integral_capped_steklov_time_lipschitz {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hb : Bornology.IsBounded D)
    (h : ℝ) (hh : 0 < h) (k M : ℝ) (hM : 0 ≤ M)
    (c d : ℝ) (hcd : c ≤ d) (η : PParabolic.Space n × ℝ → ℝ)
    (C : ℝ≥0) (hη : LipschitzWith C η) (hcη : HasCompactSupport η) :
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)
    let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*η y
    Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
    Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
    (∀ t, Integrable (fun x => E (x,t)*η (x,t)) (volume.restrict D)) ∧
    (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
      -(∫ x in D, E (x,d)*η (x,d)) + (∫ x in D, E (x,c)*η (x,c)) +
        ∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo c d)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
  let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)
  let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*η y
  have hvi : Integrable v (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hAi : Integrable A (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (memLp_one_iff_integrable.mpr hvi) h)
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh c d
  have hEc : Integrable E (μ.prod ν) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy p hAvg.value_memLp k M hM
  have hηtop : MemLp η ∞ (μ.prod ν) := hη.continuous.memLp_of_hasCompactSupport hcη
  have hdηtop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ∞ (μ.prod ν) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_first_partials_lipschitz hη (μ.prod ν)).1
  have hEi : Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (μ.prod ν) := by
    apply (hEc.smul_of_top_right hdηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hWtop : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)) ∞ (μ.prod ν) := by
    apply MemLp.of_bound
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.comp (continuous_const.sub continuous_id)).comp_aestronglyMeasurable hAvg.value_memLp.aestronglyMeasurable) M
    filter_upwards with y
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)‖ ≤ M
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hM (le_max_right _ _))]
    exact min_le_left _ _
  have hTi : Integrable T (μ.prod ν) := by
    have hAc : Integrable A (μ.prod ν) := hAi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hAW : Integrable (fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)) (μ.prod ν) := by
      apply (hAc.smul_of_top_right hWtop).congr
      filter_upwards with y
      exact mul_comm _ _
    apply (hAW.smul_of_top_right hηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hend (t : ℝ) : Integrable (fun x => E (x,t)*η (x,t)) μ := by
    have hEt : Integrable (fun x => E (x,t)) μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_averagedValue_section (hE := hE) hb h t)) k M hM
    have hηt : MemLp (fun x => η (x,t)) ∞ μ :=
      (hη.continuous.comp (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcη t)
    apply (hEt.smul_of_top_right hηt).congr
    filter_upwards with x
    exact mul_comm _ _
  refine ⟨hTi,hEi,hend,?_⟩
  have hscalar : ∀ᵐ x ∂μ,
      (∫ t in Ioo c d, T (x,t)) = -E (x,d)*η (x,d)+E (x,c)*η (x,c)+
        ∫ t in Ioo c d, E (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
    filter_upwards [hvi.prod_right_ae, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_deriv_lipschitz_time_section hη D] with x hx hder
    have hqx : AbsolutelyContinuousOnInterval (fun t => η (x,t)) c d :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_time_section hη x).lipschitzOnWith.absolutelyContinuousOnInterval
    have heq := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_steklov_capped_lower_time (fun t => v (x,t)) (fun t => η (x,t))
      k M c d h hx.locallyIntegrable hh hqx).2
    have hderint : (∫ t in c..d, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M
        (k-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (x,t)) t)*deriv (fun r => η (x,r)) t) =
        ∫ t in c..d, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M
          (k-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (x,t)) t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hder] with t ht _
      rw [ht]
    rw [hderint] at heq
    simpa only [intervalIntegral.integral_of_le hcd,← restrict_Ioo_eq_restrict_Ioc,
      T,A,E,vh,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient] using heq
  change (∫ y, T y ∂μ.prod ν) = -(∫ x, E (x,d)*η (x,d) ∂μ)+
    (∫ x, E (x,c)*η (x,c) ∂μ)+(∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ.prod ν)
  rw [integral_prod _ hTi,integral_prod _ hEi]
  calc
    _ = ∫ x, -E (x,d)*η (x,d)+E (x,c)*η (x,c)+
        ∫ t, E (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) ∂ν ∂μ := integral_congr_ae hscalar
    _ = _ := by
      have hc := integral_add ((hend d).neg.add (hend c)) hEi.integral_prod_left
      simp only [Pi.add_apply,Pi.neg_apply] at hc
      have hsum := integral_add (hend d).neg (hend c)
      simp only [Pi.neg_apply] at hsum
      rw [hsum,integral_neg] at hc
      simpa only [neg_mul] using hc

theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.capped_fixed_h_endpoints :
      ∀ {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)}
          {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
          (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
          (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
          (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
          (h : ℝ) (_hh : 0 < h) (k M q : ℝ) (_hM : 0 < M) (_hq : max p.val 2 ≤ q)
          (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (_hz : LipschitzWith L zeta)
          (_hcz : HasCompactSupport zeta) (_hz01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
          (c d : ℝ) (_hac : a < c) (_hcd : c ≤ d) (_hdb : d < b-h),
        let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
        let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
        let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
        let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)
        let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*zeta y^q
        let B := fun y => E y*(q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
        (∀ᵐ x ∂volume.restrict D, LocallyIntegrable (fun t => v (x,t)) volume) ∧
        Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧ Integrable B (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
        (∀ t, Integrable (fun x => E (x,t)*zeta (x,t)^q) (volume.restrict D)) ∧
        (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
          ∫ x in D, ∫ t in Ioo c d, T (x,t) ∧
        (∫ y, B y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
          ∫ x in D, ∫ t in Ioo c d, B (x,t) ∧
        (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
          -(∫ x in D, E (x,d)*zeta (x,d)^q) + (∫ x in D, E (x,c)*zeta (x,c)^q) +
            ∫ y, B y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d
 := by
  intro n p U u G hu D hD hc a b hab hQ h hh k M q hM hq zeta L hz hcz hz01 c d _hac hcd _hdb
  dsimp only
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo c d)
  let η := fun y => zeta y^q
  have hq1 : 1 ≤ q := (le_max_right p.val 2).trans hq |>.trans' (by norm_num)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hq1
  have hη := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hz hz01 hq1
  have hcη : HasCompactSupport η := hcz.comp_left (g := fun r : ℝ => r^q) (Real.zero_rpow hq0.ne')
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have he := (Wiener.LocalEnergy.Weak.HasEnergyOn.integral_capped_steklov_time_lipschitz (hE := hE) hb h hh k M hM.le c d hcd
    η _ hη hcη)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hvi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u) (μ.prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hder : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = (q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y := by
    have hd := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_derivatives hz q hq1 (fun _ => (1:ℝ)) contDiff_const
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [ae_mono hm hd] with y hy
    simpa only [η, mul_one, deriv_const, mul_zero, one_mul, zero_add] using hy.2
  have hBi0 := he.2.1.congr (hder.mono fun y hy => congrArg
    (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)*r) hy)
  have hBi : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M
      (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)*(q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) := by simpa only [mul_assoc] using hBi0
  refine ⟨hvi.prod_right_ae.mono (fun x hx => hx.locallyIntegrable), he.1, hBi,
    he.2.2.1, integral_prod _ he.1, integral_prod _ hBi, ?_⟩
  have hBint := integral_congr_ae (hder.mono fun y hy => congrArg
    (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)*r) hy)
  simpa only [η, mul_assoc] using he.2.2.2.trans
    (congrArg (fun r => -(∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M
      (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u (x,d))*η (x,d))+
      (∫ x in D, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u (x,c))*η (x,c))+r) hBint)

theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_lipschitz_power_test :
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
            (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
            (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
            (_h : ℝ) (_hh : 0 < _h) (k M : ℝ) (_hM : 0 < M)
            (q : ℝ) (_hq : max p.val 2 ≤ q)
            (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (_hz : LipschitzWith L zeta)
            (_hcη : HasCompactSupport zeta)
            (_hsη : tsupport zeta ⊆ PParabolic.spaceTimeCylinder D a (b-_h)) (_hη01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1),
        let η := fun y => zeta y^q
            let μ := (volume.restrict D).prod (volume : Measure ℝ)
        let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
        let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
          (fun y => PParabolic.Equation.pFlux p (G y) i)
        let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue _h a b u
        let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient _h a b G
        let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)
        let H := fun y => if k-M < vh y ∧ vh y < k then -Gh y else 0
        let f := fun y => η y*W y
        let g := fun y => (η y) • H y + (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
        Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient _h v y*f y) μ ∧
        (∀ i, Integrable (fun y =>
          PParabolic.Analysis.Internal.movingTimeAverage _h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
        0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient _h v y*f y + ∑ i,
          PParabolic.Analysis.Internal.movingTimeAverage _h (fun t => F i (y.1,t)) y.2*g y i ∂μ)
 := by
  intro n p U u G hu D hD hc a b hab hQ h hh k M hM q hq zeta L hz hcz hsz hz01
  dsimp only
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)
  let H := fun y => if k-M < vh y ∧ vh y < k then -Gh y else 0
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.HilbertVec.ofVec fun i =>
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  let η := fun y => zeta y^q
  have hb : Bornology.IsBounded D := hc.isBounded.subset subset_closure
  have hE := hu.1.2.2 D hD hc a b hab hQ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hvi : Integrable v μ := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hAi : Integrable A μ := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (memLp_one_iff_integrable.mpr hvi) h)
  have hvm : MemLp vh p.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage
    (volume.restrict D) p (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u hE.value_memLp) hh
  have hGm : MemLp Gh p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i)) hh
  have hFm : MemLp F p.dual.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ ((PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp).eval_piLp i)) hh
  have hWm : MemLp W ∞ μ := by
    apply memLp_top_of_bound
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz M).continuous.comp (continuous_const.sub continuous_id)).comp_aestronglyMeasurable hvm.aestronglyMeasurable) M
    filter_upwards with y
    change ‖PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)‖ ≤ M
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,abs_of_nonneg (le_min hM.le (le_max_right _ _))]
    exact min_le_left _ _
  have hmask : NullMeasurableSet {y | k-M < vh y ∧ vh y < k} μ :=
    (nullMeasurableSet_lt aemeasurable_const hvm.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt hvm.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hHm : MemLp H p.q μ := by
    have hmH : AEStronglyMeasurable H μ := by
      apply (hGm.aestronglyMeasurable.neg.indicator₀ hmask).congr
      filter_upwards with y
      simp only [Set.indicator_apply,Set.mem_ofPred_eq,Pi.neg_apply,H]
    apply hGm.norm.mono' hmH
    filter_upwards with y
    change ‖if k-M < vh y ∧ vh y < k then -Gh y else 0‖ ≤ ‖Gh y‖
    split_ifs
    · exact (norm_neg _).le
    · simpa only [norm_zero] using norm_nonneg (Gh y)
  have hAW : Integrable (fun y => A y*W y) μ := by
    apply (hAi.smul_of_top_right hWm).congr
    filter_upwards with y
    exact mul_comm _ _
  have hFH : Integrable (fun y => inner ℝ (F y) (H y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hFm hHm
  let B := fun y => A y*W y+inner ℝ (F y) (H y)
  have hB : Integrable B μ := hAW.add hFH
  let J := fun y => W y • F y
  have hJ : MemLp J p.dual.q μ := hWm.smul hFm
  have hμ : μ ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hinner (v w : PParabolic.HilbertVec n) : inner ℝ v w = ∑ i, v i*w i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hidentity (φ : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) :
      A y*(φ y*W y)+∑ i, F y i*(φ y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) i =
        B y*φ y+inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) := by
    rw [← hinner,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      show inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) =
        W y*inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) from real_inner_smul_left _ _ _]
    dsimp only [B]
    ring
  have hsign (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder D a (b-h)) (hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) :
      0 ≤ (∫ y, (0:ℝ)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y ∂μ)-(∫ y, -B y*φ y ∂μ)+
        ∫ y, inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ := by
    have hi := ((PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_test (hu := hu) D hD hc a b hab hQ h hh k M hM φ hφ hcφ hsφ hφ01)).2.2
    have hφtop : MemLp φ ∞ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
    have hBφ : Integrable (fun y => B y*φ y) μ := by
      apply (hB.smul_of_top_right hφtop).congr
      filter_upwards with y
      exact mul_comm _ _
    have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) p.q μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hφ hcφ p.q volume).mono_measure hμ
    have hcross := PParabolic.Analysis.Internal.integrable_dual_inner p hJ hgrad
    have heq : (∫ y, A y*(φ y*W y)+∑ i, F y i*(φ y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) i ∂μ) =
        (∫ y, B y*φ y ∂μ)+(∫ y, inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ) := by
      rw [← integral_add hBφ hcross]
      exact integral_congr_ae (Eventually.of_forall (hidentity φ))
    change 0 ≤ ∫ y, A y*(φ y*W y)+∑ i, F y i*(φ y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) i ∂μ at hi
    rw [heq] at hi
    simpa only [zero_mul,integral_zero,neg_mul,integral_neg,zero_sub,neg_neg] using hi
  have hq1 : 1 ≤ q := (by norm_num : (1:ℝ) ≤ 2).trans ((le_max_right p.val 2).trans hq)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hq1
  have hη := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_source_cutoff_power hz hz01 hq1
  have hcη : HasCompactSupport η := hcz.comp_left (g := fun r : ℝ => r^q) (Real.zero_rpow hq0.ne')
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h) := by
    apply subset_trans (tsupport_comp_subset (g := fun r : ℝ => r^q) (Real.zero_rpow hq0.ne') zeta) hsz
  have hη01 (y : PParabolic.Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
    ⟨Real.rpow_nonneg (hz01 y).1 _, Real.rpow_le_one (hz01 y).1 (hz01 y).2 hq0.le⟩
  have hηtop : MemLp η ∞ μ := hη.continuous.memLp_of_hasCompactSupport hcη
  have hgradη : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_partial_lipschitz_compact hη hcη p (PParabolic.FunctionSpaces.Internal.basisVec i,0)).mono_measure hμ
  have hgm : MemLp (fun y => η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ :=
    (hηtop.smul hHm).add (hWm.smul hgradη)
  have htime : Integrable (fun y => A y*(η y*W y)) μ := by
    have hi := hAW.smul_of_top_right hηtop
    apply hi.congr
    filter_upwards with y
    change η y*(A y*W y) = A y*(η y*W y)
    ring
  have hcoord (i : Fin n) : Integrable (fun y => F y i*(η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i) μ := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    exact (hFm.eval_piLp i).integrable_mul (hgm.eval_piLp i)
  have hlim := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_joint_residual_nonneg p hμ (PParabolic.spaceTimeCylinder D a (b-h))
    (hD.prod isOpen_Ioo) (fun _ => 0) (fun y => -B y) J MemLp.zero hB.neg hJ hsign
    hη hcη hsη hη01
  refine ⟨htime,hcoord,?_⟩
  have hBη : Integrable (fun y => B y*η y) μ := by
    apply (hB.smul_of_top_right hηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hcross := PParabolic.Analysis.Internal.integrable_dual_inner p hJ hgradη
  have hi : 0 ≤ (∫ y, B y*η y ∂μ)+(∫ y, inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ) := by
    simpa only [zero_mul,integral_zero,neg_mul,integral_neg,zero_sub,neg_neg] using hlim.2.2.2
  rw [← integral_add hBη hcross] at hi
  exact hi.trans_eq (integral_congr_ae (Eventually.of_forall fun y => (hidentity η y).symm))

private theorem capped_steklov_proof_step :
    (
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
            (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
            (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
            (_h : ℝ) (_hh : 0 < _h) (k M : ℝ) (_hM : 0 < M)
            (q : ℝ) (_hq : max p.val 2 ≤ q)
            (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (_hz : LipschitzWith L zeta)
            (_hcη : HasCompactSupport zeta)
            (_hsη : tsupport zeta ⊆ PParabolic.spaceTimeCylinder D a (b-_h)) (_hη01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1),
        let η := fun y => zeta y^q
            let μ := (volume.restrict D).prod (volume : Measure ℝ)
        let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
        let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
          (fun y => PParabolic.Equation.pFlux p (G y) i)
        let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue _h a b u
        let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient _h a b G
        let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)
        let H := fun y => if k-M < vh y ∧ vh y < k then -Gh y else 0
        let f := fun y => η y*W y
        let g := fun y => (η y) • H y + (W y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
        Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient _h v y*f y) μ ∧
        (∀ i, Integrable (fun y =>
          PParabolic.Analysis.Internal.movingTimeAverage _h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
        0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient _h v y*f y + ∑ i,
          PParabolic.Analysis.Internal.movingTimeAverage _h (fun t => F i (y.1,t)) y.2*g y i ∂μ)
      ) ∧
      (
        ∀ (M s : ℝ),
        HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M s) s
      ) ∧
      (
        ∀ {M : ℝ} (_hM : 0 ≤ M) (s : ℝ),
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M s ≤ M * max s 0
      ) ∧
      (
        ∀ (f q : ℝ → ℝ) (k M a b h : ℝ)
            (_hf : LocallyIntegrable f volume) (_hh : 0 < h)
            (_hq : AbsolutelyContinuousOnInterval q a b),
        IntervalIntegrable (fun t => h⁻¹*(f (t+h)-f t)*
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*q t) volume a b ∧
        (∫ t in a..b, h⁻¹*(f (t+h)-f t)*
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*q t) =
          -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f b)*q b +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f a)*q a +
          ∫ t in a..b, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-PParabolic.Analysis.Internal.movingTimeAverage h f t)*deriv q t
      ) ∧
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
            (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
            (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
            (k M : ℝ) (_hM : 0 ≤ M) (η : PParabolic.Space n × ℝ → ℝ)
            (_hη : ContDiff ℝ 1 η) (_hcη : HasCompactSupport η)
            (_hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
            {s : ℕ → ℝ} (_hs : ∀ j, 0 < s j) (_hst : Tendsto s atTop (𝓝 0)),
        let T := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u) y *
            PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)*η y
        Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        (∀ j, Integrable (T j) ((volume.restrict D).prod volume)) ∧
        Tendsto (fun j => ∫ y, T j y ∂(volume.restrict D).prod volume) atTop
          (𝓝 (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
      ) ∧
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
            (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
            (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
            (k M : ℝ) (_hM : 0 < M) (c : ℝ) (_hcb : c < b)
            (η : PParabolic.Space n × ℝ → ℝ) (_hη : ContDiff ℝ 1 η) (_hcη : HasCompactSupport η)
            (_hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (_hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1),
        let P := fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
        Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
          ∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
      ) ∧
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U)
            {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
            (R a b : ℝ) (_hR : 0 < R) (_hab : a < b)
            (_hQ : closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U)
            (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (_hζ : LipschitzWith L zeta)
            (_hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
            (_hζsupport : ∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
              closure {x : PParabolic.Space n | ∀ i, |x i| < R})
            (q : ℝ) (_hq : p.val ≤ q) (θ : ℝ → ℝ) (_hθ : ContDiff ℝ 1 θ)
            (_hcθ : HasCompactSupport θ) (_hsθ : tsupport θ ⊆ Ioo a b)
            (_hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) (k M : ℝ) (_hM : 0 < M),
        let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
        let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(zeta y^q*deriv θ y.2+
          (θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y)
        let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*(zeta y^q*θ y.2)
        let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*q*zeta y^(q-1))*
          inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y)
        Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Integrable X (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        (∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
          ∫ y, X y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
      )
    ) ∧
    (
      ∀ {n : ℕ} {p : PParabolic.Exponent}
          {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
          (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
          (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
          (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
          (_h : ℝ) (_hh : 0 < _h)
          (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKQ : K ⊆ PParabolic.spaceTimeCylinder D a (b-_h))
          (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (_hsupp : Function.support f ⊆ K) (_hf : AEStronglyMeasurable f volume)
          (M : ℝ) (_hM : ∀ y, ‖f y‖ ≤ M) (_hf0 : ∀ y, 0 ≤ f y)
          (_hg : MemLp g p.q volume) (_hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g),
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
      let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun y => PParabolic.Equation.pFlux p (G y) i)
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient _h v y*f y) μ ∧
      (∀ i, Integrable (fun y =>
        PParabolic.Analysis.Internal.movingTimeAverage _h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
      0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient _h v y*f y + ∑ i,
        PParabolic.Analysis.Internal.movingTimeAverage _h (fun t => F i (y.1,t)) y.2*g y i ∂μ)
    ) ∧
    (
      ∀ {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)}
          {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
          (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
          (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
          (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
          (h : ℝ) (_hh : 0 < h) (k M q : ℝ) (_hM : 0 < M) (_hq : max p.val 2 ≤ q)
          (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (_hz : LipschitzWith L zeta)
          (_hcz : HasCompactSupport zeta) (_hz01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
          (c d : ℝ) (_hac : a < c) (_hcd : c ≤ d) (_hdb : d < b-h),
        let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
        let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
        let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
        let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-vh y)
        let T := fun y => A y*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-vh y)*zeta y^q
        let B := fun y => E y*(q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
        (∀ᵐ x ∂volume.restrict D, LocallyIntegrable (fun t => v (x,t)) volume) ∧
        Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧ Integrable B (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
        (∀ t, Integrable (fun x => E (x,t)*zeta (x,t)^q) (volume.restrict D)) ∧
        (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
          ∫ x in D, ∫ t in Ioo c d, T (x,t) ∧
        (∫ y, B y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
          ∫ x in D, ∫ t in Ioo c d, B (x,t) ∧
        (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
          -(∫ x in D, E (x,d)*zeta (x,d)^q) + (∫ x in D, E (x,c)*zeta (x,c)^q) +
            ∫ y, B y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d
    ) ∧
    (
      ∀ (p : PParabolic.Exponent) (q : ℝ)
          (_hq : max p.val 2 ≤ q),
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        ∀ (R a b : ℝ), 0 < R → a < b →
        closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
        ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
        (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
        (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
        (∀ x, zeta (x,a)=0) → ∀ (k : ℝ),
        let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
        ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j : ℕ,
        let M : ℝ := (j:ℝ)+1
        let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
        let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
        let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
          C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
          (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
        let F := fun t => ∫ x in D, f (x,t)
        let K := fun t => ∫ x in D, g (x,t)
        let H := fun t => ∫ x in D, r (x,t)
        Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
        Integrable H (volume.restrict (Ioo a b)) ∧
        Integrable (fun x => f (x,τ)) (volume.restrict D) ∧
        Integrable (fun x => g (x,τ)) (volume.restrict D) ∧
        Integrable (fun x => r (x,τ)) (volume.restrict D) ∧
        Integrable K (volume.restrict (Ioo a τ)) ∧ Integrable H (volume.restrict (Ioo a τ)) ∧
        F τ+(∫ t in Ioo a τ, K t) ≤ ∫ t in Ioo a τ, H t
    ) := by
  constructor
  ·
    refine ⟨?_, ?_⟩
    · exact @PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_lipschitz_power_test
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt, ?_⟩
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear, ?_⟩
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.integral_steklov_capped_lower_time, ?_⟩
    refine ⟨@PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_time_limit, ?_⟩
    refine ⟨@PParabolic.IsWeakSupersolutionWith.Internal.capped_interior_distribution, ?_⟩
    exact @PParabolic.IsWeakSupersolutionWith.Internal.source_cutoff_capped_distribution

  ·
    refine ⟨@PParabolic.IsWeakSupersolutionWith.Internal.forward_bounded_test, ?_⟩
    refine ⟨?_, @PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_terminal_common_constant⟩
    exact @PParabolic.IsWeakSupersolutionWith.Internal.capped_fixed_h_endpoints

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lower_truncated_energy_proof_step :
    (
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
            {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ),
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => max (k-u y) 0)
          (fun y => if u y < k then -G y else 0) ∧
        (∀ᵐ y ∂volume.restrict U,
          let H := if u y < k then -G y else 0
          (u y < k → H = -G y) ∧
          -inner ℝ (PParabolic.Equation.pFlux p (G y)) H = ‖H‖^p.val)
      ) ∧
      (
        ∀ (p : PParabolic.Exponent) (q : ℝ) (_hq : p.val ≤ q),
        ∃ C : ℝ, 0 < C ∧ ∀ w g z d : ℝ,
          0 ≤ w → 0 ≤ g → 0 ≤ z → 0 ≤ d →
          q*w*g^(p.val-1)*z^(q-1)*d ≤
            (1/2:ℝ)*z^q*g^p.val+C*w^p.val*z^(q-p.val)*d^p.val
      ) ∧
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
            {s : ℕ → ℝ} (_hs : ∀ j, 0 < s j) (_hst : Tendsto s atTop (𝓝 0)),
        Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y-u y)
          p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y-G y)
          p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0) ∧
        ∀ i : Fin n, Tendsto (fun j => eLpNorm (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s j)
          (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2-
            PParabolic.Equation.pFlux p (G y) i) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) atTop (𝓝 0)
      ) ∧
      (
        ∀ {n : ℕ} {p : PParabolic.Exponent}
            {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
            (_hu : PParabolic.IsWeakSupersolutionWith p U u G)
            (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (_hc : IsCompact (closure D))
            (a b : ℝ) (_hab : a < b) (_hQ : closure D ×ˢ Icc a b ⊆ U)
            (k M : ℝ) (_hM : 0 < M) (η : PParabolic.Space n × ℝ → ℝ)
            (_hη : ContDiff ℝ 1 η) (_hcη : HasCompactSupport η)
            (_hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
            {s : ℕ → ℝ} (_hs : ∀ j, 0 < s j) (_hst : Tendsto s atTop (𝓝 0)),
        let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)
        let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y < k
            then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G y else 0
        let gs := fun j y => η y • Hs j y + Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
        let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
          (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
        let P := fun y => -η y*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
        (∀ j, Integrable (fun y => ∑ i, Fs j i y*gs j y i) ((volume.restrict D).prod volume)) ∧
        Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        Tendsto (fun j => ∫ y, ∑ i, Fs j i y*gs j y i ∂(volume.restrict D).prod volume)
          atTop (𝓝 (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
      ) ∧
      (
        ∀ (p : PParabolic.Exponent) (q : ℝ) (_hq : p.val ≤ q),
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
          (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G →
          ∀ (R a b : ℝ), 0 < R → a < b →
          closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
          ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
          (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
          (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
            closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
          ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
          (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) → ∀ (k M : ℝ), 0 < M →
          let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
          let P := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q*deriv θ y.2
          let T := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*(θ y.2*q*zeta y^(q-1))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y
          let A := fun y => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*(zeta y^q*θ y.2)
          let S := fun y => (max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2
          let E := fun y => if M ≤ max (k-u y) 0 then
            M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0
          Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          Integrable E (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
          (1/2:ℝ)*(∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
            (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
            C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+(∫ y, E y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)
      ) ∧
      (
        ∀ (p : PParabolic.Exponent) (q : ℝ)
            (_hq : max p.val 2 ≤ q),
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
          (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G →
          ∀ (R a b : ℝ), 0 < R → a < b →
          closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
          ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
          (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
          (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
            closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
          (∀ x, zeta (x,a)=0) → ∀ (k : ℝ),
          let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
          ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j : ℕ,
          let M : ℝ := (j:ℝ)+1
          let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
          let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
          let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
            C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
            (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
          let F := fun t => ∫ x in D, f (x,t)
          let K := fun t => ∫ x in D, g (x,t)
          let H := fun t => ∫ x in D, r (x,t)
          Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
          Integrable H (volume.restrict (Ioo a b)) ∧
          Integrable (fun x => f (x,τ)) (volume.restrict D) ∧
          Integrable (fun x => g (x,τ)) (volume.restrict D) ∧
          Integrable (fun x => r (x,τ)) (volume.restrict D) ∧
          Integrable K (volume.restrict (Ioo a τ)) ∧ Integrable H (volume.restrict (Ioo a τ)) ∧
          F τ+(∫ t in Ioo a τ, K t) ≤ ∫ t in Ioo a τ, H t
      ) ∧
      (
        ∀ {α : Type*} [MeasurableSpace α]
            {μ : Measure α} (u v : α → ℝ) (_hu : AEMeasurable u μ) (_hv : AEMeasurable v μ)
            (_hv0 : ∀ᵐ y ∂μ, 0 ≤ v y) (k : ℝ),
        Tendsto (fun j : ℕ => ∫⁻ y, ENNReal.ofReal
          (if k-((j:ℝ)+1) < u y ∧ u y < k then v y else 0) ∂μ) atTop
          (𝓝 (∫⁻ y, ENNReal.ofReal (if u y < k then v y else 0) ∂μ))
      ) ∧
      (
        ∀ {α : Type*} [MeasurableSpace α]
            {μ : Measure α} (s w : α → ℝ) (_hs : AEMeasurable s μ) (_hw : AEMeasurable w μ)
            (_hw0 : ∀ᵐ x ∂μ, 0 ≤ w x),
        Tendsto (fun j : ℕ => ∫⁻ x, ENNReal.ofReal (2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ((j:ℝ)+1) (s x)*w x)) ∂μ)
          atTop (𝓝 (∫⁻ x, ENNReal.ofReal (w x*(max (s x) 0)^2) ∂μ))
      ) ∧
      (
        ∀ (p : PParabolic.Exponent) (q : ℝ)
            (_hq : max p.val 2 ≤ q),
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
          (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u g →
          ∀ (R a b k : ℝ), 0 < R → a < b →
          (let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
           closure D ×ˢ Icc a b ⊆ U →
           ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
           (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
           (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆ closure D) →
           (∀ x, zeta (x,a) = 0) →
           let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
             ((max (k-u y) 0)^p.val*zeta y^(q-p.val)*
               ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val +
              (max (k-u y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
                 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
           (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
              (zeta (x,t)^q*(max (k-u (x,t)) 0)^2))
             (volume.restrict (Ioo a b))) +
             (∫⁻ y, ENNReal.ofReal
               (zeta y^q*‖if u y < k then -g y else 0‖^p.val)
                 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs)
      )
    ) ∧
    (
      ∀ (p : PParabolic.Exponent) (q : ℝ)
          (_hq : max p.val 2 ≤ q),
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U u G →
        ∀ (R a b : ℝ), 0 < R → a < b →
        closure {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Icc a b ⊆ U →
        ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
        (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
        (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
        (∀ x, zeta (x,a)=0) → ∀ (k M : ℝ), 0 < M →
        let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
        let f := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*zeta y^q
        let g := fun y => (1/2:ℝ)*(if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*zeta y^q
        let r := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*q*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|+
          C*(max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val+
          (if M ≤ max (k-u y) 0 then M*‖PParabolic.Equation.pFlux p (G y)‖*‖q*zeta y^(q-1)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖‖ else 0)
        let F := fun t => ∫ x in D, f (x,t)
        let K := fun t => ∫ x in D, g (x,t)
        let H := fun t => ∫ x in D, r (x,t)
        Integrable F (volume.restrict (Ioo a b)) ∧ Integrable K (volume.restrict (Ioo a b)) ∧
        Integrable H (volume.restrict (Ioo a b)) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo a b),
          Integrable (fun x => f (x,τ)) (volume.restrict D) ∧
          Integrable (fun x => g (x,τ)) (volume.restrict D) ∧
          Integrable (fun x => r (x,τ)) (volume.restrict D) ∧
          ∀ (ε : ℕ → ℝ), (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
          (∀ j, a+ε j ≤ τ) → (∀ j, τ+ε j < b) →
          (∀ j, ContDiff ℝ 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j)) ∧
            HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j)) ∧
            tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j)) ⊆ Ioo a b ∧
            (∀ t, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t ≤ 1)) ∧
          (∀ t, t ≠ τ → Tendsto (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) atTop
            (𝓝 ((Ioo a τ).indicator (fun _ => (1:ℝ)) t))) ∧
          (∀ j, Integrable (fun t => F t*deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j)) t)
              (volume.restrict (Ioo a b)) ∧
            Integrable (fun t => K t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) (volume.restrict (Ioo a b)) ∧
            Integrable (fun t => H t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t) (volume.restrict (Ioo a b))) ∧
          Tendsto (fun j => ∫ t in Ioo a b, K t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t)
            atTop (𝓝 (∫ t in Ioo a τ, K t)) ∧
          Tendsto (fun j => ∫ t in Ioo a b, H t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j) t)
            atTop (𝓝 (∫ t in Ioo a τ, H t)) ∧
          Tendsto (fun j => ∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (a+ε j-t))
            atTop (𝓝 0) ∧
          Tendsto (fun j => ∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j) (τ-t))
            atTop (𝓝 (F τ)) ∧
          Tendsto (fun j => ∫ t in Ioo a b, F t*deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ (ε j)) t)
            atTop (𝓝 (-F τ)))
    ) := by
  constructor
  ·
    refine ⟨?_, ?_⟩
    · intro n p U u G hu k
      refine ⟨hu.lower_positivePart k, ?_⟩
      exact Eventually.of_forall fun y => Wiener.LocalEnergy.Weak.lower_positivePart_principal p (G y) (u y) k
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant, ?_⟩
    refine ⟨@PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto, ?_⟩
    refine ⟨@PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_spatial_limit_full_time, ?_⟩
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_cutoff_capped_energy_constant, ?_⟩
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_terminal_common_constant, ?_⟩
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lintegral_active_lower_caps, ?_⟩
    refine ⟨@PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lintegral_twice_cappedPositiveEnergy, ?_⟩
    exact @PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended
  ·
    intro p q hq
    obtain ⟨C,hC,hsource⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_capped_scalar_distribution_constant p q hq
    refine ⟨C,hC,?_⟩
    intro n U hU u G hu R a b hR hab hQ zeta L hz hz01 hsupp hbottom k M hM
    obtain ⟨hF,hK,hH,hgood,hpos,hcollar,hweak⟩ :=
      hsource n U hU u G hu R a b hR hab hQ zeta L hz hz01 hsupp hbottom k M hM
    refine ⟨hF,hK,hH,?_⟩
    filter_upwards [hgood, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hF,
      ae_restrict_mem measurableSet_Ioo] with τ hgoodτ hupp hτ
    refine ⟨hgoodτ.1,hgoodτ.2.1,hgoodτ.2.2,?_⟩
    intro ε hε hlim hgap hupper
    have hadm j := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible (hε j) (hgap j) (hupper j)
    have hlow := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeKernel_bottom hF (fun t => (hpos t).1) hcollar hε hlim
    have hwithin : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hε⟩
    have hhigh := hupp.comp hwithin
    refine ⟨hadm, (fun t ht => PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeWindow hτ.1 hε hlim hgap t ht),
      (fun j => ?_),
      PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_cappedEnergyTimeWindow hτ.1 hτ.2 hK hε hlim hgap,
      PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_cappedEnergyTimeWindow hτ.1 hτ.2 hH hε hlim hgap,
      hlow,hhigh,?_⟩
    · have hw := hweak _ (hadm j).1 (hadm j).2.1 (hadm j).2.2.1 (hadm j).2.2.2
      exact ⟨hw.1,hw.2.1,hw.2.2.1⟩
    · have hdiff := hlow.sub hhigh
      simp only [zero_sub] at hdiff
      apply hdiff.congr'
      exact Eventually.of_forall fun j =>
        (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (hε j) hF).2.2.symm
end Wiener.LocalEnergy.Weak

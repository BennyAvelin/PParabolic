/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.Testing.NonlinearTests
public import PParabolic.Equation.Weak.Testing.FluxAverages
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.Analysis.LpSections
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff NNReal
namespace Wiener.LocalEnergy.Weak
/-- All scalar claims in the difference paragraph, including the two breakpoints. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_calculus (e : ℝ) (he : 0 < e) :
    (∀ r, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e r ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e r ≤ e*|r|) ∧
    (∀ r, r ≠ -e → r ≠ e →
      HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e) (if |r| < e then 1 else 0) r) := by
  constructor
  · intro r
    constructor
    · by_cases hr : 0 ≤ r
      · apply intervalIntegral.integral_nonneg hr
        intro t ht
        exact (le_min ht.1 he.le).trans (le_max_right _ _)
      · have hr0 : r ≤ 0 := (le_of_not_ge hr)
        have hnon : 0 ≤ ∫ t in r..(0:ℝ), -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e t := by
          apply intervalIntegral.integral_nonneg hr0
          intro t ht
          exact neg_nonneg.mpr (max_le (neg_nonpos.mpr he.le) ((min_le_left _ _).trans ht.2))
        unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive
        rw [intervalIntegral.integral_symm]
        simpa only [intervalIntegral.integral_neg] using hnon
    · have hnorm : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e r‖ ≤ e*|r| := by
        simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive, sub_zero] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0:ℝ)) (b := r) (f := PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e) (C := e) (by
              intro t _
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨le_max_left _ _, max_le (by linarith only [he]) (min_le_right _ _)⟩))
      exact (le_abs_self _).trans hnorm
  · intro r hrm hrp
    by_cases hl : r < -e
    · have habs : ¬ |r| < e := by rw [abs_lt]; intro h; linarith only [hl, h.1]
      rw [if_neg habs]
      apply (hasDerivAt_const r (-e)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hl] with t ht
      exact max_eq_left ((min_le_left t e).trans (show t < -e from ht).le)
    · have hlr : -e < r := lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hrm)
      by_cases hu : r < e
      · rw [if_pos (abs_lt.mpr ⟨hlr, hu⟩)]
        apply (hasDerivAt_id r).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hlr, Iio_mem_nhds hu] with t htl htu
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, min_eq_left (show t < e from htu).le, max_eq_right (show -e < t from htl).le, id_eq]
      · have her : e < r := lt_of_le_of_ne (le_of_not_gt hu) (Ne.symm hrp)
        have habs : ¬ |r| < e := by rw [abs_lt]; intro h; exact (not_lt_of_ge her.le) h.2
        rw [if_neg habs]
        apply (hasDerivAt_const r e).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds her] with t ht
        simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, min_eq_right (show e < t from ht).le, max_eq_right (by linarith only [he] : -e ≤ e)]
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz (e : ℝ) : LipschitzWith 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e) :=
  (LipschitzWith.id.min_const e).const_max (-e)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_weakGradient {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) (e : ℝ) (he : 0 < e) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (w x))
      (fun x i => if |w x| < e then w.grad x i else 0) := by
  have h := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e) 1
    (PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := h) EventuallyEq.rfl)
  intro i
  have hzm := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {-e} (measure_singleton _)
  have hzp := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {e} (measure_singleton _)
  filter_upwards [hzm, hzp] with x hxm hxp
  by_cases hm : w x = -e
  · have hz : w.grad x = 0 := hxm (by simpa only [mem_singleton_iff] using hm)
    simp only [hz, Pi.zero_apply, mul_zero, ite_self]
  · by_cases hp : w x = e
    · have hz : w.grad x = 0 := hxp (by simpa only [mem_singleton_iff] using hp)
      simp only [hz, Pi.zero_apply, mul_zero, ite_self]
    · rw [((PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_calculus e he).2 (w x) hm hp).deriv]
      split_ifs <;> simp only [one_mul, zero_mul]

/-- Signed difference truncation on the actual raw local Sobolev data, at all levels. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.difference_signed_truncation_gradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (ui uj : PParabolic.Space n × ℝ → ℝ) (gi gj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hi : PParabolic.IsWeakSupersolutionWith p U ui gi) (hj : PParabolic.IsWeakSupersolutionWith p U uj gj)
    (M : ℝ) (hbound : ∀ᵐ y ∂volume.restrict U,
      0 ≤ ui y ∧ ui y ≤ M ∧ 0 ≤ uj y ∧ uj y ≤ M)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsCompact (closure Q)) (hQU : closure Q ⊆ U)
    (e : ℝ) (he : 0 < e) :
    (∃ zeta : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ ∞ zeta ∧
      HasCompactSupport zeta ∧ tsupport zeta ⊆ U ∧
      (∀ y, 0 ≤ zeta y) ∧ ∀ y ∈ Q, zeta y = 1) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (ui y-uj y))
      (fun y => if |ui y-uj y| < e then gi y-gj y else 0) := by
  classical
  have _ := hi
  have _ := hj
  have _ := hbound
  have _ := he
  obtain ⟨zeta, hz, hc, hs, h01, h1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hQ hU hQU
  refine ⟨⟨zeta, hz, hc, hs, fun y => (h01 y).1, fun y hy => ?_⟩, ?_⟩
  · exact subset_of_mem_nhdsSet h1 (subset_closure hy)
  · have hv : AEStronglyMeasurable (fun y => ui y-uj y) (volume.restrict U) :=
      hi.1.1.sub hj.1.1
    have hg : AEStronglyMeasurable (fun y => gi y-gj y) (volume.restrict U) :=
      hi.1.2.1.sub hj.1.2.1
    have hmask : NullMeasurableSet {y | |ui y-uj y| < e} (volume.restrict U) := nullMeasurableSet_lt hv.norm.aemeasurable aemeasurable_const
    have hgm : AEStronglyMeasurable
        (fun y => if |ui y-uj y| < e then gi y-gj y else 0) (volume.restrict U) :=
      hg.indicator₀ hmask
    have hf0 : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e 0 = 0 := by
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, min_eq_left he.le, max_eq_right (neg_nonpos.mpr he.le)]
    refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e).continuous.comp_aestronglyMeasurable hv, hgm, ?_⟩
    intro D hD hc a b hab hDU
    have hEi := hi.1.2.2 D hD hc a b hab hDU
    have hEj := hj.1.2.2 D hD hc a b hab hDU
    have hvLp := hEi.value_memLp.sub hEj.value_memLp
    have hgLp := hEi.gradient_memLp.sub hEj.gradient_memLp
    have hmLp : MemLp (fun y => if |ui y-uj y| < e then gi y-gj y else 0)
        p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
      have hmm : AEStronglyMeasurable (fun y => if |ui y-uj y| < e then gi y-gj y else 0)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hgLp.aestronglyMeasurable.indicator₀
        (nullMeasurableSet_lt hvLp.aestronglyMeasurable.norm.aemeasurable aemeasurable_const)
      apply hgLp.norm.mono' hmm
      filter_upwards with y
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
    refine ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.signedTruncation_lipschitz e).comp_memLp hf0 hvLp, hmLp, ?_⟩
    have hbD : Bornology.IsBounded D := hc.isBounded.subset subset_closure
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
    filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hEi.value_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p hEj.value_memLp, PParabolic.Analysis.Internal.ae_memLp_sections p hEi.gradient_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p hEj.gradient_memLp, hEi.weakGradient, hEj.weakGradient]
      with t hvi hvj hgi hgj hwi hwj
    have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -uj (x,t)) (fun x i => -(gj (x,t)) i) := by
      simpa only [smul_eq_mul, neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hwj
    have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p hvi hvj.neg
      (fun i => hgi.eval_piLp i) (fun i => (hgj.eval_piLp i).neg) hwi hneg
    let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
      { toFun := fun x => ui (x,t)-uj (x,t)
        grad := fun x i => (gi (x,t)-gj (x,t)) i
        memLp := hvi.sub hvj
        gradMemLp := fun i => (hgi.sub hgj).eval_piLp i
        hasWeakGradient := by
          simpa only [Pi.neg_apply, sub_eq_add_neg, PiLp.add_apply, PiLp.neg_apply] using hsum }
    have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_weakGradient p D hD hbD w e he
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
    intro i
    filter_upwards with x
    split_ifs <;> rfl
end Wiener.LocalEnergy.Weak

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PrimitiveFubini
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener

/-- The actual zero extension has a nonnegative finite cap even when the
original bound is nonpositive or the original spatial domain is empty. -/
theorem _root_.PParabolic.Comparison.Internal.source_time_extension_range {n : ℕ} (D : Set (PParabolic.Space n)) (b T M : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M) :
    ∀ᵐ y ∂(volume.restrict D).prod volume,
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w y ≤ max 1 M := by
  have hm : ((volume.restrict D).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  have hr : ∀ᵐ y ∂(volume.restrict D).prod (volume : Measure ℝ),
      y ∈ univ ×ˢ Ioo b T → 0 ≤ w y ∧ w y ≤ M :=
    (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)).mp (by rw [hm];exact hb)
  filter_upwards [hr] with y hy
  by_cases hyt : y ∈ univ ×ˢ Ioo b T
  · change 0 ≤ (univ ×ˢ Ioo b T).indicator w y ∧ (univ ×ˢ Ioo b T).indicator w y ≤ max 1 M
    rw [indicator_of_mem hyt]
    exact ⟨(hy hyt).1,(hy hyt).2.trans (le_max_right _ _)⟩
  · change 0 ≤ (univ ×ˢ Ioo b T).indicator w y ∧ (univ ×ˢ Ioo b T).indicator w y ≤ max 1 M
    rw [indicator_of_notMem hyt]
    exact ⟨le_rfl,(zero_le_one.trans (le_max_left _ _))⟩

/-- Source L2 and the original bounded-difference premise supply the full
product primitive and its exact restriction to the valid forward window. -/
theorem _root_.PParabolic.Comparison.Internal.source_steklov_power_primitive {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : MemLp w 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (h ell : ℝ) (hh : 0 < h) (hell : 2 ≤ ell) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b (T-h)) :
    let f := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
    let wh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2
    let qh := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h f
    Integrable (fun y => qh y*(ell*(wh y)^(ell-1))*eta y.2)
      ((volume.restrict D).prod volume) ∧
    Integrable (fun y => (wh y)^ell*deriv eta y.2)
      ((volume.restrict D).prod volume) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
      qh (x,t.val)*(ell*(wh (x,t.val))^(ell-1))*eta t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
      (wh (x,t.val))^ell*deriv eta t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) := by
  dsimp only
  let f := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
  let wh := fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2
  let qh := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h f
  have hf : MemLp f 2 ((volume.restrict D).prod volume) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
  have hi := PParabolic.Comparison.Internal.integral_steklov_power_product D hf (PParabolic.Comparison.Internal.source_time_extension_range D b T M w hb)
    hh hell heta hc hs
  refine ⟨hi.1,hi.2.1,?_⟩
  have htq := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T-h)
    (fun t => ∫ x in D, qh (x,t)*(ell*(wh (x,t))^(ell-1))*eta t)
  have htp := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T-h)
    (fun t => ∫ x in D, (wh (x,t))^ell*deriv eta t)
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D,
      qh (x,t.val)*(ell*(wh (x,t.val))^(ell-1))*eta t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h), (∫ x in D, (wh (x,t.val))^ell*deriv eta t.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h))
  rw [htq,htp]
  have heq : (∫ t in Ioo b (T-h), ∫ x in D, qh (x,t)*(ell*(wh (x,t))^(ell-1))*eta t) =
      ∫ t, ∫ x in D, qh (x,t)*(ell*(wh (x,t))^(ell-1))*eta t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have he : eta t = 0 := image_eq_zero_of_notMem_tsupport (fun hx => ht (hs hx))
    simp only [he,mul_zero,integral_zero]
  have hdeq : (∫ t in Ioo b (T-h), ∫ x in D, (wh (x,t))^ell*deriv eta t) =
      ∫ t, ∫ x in D, (wh (x,t))^ell*deriv eta t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have he : deriv eta t = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx => ht (hs (tsupport_deriv_subset hx)))
    simp only [he,mul_zero,integral_zero]
  change (∫ t in Ioo b (T-h), ∫ x in D, qh (x,t)*(ell*(wh (x,t))^(ell-1))*eta t) =
      -(∫ t in Ioo b (T-h), ∫ x in D, (wh (x,t))^ell*deriv eta t)
  rw [heq,hdeq]
  exact hi.2.2
end Wiener

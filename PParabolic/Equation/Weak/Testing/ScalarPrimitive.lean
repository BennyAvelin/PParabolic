/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Comp

public import PParabolic.Equation.Weak.Testing.Steklov
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! The scalar primitive calculation for actual forward Steklov averages.
Time-dependent weights are retained and need not vanish at the upper endpoint.
All regularized derivative and absolute-continuity facts are produced from the
original locally integrable scalar function. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal
namespace Wiener.LocalEnergy.Weak.Testing

/-- Absolute continuity is preserved by a map Lipschitz on the actual image.
The Lipschitz condition concerns the nonlinearity, not the original time path. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.absolutelyContinuousOnInterval_comp_lipschitzOn
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {J : X → Y} {a b : ℝ} {K : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hJ : LipschitzOnWith K J (f '' uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun t => J (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  obtain ⟨δ, hδ, hd⟩ := hf (ε / ((K : ℝ) + 1)) (div_pos hε hK)
  refine ⟨δ, hδ, ?_⟩
  intro E hE hsmall
  have hdist := hd E hE hsmall
  calc
    _ ≤ (K : ℝ) * ∑ i ∈ Finset.range E.1,
        dist (f (E.2 i).1) (f (E.2 i).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact hJ.dist_le_mul _ ⟨_, (hE.1 i hi).1, rfl⟩
        _ ⟨_, (hE.1 i hi).2, rfl⟩
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hdist.le K.coe_nonneg
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hK)
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Every scalar Steklov average is absolutely continuous on every finite interval. -/
private theorem absolutelyContinuousOnInterval_movingTimeAverage
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {h : ℝ} (hh : 0 < h)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (PParabolic.Analysis.Internal.movingTimeAverage h f) a b := by
  have hi : IntervalIntegrable (fun r => f (r+h) - f r) volume a b := by
    have hshift : IntervalIntegrable (fun r => f (r+h)) volume a b := by
      have hloc : IntervalIntegrable f volume (a+h) (b+h) :=
        intervalIntegrable_iff.mpr
          ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
      simpa only [add_sub_cancel_right] using hloc.comp_add_right h
    exact hshift.sub (intervalIntegrable_iff.mpr
      ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc))
  have hP := (hi.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc : a ∈ uIcc a b)).const_mul h⁻¹
  have hconst : AbsolutelyContinuousOnInterval
      (fun _ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h f a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ =>
      PParabolic.Analysis.Internal.movingTimeAverage h f a)).contDiffOn.absolutelyContinuousOnInterval
  have heq : (fun t => PParabolic.Analysis.Internal.movingTimeAverage h f a +
      h⁻¹ * ∫ r in a..t, (f (r+h) - f r)) = PParabolic.Analysis.Internal.movingTimeAverage h f := by
    funext t
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_sub_eq_integral hf hh a t
    rw [smul_eq_mul] at he
    exact (add_comm _ _).trans (eq_add_of_sub_eq he).symm
  exact heq ▸ hconst.fun_add hP

/-- A C1 nonlinearity of the regularized scalar path is absolutely continuous.
Its local Lipschitz bound is obtained internally on the compact range. -/
private theorem absolutelyContinuousOnInterval_comp_movingTimeAverage
    {f J : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hJ : ContDiff ℝ 1 J) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => J (PParabolic.Analysis.Internal.movingTimeAverage h f t)) a b := by
  have hu := absolutelyContinuousOnInterval_movingTimeAverage hf hh a b
  obtain ⟨R, hR⟩ := hu.exists_bound
  obtain ⟨K, hK⟩ := hJ.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (-R) R) isCompact_Icc
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.absolutelyContinuousOnInterval_comp_lipschitzOn hu
  apply hK.mono
  rintro _ ⟨t, ht, rfl⟩
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hR t ht)

/-- The nonlinear time term is integrable from the original scalar data and the
actual regularization. No primitive identity or regularized derivative is an input. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.intervalIntegrable_steklov_nonlinear_time
    {f J q : ℝ → ℝ} {a b h : ℝ}
    (hf : LocallyIntegrable f volume) (hJ : ContDiff ℝ 1 J) (hh : 0 < h)
    (hq : AbsolutelyContinuousOnInterval q a b) :
    IntervalIntegrable (fun t => (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * q t) volume a b := by
  have hE := Wiener.LocalEnergy.Weak.Testing.absolutelyContinuousOnInterval_comp_movingTimeAverage hf hJ hh a b
  have hder : (fun t => (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t)) =ᵐ[volume]
      fun t => deriv (fun s => J (PParabolic.Analysis.Internal.movingTimeAverage h f s)) t := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage hf hh] with t ht
    have hchain := HasDerivAt.comp t (hJ.differentiable (by decide) _).hasDerivAt ht
    calc
      _ = deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * (h⁻¹ * (f (t+h) - f t)) :=
        mul_comm _ _
      _ = _ := by
        simpa only [Function.comp_def, smul_eq_mul] using hchain.deriv.symm
  apply (hE.intervalIntegrable_deriv.mul_continuousOn hq.continuousOn).congr_ae
  filter_upwards [hder.filter_mono (ae_restrict_le :
    ae (volume.restrict (uIoc a b)) ≤ ae volume)] with t ht
  exact congrArg (fun r => r * q t) ht.symm

/-- The primitive calculation with a genuinely time-dependent weight. It keeps
both endpoint terms and the derivative of the weight. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
    {f J q : ℝ → ℝ} {a b h : ℝ}
    (hf : LocallyIntegrable f volume) (hJ : ContDiff ℝ 1 J) (hh : 0 < h)
    (hq : AbsolutelyContinuousOnInterval q a b) :
    (∫ t in a..b, (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * q t) =
      J (PParabolic.Analysis.Internal.movingTimeAverage h f b) * q b -
      J (PParabolic.Analysis.Internal.movingTimeAverage h f a) * q a -
      ∫ t in a..b, J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv q t := by
  have hE := Wiener.LocalEnergy.Weak.Testing.absolutelyContinuousOnInterval_comp_movingTimeAverage hf hJ hh a b
  have hder : (fun t => (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t)) =ᵐ[volume]
      fun t => deriv (fun s => J (PParabolic.Analysis.Internal.movingTimeAverage h f s)) t := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage hf hh] with t ht
    have hchain := HasDerivAt.comp t (hJ.differentiable (by decide) _).hasDerivAt ht
    calc
      _ = deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * (h⁻¹ * (f (t+h) - f t)) :=
        mul_comm _ _
      _ = _ := by
        simpa only [Function.comp_def, smul_eq_mul] using hchain.deriv.symm
  have heq : (∫ t in a..b, (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * q t) =
      ∫ t in a..b, deriv (fun s => J (PParabolic.Analysis.Internal.movingTimeAverage h f s)) t * q t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with t ht _
    exact congrArg (fun r => r * q t) ht
  rw [heq]
  have hparts := hE.integral_mul_deriv_eq_deriv_mul hq
  linarith only [hparts]

/-- Bottom-only vanishing removes exactly the lower endpoint contribution. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time_of_bottom_zero
    {f J q : ℝ → ℝ} {a b h : ℝ}
    (hf : LocallyIntegrable f volume) (hJ : ContDiff ℝ 1 J) (hh : 0 < h)
    (hq : AbsolutelyContinuousOnInterval q a b) (hqa : q a = 0) :
    (∫ t in a..b, (h⁻¹ * (f (t+h) - f t)) *
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * q t) =
      J (PParabolic.Analysis.Internal.movingTimeAverage h f b) * q b -
      ∫ t in a..b, J (PParabolic.Analysis.Internal.movingTimeAverage h f t) * deriv q t := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hf hJ hh hq, hqa, mul_zero, sub_zero]

end Wiener.LocalEnergy.Weak.Testing

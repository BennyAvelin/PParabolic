/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.Analysis.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Testing

/-- The actual forward regularization has the source power primitive against any compact time weight. -/
private theorem integral_steklov_power_time {f eta : ℝ → ℝ} {a c h ell : ℝ}
    (hf : LocallyIntegrable f volume) (hh : 0 < h) (hell : 2 ≤ ell)
    (heta : ContDiff ℝ ∞ eta) (hs : tsupport eta ⊆ Ioo a c) :
    (∫ t, (h⁻¹*(f (t+h)-f t)) *
      (ell*(PParabolic.Analysis.Internal.movingTimeAverage h f t)^(ell-1)) * eta t) =
      -(∫ t, (PParabolic.Analysis.Internal.movingTimeAverage h f t)^ell * deriv eta t) := by
  have hp : ContDiff ℝ 1 (fun s : ℝ => s^ell) :=
    (contDiff_id : ContDiff ℝ (1 : ℕ) (fun s : ℝ => s)).rpow_const_of_le (by simpa using (show (1 : ℝ) ≤ ell by linarith))
  have hd : deriv (fun s : ℝ => s^ell) = fun s => ell*s^(ell-1) := by
    funext s
    simpa only [one_mul,id_eq] using
      ((hasDerivAt_id s).rpow_const (Or.inr (by linarith : 1 ≤ ell))).deriv
  have hetaAC := (heta.of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
    (a := a) (b := c)
  have hea : eta a = 0 := image_eq_zero_of_notMem_tsupport (fun ha => (hs ha).1.false)
  have hec : eta c = 0 := image_eq_zero_of_notMem_tsupport (fun hc => (hs hc).2.false)
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hf hp hh hetaAC
  simp only [hd,hea,hec,mul_zero,sub_zero,zero_sub] at he
  rw [intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      (h⁻¹*(f (t+h)-f t)) * (ell*(PParabolic.Analysis.Internal.movingTimeAverage h f t)^(ell-1)) * eta t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (subset_tsupport eta
          (Function.mem_support.mpr (right_ne_zero_of_mul ht))))),
    intervalIntegral.integral_eq_integral_of_support_subset (f := fun t =>
      (PParabolic.Analysis.Internal.movingTimeAverage h f t)^ell * deriv eta t) (by
        intro t ht
        exact Ioo_subset_Ioc_self (hs (tsupport_deriv_subset
          (subset_tsupport (deriv eta) (Function.mem_support.mpr (right_ne_zero_of_mul ht))))))] at he
  exact he

/-- Raw product L2 alone supplies the actual power time identity on almost every spatial fiber. -/
theorem _root_.PParabolic.Comparison.Internal.LocalEnergy.Weak.Testing.ae_integral_steklov_power_time {n : ℕ} (D : Set (PParabolic.Space n))
    {f : PParabolic.Space n × ℝ → ℝ} {eta : ℝ → ℝ} {a c h ell : ℝ}
    (hf : MemLp f 2 ((volume.restrict D).prod volume))
    (hh : 0 < h) (hell : 2 ≤ ell) (heta : ContDiff ℝ ∞ eta)
    (hs : tsupport eta ⊆ Ioo a c) :
    ∀ᵐ x ∂volume.restrict D,
      (∫ t, (h⁻¹*(f (x,t+h)-f (x,t))) *
        (ell*(PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t)^(ell-1)) * eta t) =
      -(∫ t, (PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t)^ell * deriv eta t) := by
  filter_upwards [hf.integrable_sq.prod_right_ae,hf.aestronglyMeasurable.prodMk_left] with x hx hxm
  have hx2 : MemLp (fun t => f (x,t)) 2 volume :=
    (memLp_two_iff_integrable_sq hxm).mpr hx
  exact Wiener.LocalEnergy.Weak.Testing.integral_steklov_power_time (hx2.locallyIntegrable (by norm_num)) hh hell heta hs
end Wiener.LocalEnergy.Weak.Testing

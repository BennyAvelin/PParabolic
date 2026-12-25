/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener
 theorem _root_.PParabolic.Comparison.Internal.exists_w10p_comp_c1_open
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (A : ℝ) (hA : ∀ t, |deriv G t| ≤ A) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toFun = (fun x => G (u x)) ∧
      v.grad = (fun x i => deriv G (u x) * u.grad x i) := by
  classical
  let a : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun k =>
    { toFun := u.approx k
      grad := fun x i => fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
      memLp := ((u.approx_smooth k).continuous.memLp_of_hasCompactSupport
        (u.approx_hasCompactSupport k)).restrict D
      gradMemLp := fun i =>
        (((u.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const
          |>.memLp_of_hasCompactSupport ((u.approx_hasCompactSupport k).fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth (u.approx_smooth k)
        (u.approx_hasCompactSupport k) (u.approx_support_subset k) }
  let v : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun k =>
    { toFun := fun x => G (a k x)
      grad := fun x i => deriv G (a k x) * (a k).grad x i
      memLp := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (a k).memLp hG hG0 hA
      gradMemLp := fun i => PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (a k).memLp.aestronglyMeasurable
        ((a k).gradMemLp i) hG hA
      hasWeakGradient := by
        simpa only [Function.comp_def] using PParabolic.Comparison.Internal.Necessity.weakGradient_comp_lipschitz_open D hD p (a k)
          G (Real.toNNReal A) (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA) }
  have hex (k : ℕ) : ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toFun =ᵐ[volume.restrict D] (v k).toFun ∧
      ∀ i, (fun x => w.grad x i) =ᵐ[volume.restrict D] (fun x => (v k).grad x i) := by
    apply PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport p hD
      (u.approx_hasCompactSupport k).isCompact (u.approx_support_subset k) (v k)
    intro x _ hx
    change G (u.approx k x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, hG0]
  choose w hwv hwg using hex
  have hvalue : Tendsto (fun k => eLpNorm (fun x => G (a k x) - G (u x))
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) u.tendsto_approx
      (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht) (fun _ => zero_le)
    intro k
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hG.continuous.comp_aestronglyMeasurable (a k).memLp.aestronglyMeasurable).sub
        (hG.continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable))
    filter_upwards with x
    simpa only [Pi.sub_apply, Real.dist_eq, Real.norm_eq_abs,
      Real.coe_toNNReal _ (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)] using
      (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA).dist_le_mul (a k x) (u x)
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => deriv G (a k x) * (a k).grad x i - deriv G (u x) * u.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
      (fun k => (a k).memLp.aestronglyMeasurable) u.memLp.aestronglyMeasurable (fun k => (a k).gradMemLp i) (u.gradMemLp i)
      u.tendsto_approx (u.tendsto_approx_grad i) hG hA
  apply PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p
    (PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound u.memLp hG hG0 hA)
    (fun i => PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound u.memLp.aestronglyMeasurable (u.gradMemLp i) hG hA) w
  · apply hvalue.congr
    intro k
    exact eLpNorm_congr_ae ((hwv k).symm.sub EventuallyEq.rfl)
  · intro i
    apply (hgradient i).congr
    intro k
    exact eLpNorm_congr_ae ((hwg k i).symm.sub EventuallyEq.rfl)

end Wiener

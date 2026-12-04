/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.GraphContinuity
public import PParabolic.Comparison.DifferenceEnergy.MovingGraph
public import PParabolic.Comparison.DifferenceEnergy.AverageRange
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Literal forward mean of the original zero-extended value. -/
@[expose] def _root_.PParabolic.Comparison.Internal.zeroExtendedAverageValue {n : ℕ} (b T h : ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ := PParabolic.Analysis.Internal.movingTimeAverage h
  (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w (y.1,r)) y.2

/-- Literal forward mean of the original physical gradient. -/
@[expose] def _root_.PParabolic.Comparison.Internal.zeroExtendedAverageGradient {n : ℕ} (b T h : ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Analysis.Internal.movingTimeAverage h (fun r => (univ ×ˢ Ioo b T).indicator g (y.1,r)) y.2

/-- Actual source memberships, zero trace and bounded range produce the genuine moving power test in the complete graph. -/
theorem _root_.PParabolic.Comparison.Internal.exists_moving_power_graph_profile {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] v.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] v.toW1pFunction.grad)
    (h2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧ (∫ x in D, (w (x,t))^2) ≤ C)
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ)
    (heta : Continuous eta) (hc : HasCompactSupport eta) (heta0 : ∀ t, 0 ≤ eta t)
    (h : ℝ) (hh : 0 < h) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b (T-h) → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
        ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => ell*eta t.val*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t.val))^(ell-1)) ∧
        ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => (ell*(ell-1)*eta t.val*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t.val))^(ell-2)) •
            PParabolic.Comparison.Internal.zeroExtendedAverageGradient b T h g (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h), ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).val.2 x) := by
  obtain ⟨Y,hY,_,hYs⟩ := PParabolic.Comparison.Internal.exists_global_mixed_graph_profile p D hD b T w g hw hg htrace h2
  have hr := PParabolic.Comparison.Internal.source_average_range p D b T w hw M hb hh
  obtain ⟨F,hF,hF0,⟨B,hB⟩,heq⟩ := PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension (ell-1) (max 1 M) (by linarith)
  let X := PParabolic.Analysis.Internal.movingTimeAverage h Y
  let V := fun t : ℝ => PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 B hB (X t)
  let W := fun t : ℝ => (ell*eta t) • V t
  have hX : Continuous X := PParabolic.Comparison.Internal.continuous_mixed_graph_average p hD hY hh
  have hV : Continuous V := (PParabolic.Comparison.Internal.continuous_mixedGraphComposition p hD F hF hF0 B hB).comp hX
  have hW : Continuous W := (continuous_const.mul heta).smul hV
  have hcW : HasCompactSupport W := (hc.mul_left (f := fun _ : ℝ => ell)).smul_right
  have hZW : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T-h) => W t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
        ((hW.memLp_of_hasCompactSupport hcW).restrict (Ioo b (T-h)))
  have hsections (t : ℝ) :
      (W t).val.2 =ᵐ[volume.restrict D]
        (fun x => ell*eta t*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t))^(ell-1)) ∧
      (W t).val.1.val.snd =ᵐ[volume.restrict D]
        (fun x => (ell*(ell-1)*eta t*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t))^(ell-2)) •
          PParabolic.Comparison.Internal.zeroExtendedAverageGradient b T h g (x,t)) := by
    have hs := PParabolic.Comparison.Internal.moving_mixed_graph_sections p D hD b T w g hw hg Y hY hYs h t
    have hvF := PParabolic.Comparison.Internal.mixedGraphComposition_value p hD F hF hF0 B hB (X t)
    have hgF := PParabolic.Comparison.Internal.mixedGraphComposition_gradient p hD F hF hF0 B hB (X t)
    constructor
    · filter_upwards [Lp.coeFn_smul (ell*eta t) (V t).val.2,hvF,hs.1,hr.2 t] with x hx hFx hxx hxr
      change ((ell*eta t) • (V t).val.2) x = _
      have hxx' : (X t).val.2 x = PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t) := hxx
      have hxr' : PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t) ∈ Icc 0 (max 1 M) := hxr
      rw [hx,Pi.smul_apply,smul_eq_mul,hFx,hxx',(heq _ hxr').1]
    · filter_upwards [Lp.coeFn_smul (ell*eta t) (V t).val.1.val.snd,hgF,hs.1,hs.2,hr.2 t]
        with x hx hFx hvx hgx hxr
      change ((ell*eta t) • (V t).val.1.val.snd) x = _
      have hvx' : (X t).val.2 x = PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t) := hvx
      have hgx' : (X t).val.1.val.snd x = PParabolic.Comparison.Internal.zeroExtendedAverageGradient b T h g (x,t) := hgx
      have hxr' : PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w (x,t) ∈ Icc 0 (max 1 M) := hxr
      rw [hx,Pi.smul_apply,hFx,hvx',hgx',(heq _ hxr').2,smul_smul]
      rw [show ell-1-1 = ell-2 by ring]
      apply congrArg (fun a : ℝ => a • PParabolic.Comparison.Internal.zeroExtendedAverageGradient b T h g (x,t))
      ring
  refine ⟨fun t => W t.val,hZW,Eventually.of_forall (fun t => hsections t.val),?_⟩
  filter_upwards with t
  filter_upwards [(hsections t.val).1,hr.2 t.val] with x hx hxr
  rw [hx]
  exact mul_nonneg (mul_nonneg (by linarith) (heta0 t.val)) (Real.rpow_nonneg hxr.1 _)
end Wiener

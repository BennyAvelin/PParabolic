/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothCompactApproximation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Sequences
namespace Wiener
end Wiener

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

private noncomputable def bgPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, f y

private theorem bgPrimitive_deriv {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (bgPrimitive f) = f := by
  funext x
  change deriv (fun x => ∫ y in (0 : ℝ)..x, f y) x = f x
  exact Continuous.deriv_integral f hf 0 x

private theorem bgPrimitive_differentiable {f : ℝ → ℝ} (hf : Continuous f) :
    Differentiable ℝ (bgPrimitive f) := by
  intro x
  change DifferentiableAt ℝ (fun x => ∫ y in (0 : ℝ)..x, f y) x
  exact ((Continuous.integral_hasStrictDerivAt (f := f) hf 0 x).hasDerivAt).differentiableAt

private noncomputable def bgEntropySecondDerivative (ε x : ℝ) : ℝ :=
  ε * (1 + max x 0) ^ (-ε - 1)

private noncomputable def bgEntropySlope (ε : ℝ) : ℝ → ℝ :=
  bgPrimitive (bgEntropySecondDerivative ε)

private noncomputable def bgEntropyExtension (ε : ℝ) : ℝ → ℝ :=
  bgPrimitive (bgEntropySlope ε)

theorem _root_.PParabolic.Analysis.Internal.exists_convex_c2_singular_entropy_extension
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℝ → ℝ, ContDiff ℝ 2 J ∧ ConvexOn ℝ univ J ∧
      ∀ s : ℝ, 0 ≤ s →
        J s = ∫ r in (0 : ℝ)..s, (1 - (1 + r) ^ (-ε)) := by
  let r : ℝ → ℝ := Wiener.bgEntropySecondDerivative ε
  let q : ℝ → ℝ := Wiener.bgEntropySlope ε
  let J : ℝ → ℝ := Wiener.bgEntropyExtension ε
  have hrcont : Continuous r := by
    have hb : Continuous (fun x : ℝ => 1 + max x 0) := by
      exact continuous_const.add (continuous_id.max continuous_const)
    have hbne (x : ℝ) : 1 + max x 0 ≠ 0 := by
      have hx := le_max_right x 0
      linarith
    change Continuous (fun x => ε * (1 + max x 0) ^ (-ε - 1))
    exact continuous_const.mul (hb.rpow_const fun x => Or.inl (hbne x))
  have hrnonneg (x : ℝ) : 0 ≤ r x := by
    change 0 ≤ ε * (1 + max x 0) ^ (-ε - 1)
    exact mul_nonneg hε.le (Real.rpow_nonneg (by positivity) _)
  have hreq (x : ℝ) (hx : 0 ≤ x) :
      r x = ε * (1 + x) ^ (-ε - 1) := by
    change ε * (1 + max x 0) ^ (-ε - 1) = _
    rw [max_eq_left hx]
  have hqcont : Continuous q := (Wiener.bgPrimitive_differentiable hrcont).continuous
  have hqdiff : Differentiable ℝ q := Wiener.bgPrimitive_differentiable hrcont
  have hqderiv : deriv q = r := by
    change deriv (Wiener.bgPrimitive r) = r
    exact Wiener.bgPrimitive_deriv hrcont
  have hqC1 : ContDiff ℝ 1 q := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hqdiff, ?_⟩
    simpa only [hqderiv] using hrcont
  have hJdiff : Differentiable ℝ J := by
    change Differentiable ℝ (Wiener.bgPrimitive q)
    exact Wiener.bgPrimitive_differentiable hqcont
  have hJderiv : deriv J = q := by
    change deriv (Wiener.bgPrimitive q) = q
    exact Wiener.bgPrimitive_deriv hqcont
  have hJ2 : ContDiff ℝ 2 J := by
    change ContDiff ℝ (1 + 1) J
    rw [contDiff_succ_iff_deriv]
    refine ⟨hJdiff, ?_, ?_⟩
    · intro h
      simp at h
    · rw [hJderiv]
      exact hqC1
  have hJderiv2 : deriv (deriv J) = r := by
    rw [hJderiv, hqderiv]
  have hJconvex : ConvexOn ℝ univ J := by
    apply convexOn_univ_of_deriv2_nonneg hJdiff
    · simpa only [hJderiv] using hqdiff
    · intro x
      simpa only [Function.iterate_succ_apply', Function.iterate_one,
        Function.iterate_zero_apply, hJderiv2] using
        hrnonneg x
  have hformula (t : ℝ) (ht : 0 ≤ t) :
      q t = 1 - (1 + t) ^ (-ε) := by
    let F : ℝ → ℝ := fun x => 1 - (1 + x) ^ (-ε)
    have hbase : ContDiffOn ℝ 1 (fun x : ℝ => 1 + x) (Icc 0 t) := by
      fun_prop
    have hFpow : ContDiffOn ℝ 1 (fun x : ℝ => (1 + x) ^ (-ε)) (Icc 0 t) := by
      apply hbase.rpow_const_of_ne
      intro x hx
      exact ne_of_gt (by linarith [hx.1])
    have hFcont : ContinuousOn F (Icc 0 t) := by
      dsimp [F]
      exact (contDiffOn_const.sub hFpow).continuousOn
    have hFderiv (x : ℝ) (hx : x ∈ Ioo 0 t) : HasDerivAt F (r x) x := by
      have hx0 : 0 ≤ x := hx.1.le
      have hpos : 0 < 1 + x := by linarith
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa [one_mul] using (hasDerivAt_id x).const_add (1 : ℝ)
      have hpow : HasDerivAt (fun y : ℝ => (1 + y) ^ (-ε))
          ((-ε) * (1 + x) ^ (-ε - 1)) x := by
        convert (Real.hasDerivAt_rpow_const
          (x := 1 + x) (p := -ε) (Or.inl (ne_of_gt hpos))).comp x hlin using 1 <;>
          (first | rfl | ring)
      have hF' : HasDerivAt F (ε * (1 + x) ^ (-ε - 1)) x := by
        convert hpow.neg.const_add (1 : ℝ) using 1 <;>
          (first | rfl | ring)
      simpa only [hreq x hx0] using hF'
    have hint : IntervalIntegrable r volume 0 t := hrcont.intervalIntegrable 0 t
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hFcont hFderiv hint
    change (∫ x in (0 : ℝ)..t, r x) = _
    rw [hFTC]
    simp [F]
  refine ⟨J, hJ2, hJconvex, ?_⟩
  intro s hs
  change Wiener.bgPrimitive q s = _
  unfold Wiener.bgPrimitive
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) s := by
    simpa only [uIcc_of_le hs] using hx
  exact hformula x hx'.1

end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.SmoothGradient
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Genuine cap zero trace for smooth nonnegative ball data by supported approximation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open SobolevTruncation

/-- An actual W10 witness for each supported smooth cap test, with its
classical physical gradient and constant supported approximation sequence. -/
private def capPositiveApproxW10 {n : ℕ} (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (R a : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : ∀ x, 0 ≤ f x)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ PParabolic.euclideanBall (6*R)) :
    PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) p.q := by
  let q := PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a δ f
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_capPositiveApprox e he a hδ hf
  have hqc := PParabolic.Regularity.Internal.LocalEnergy.Singular.hasCompactSupport_capPositiveApprox e a hδ hf0 hfc
  have hqs := PParabolic.Regularity.Internal.LocalEnergy.Singular.tsupport_capPositiveApprox_subset_cap e he R a hδ hf hf0 hfs
  refine
    { toFun := q
      grad := fun x i => fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)
      memLp := (hq.continuous.memLp_of_hasCompactSupport hqc).restrict _
      gradMemLp := fun i => (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hq hqc).eval_piLp i
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth hq hqc hqs
      approx := fun _ => q
      approx_smooth := fun _ => hq
      approx_hasCompactSupport := fun _ => hqc
      approx_support_subset := fun _ => hqs
      tendsto_approx := ?_
      tendsto_approx_grad := ?_ }
  · simpa only [sub_self,eLpNorm_zero'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0))
  · intro i
    simpa only [sub_self,eLpNorm_zero'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0))

/-- For smooth nonnegative compact ball data, the actual outer positive
reflected difference has genuine cap zero trace and its physical masked gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_w10p_smooth_reflected_positivePart {n : ℕ} (p : PParabolic.Exponent)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (R a : ℝ) {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : ∀ x, 0 ≤ f x)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ PParabolic.euclideanBall (6*R)) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) p.q,
      w.toFun = (fun x => max (f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) 0) ∧
      w.grad = (fun x i => if 0 < f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) then
        (PParabolic.FunctionSpaces.smoothSpatialGradient f x-PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))) i
        else 0) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)
  let g : PParabolic.Space n → ℝ := fun x => f x-f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient f x-PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.FunctionSpaces.smoothSpatialGradient f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))
  have hmp := PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a
  have hfm : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hgm : MemLp g p.q μ := (hfm.sub (hfm.comp_measurePreserving hmp)).restrict _
  have hgrad : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient f) p.q volume := by
    simpa only [Measure.restrict_univ] using PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := Set.univ) hf hfc
  have hGm : MemLp G p.q μ :=
    (hgrad.sub ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hgrad.comp_measurePreserving hmp))).restrict _
  have hum : MemLp (fun x => max (g x) 0) p.q μ := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,sub_zero,neg_zero,max_self] using PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart hgm 0
  have hDm (i : Fin n) : MemLp (fun x => if 0 < g x then G x i else 0) p.q μ :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hgm.aestronglyMeasurable (hGm.eval_piLp i) 0
  let δ : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ws : ℕ → PParabolic.FunctionSpaces.W10pFunction (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) p.q :=
    fun k => Wiener.LocalEnergy.Singular.capPositiveApproxW10 p e he R a (hδ k) hf hf0 hfc hfs
  have hwm (k : ℕ) : MemLp (ws k).toFun p.q μ := (ws k).memLp
  have hvalue : Tendsto (fun k => eLpNorm
      (fun x => (ws k).toFun x-max (g x) 0) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (hwm k).aestronglyMeasurable) hum hgm
    · intro k
      filter_upwards [ae_restrict_mem (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a).measurableSet] with x hx
      change ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a (δ k) f x‖ ≤ ‖g x‖
      rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox,if_pos (show a < inner ℝ (PParabolic.HilbertVec.ofVec x) e from hx.2)]
      simpa only [g,Real.norm_eq_abs,sub_zero] using PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_le 0 (δ k) (g x)
    · filter_upwards [ae_restrict_mem (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a).measurableSet] with x hx
      have heq : (fun k => (ws k).toFun x) = (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (δ k) (g x)) := by
        funext k
        change PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox e a (δ k) f x = _
        rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.capPositiveApprox,if_pos (show a < inner ℝ (PParabolic.HilbertVec.ofVec x) e from hx.2),PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox]
        simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox,intervalIntegral.integral_same,sub_zero,g]
      rw [heq]
      simpa only [δ,PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,sub_zero,neg_zero,max_self] using PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox 0 (g x)
  have hder (k : ℕ) {x : PParabolic.Space n} (hx : x ∈ PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) (i : Fin n) :
      (ws k).grad x i = PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (g x) * G x i := by
    exact congrArg (fun v : PParabolic.HilbertVec n => v i)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_capPositiveApprox e he a (δ k) hf hx.2)
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => (ws k).grad x i-(if 0 < g x then G x i else 0)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => ((ws k).gradMemLp i).aestronglyMeasurable) (hDm i) (hGm.eval_piLp i)
    · intro k
      filter_upwards [ae_restrict_mem (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a).measurableSet] with x hx
      rw [hder k hx i,norm_mul,Real.norm_eq_abs,abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one _ _ _) (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a).measurableSet] with x hx
      have ht := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := 0) hδ hδlim (g x)).mul_const (G x i)
      have heq : (fun k => (ws k).grad x i) = (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (δ k) (g x) * G x i) :=
        funext (fun k => hder k hx i)
      rw [heq]
      by_cases h : 0 < g x <;> simpa only [h,ite_true,ite_false,one_mul,zero_mul] using ht
  exact PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p hum hDm ws hvalue hgradient

end Wiener.LocalEnergy.Singular

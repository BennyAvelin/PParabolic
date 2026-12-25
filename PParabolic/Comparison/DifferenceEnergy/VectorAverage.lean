/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Membership
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- The literal Banach-valued average is jointly measurable, through the
public scalar shear theorem and the finite physical coordinate carrier. -/
private theorem vector_average_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {n : ℕ} {f : α × ℝ → PParabolic.HilbertVec n}
    (hf : AEStronglyMeasurable f (μ.prod volume)) (h : ℝ) :
    AEStronglyMeasurable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2)
      (μ.prod volume) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  have hm (i : Fin n) : AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => f (z.1.1,z.1.2+z.2) i) ((μ.prod volume).prod ν) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShift_aestronglyMeasurable μ ν _
      ((PiLp.proj 2 (fun _ : Fin n => ℝ) i : PParabolic.HilbertVec n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf)
  have hpi : AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => fun i : Fin n => f (z.1.1,z.1.2+z.2) i)
      ((μ.prod volume).prod ν) := (AEMeasurable.of_eval (fun i => (hm i).aemeasurable)).aestronglyMeasurable
  have hv : AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => f (z.1.1,z.1.2+z.2)) ((μ.prod volume).prod ν) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp_aestronglyMeasurable hpi
  exact hv.integral_prod_right'.const_smul h⁻¹

/-- Actual physical vector averaging preserves product Lp, by domination with
the public scalar average of the norm, on arbitrary spatial measure. -/
theorem _root_.PParabolic.Comparison.Internal.memLp_vector_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {n : ℕ}
    {f : α × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume))
    {h : ℝ} (hh : 0 < h) :
    MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2) p.q (μ.prod volume) := by
  have hn := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μ p hf.norm hh
  apply hn.mono' (Wiener.vector_average_aestronglyMeasurable μ hf.aestronglyMeasurable h)
  exact Eventually.of_forall fun y => by
    dsimp [PParabolic.Analysis.Internal.movingTimeAverage]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hh.le)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hh.le)
end Wiener

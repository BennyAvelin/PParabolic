/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerLimit
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener

/-- The actual moving source power primitive converges from original product
L2 and boundedness. No primitive limit is supplied. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_source_power_primitive {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : MemLp w 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ) (heta : ContDiff ℝ ∞ eta)
    (hc : HasCompactSupport eta) {s : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (hst : Tendsto s atTop (𝓝 0)) :
    let f := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
    Tendsto (fun k => ∫ y,
      (PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => f (y.1,r)) y.2)^ell*deriv eta y.2
        ∂(volume.restrict D).prod volume) atTop
      (𝓝 (∫ y, (w y)^ell*deriv eta y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) := by
  dsimp only
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let f := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T w
  have hf : MemLp f 2 μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp w hw
  have hfb : ∀ᵐ y ∂μ, 0 ≤ f y ∧ f y ≤ max 1 M := PParabolic.Comparison.Internal.source_time_extension_range D b T M w hb
  have hav (k : ℕ) : MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => f (y.1,r)) y.2) 2 μ :=
    PParabolic.Comparison.Internal.memLp_two_raw_average _ hf (hs k)
  have hbav (k : ℕ) : ∀ᵐ y ∂μ,
      0 ≤ PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => f (y.1,r)) y.2 ∧
      PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => f (y.1,r)) y.2 ≤ max 1 M :=
    PParabolic.Comparison.Internal.ae_product_range_of_sections _ _ (hav k).aestronglyMeasurable (Eventually.of_forall
      (PParabolic.Comparison.Internal.raw_moving_average_range (volume.restrict D) f hf.aestronglyMeasurable (max 1 M) hfb (hs k)))
  have hd : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have ht := PParabolic.Comparison.Internal.tendsto_integral_bounded_power μ hav hf hell hbav hfb
    (hd.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun y => hB (mem_range_self y.2))
    (PParabolic.Comparison.Internal.tendsto_source_raw_average_L2 D b T w hw hs hst)
  have heq : (∫ y, (f y)^ell*deriv eta y.2 ∂μ) =
      ∫ y, (w y)^ell*deriv eta y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    have hind : (fun y => (f y)^ell*deriv eta y.2) =
        (univ ×ˢ Ioo b T).indicator (fun y => (w y)^ell*deriv eta y.2) := by
      funext y
      by_cases hy : y ∈ univ ×ˢ Ioo b T
      · dsimp [f,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
        rw [indicator_of_mem hy,indicator_of_mem hy]
      · dsimp [f,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
        rw [indicator_of_notMem hy,indicator_of_notMem hy,
          Real.zero_rpow (by linarith : ell ≠ 0),zero_mul]
    rw [hind,integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
    have hm : μ.restrict (univ ×ˢ Ioo b T) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      dsimp [μ]
      rw [← Measure.prod_restrict,Measure.restrict_univ]
      rfl
    rw [hm]
  simp only [Function.comp_def] at ht
  rwa [heq] at ht
end Wiener

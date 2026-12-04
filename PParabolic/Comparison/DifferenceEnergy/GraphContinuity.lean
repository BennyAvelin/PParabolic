/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.GraphComposition
public import PParabolic.Comparison.DifferenceEnergy.LpComposition
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Global C1 composition is continuous in the genuine zero-trace/L2 graph norm on any open D. -/
theorem _root_.PParabolic.Comparison.Internal.continuous_mixedGraphComposition {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) :
    Continuous (PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 A hA) := by
  have hv : Continuous (fun z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD => z.val.1.val.fst) :=
    (WithLp.continuous_fst p.q _ _).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hg : Continuous (fun z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD => z.val.1.val.snd) :=
    (WithLp.continuous_snd p.q _ _).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have h2 : Continuous (fun z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hcv : Continuous (fun z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD =>
      (PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 A hA z).val.1.val.fst) :=
    (PParabolic.Comparison.Internal.continuous_scalar_composition_class (volume.restrict D) p.q F hF hF0 A hA).comp hv
  have hcg : Continuous (fun z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD =>
      (PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 A hA z).val.1.val.snd) :=
    (PParabolic.Comparison.Internal.continuous_derivative_multiplier_class (X := PParabolic.HilbertVec n) (volume.restrict D) p F hF A hA).comp
      (hv.prodMk hg)
  have hc2 : Continuous (fun z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD =>
      (PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 A hA z).val.2) :=
    (PParabolic.Comparison.Internal.continuous_scalar_composition_class (volume.restrict D) 2 F hF hF0 A hA).comp h2
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_induced_rng.mpr
    exact ((WithLp.homeomorphProd p.q _ _).symm.continuous).comp (hcv.prodMk hcg)
  · exact hc2
end Wiener

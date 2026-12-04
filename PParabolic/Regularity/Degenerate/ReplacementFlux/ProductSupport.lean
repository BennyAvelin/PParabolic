/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.SupportIntegral
public import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- The ambient product measure restricted to a spatial region is exactly
the regional product measure. This identifies the actual cutoff integrals. -/
private theorem spaceTimeMeasure_restrict_spatial {n : ℕ} (D B : Set (PParabolic.Space n))
    (hB : MeasurableSet B) (hBD : B ⊆ D) (b T : ℝ) :
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict (B ×ˢ univ) = PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T := by
  change ((volume.restrict D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).restrict (B ×ˢ univ) =
    (volume.restrict B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict hB,
    inter_eq_left.mpr hBD]

/-- A spatially supported multiplier transfers a regional product moment
using only the stated regional integrability hypothesis. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integral_supported_product_bound {n : ℕ} (D B : Set (PParabolic.Space n))
    (hB : MeasurableSet B) (hBD : B ⊆ D) (b T : ℝ)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (w : PParabolic.Space n → ℝ) (K : ℝ)
    (hi : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T))
    (hw : AEStronglyMeasurable (fun y => w y.1*f y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hn : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hb : ∀ x, 0 ≤ w x ∧ w x ≤ K) (hz : ∀ x ∉ B, w x = 0) :
    Integrable (fun y => w y.1*f y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∫ y, w y.1*f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ K*(∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
  have hi' : Integrable f ((PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict (B ×ˢ univ)) := by
    rwa [Wiener.Necessity.spaceTimeMeasure_restrict_spatial D B hB hBD]
  have hK : 0 ≤ K := (hb 0).1.trans (hb 0).2
  have H := PParabolic.Regularity.Internal.Necessity.integrable_weighted_of_supported_bound (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (B ×ˢ univ)
    (hB.prod MeasurableSet.univ) f (fun y => w y.1) K hK hi' hw hn (fun y => hb y.1)
    (fun y hy => hz y.1 (by simpa only [mem_prod,mem_univ,and_true] using hy))
  simpa only [Wiener.Necessity.spaceTimeMeasure_restrict_spatial D B hB hBD] using H
end Wiener.Necessity

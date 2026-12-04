/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Adapters
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


/-! Joint raw-measure adapters to the repository's actual interior time carrier. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak
open Evolution

/-- Literal inclusion of the actual-time cylinder into real space-time. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime {n : ℕ} {b T : ℝ} (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.Space n × ℝ :=
  (y.1, y.2.val)

/-- The cylinder inclusion is a measurable embedding. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime {n : ℕ} (b T : ℝ) :
    MeasurableEmbedding (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := T)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioo)

/-- The subtype-time product measure pushes forward to the original raw cylinder. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    Measure.map (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (b := b) (T := T)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  change Measure.map (Prod.map id (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ))
    ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe,
    Measure.map_id, PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure]
  rfl

/-- Joint Lq membership transports exactly between raw and subtype-time data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} {f : PParabolic.Space n × ℝ → E} :
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ↔
      MemLp f q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).memLp_map_measure_iff.symm

/-- Joint AE representative statements transport exactly to subtype-time data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {P : PParabolic.Space n × ℝ → Prop} :
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, P (y.1,y.2.val)) ↔
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, P y := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).ae_map_iff.symm

/-- Literal integral preservation, including for Bochner vector-valued pairings. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : PParabolic.Space n × ℝ → E) :
    (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
  exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).integral_map f).symm

end Wiener.LocalEnergy.Weak

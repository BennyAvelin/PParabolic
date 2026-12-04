/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction
namespace Wiener.Evolution.IsCaratheodoryReaction
end Wiener.Evolution.IsCaratheodoryReaction


/-! First-assertion superposition on the original source cylinder.
The reaction, real bound, spatial-first measure, and raw scalar fields are
unchanged. Boundedness of the Euclidean domain supplies finite measure.
No time-cell averaging, evolution existence, or compactness is asserted. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Evolution

/-- Completed sections and AE scalar continuity suffice for actual graph composition. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction.comp_aestronglyMeasurable
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} (hg : PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction D b T g)
    {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hz : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    AEStronglyMeasurable (fun y => g y.1 y.2 (z y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
  PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hg.aestronglyMeasurable_section hg.2 hz

/-- All finite moments of the actual bounded source reaction, also including L∞. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (hD : Bornology.IsBounded D)
    {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hz : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (q : ℝ≥0∞) : MemLp (fun y => g y.1 y.2 (z y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  exact PParabolic.Analysis.Internal.memLp_superposition hg.1.aestronglyMeasurable_section hg.1.2
    (hg.2.mono fun _ hy => hy.1) hz q

/-- In-measure composition for the original reaction on a bounded cylinder. -/
private theorem IsCaratheodoryReaction.tendstoInMeasure_comp
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} (hg : PParabolic.Equation.Internal.Evolution.IsCaratheodoryReaction D b T g)
    (hD : Bornology.IsBounded D)
    {zj : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hz : TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) zj atTop z) :
    TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (fun j y => g y.1 y.2 (zj j y))
      atTop (fun y => g y.1 y.2 (z y)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  exact PParabolic.Analysis.Internal.tendstoInMeasure_superposition hg.aestronglyMeasurable_section hg.2 hzj hz

/-- The source first assertion with arbitrary original g and real M and every
real q ≥ 1. Antitonicity is bundled in the source data but unused analytically. -/
private theorem IsBoundedNonincreasingReaction.tendsto_eLpNorm_comp
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (hD : Bornology.IsBounded D)
    {zj : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hzm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hz : TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) zj atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm (fun y => g y.1 y.2 (zj j y) - g y.1 y.2 (z y))
      (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  exact PParabolic.Analysis.Internal.tendsto_eLpNorm_superposition hg.1.aestronglyMeasurable_section hg.1.2
    (hg.2.mono fun _ hy => hy.1) hzj hzm hz hq

end Wiener.Evolution

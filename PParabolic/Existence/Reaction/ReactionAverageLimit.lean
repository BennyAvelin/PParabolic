/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Equation.Evolution.ReactionSuperposition
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsBoundedNonincreasingReaction
end Wiener.Evolution.IsBoundedNonincreasingReaction


/-! Convergence of averaged superposition for the original bundled reaction
and spatial-first cylinder measure. -/

public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

/-- Exact agreement with the original cell reaction and the original uniform
index. The raw state is evaluated at the outer time. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.frozenTimeAverage_eq_cellReaction
    {n : ℕ} {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (x : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN g z x =
      PParabolic.Equation.Internal.Evolution.cellReaction (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).succ) g x.1 (z x) := by
  rw [PParabolic.Equation.Internal.Evolution.frozenTimeAverage, PParabolic.Equation.Internal.Evolution.cellReaction, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub, div_eq_inv_mul]

/-- Assuming a bounded nonincreasing reaction (`hg`), a bounded domain (`hD`),
and a measurable state (`hz`), the original-reaction averages belong to every
Lp space. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.frozenTimeAverage_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (hD : Bornology.IsBounded D)
    (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hz : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (q : ℝ≥0∞) : MemLp (PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN g z) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  exact PParabolic.Equation.Internal.Evolution.memLp_frozenTimeAverage (PParabolic.FunctionSpaces.spatialMeasure D) hbt hN g M
    hg.1.aestronglyMeasurable_section ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hg := hg)).mono fun _ hx => ⟨hx.1, hx.2.1⟩) hz q

/-- Assuming a bounded nonincreasing reaction (`hg`), a bounded domain (`hD`),
measurable state sequences, and convergence in measure (`hz`), the original
cell averages converge in Lq to the reaction evaluated at the limiting state.
The uniform cell counts are `N=j+1`. -/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.tendsto_eLpNorm_frozenTimeAverage
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) (hD : Bornology.IsBounded D)
    (hbt : b < T) {zj : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hzm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hz : TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) zj atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm (fun x => PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g (zj j) x -
      g x.1 x.2 (z x)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  exact PParabolic.Equation.Internal.tendsto_eLpNorm_frozenTimeAverage_sub (PParabolic.FunctionSpaces.spatialMeasure D) hbt g M
    hg.1.aestronglyMeasurable_section ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hg := hg)).mono fun _ hx => ⟨hx.1, hx.2.1⟩)
    hzj hzm hz hq

end Wiener.Evolution

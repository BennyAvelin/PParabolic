/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellMinimizingSequence
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
open Wiener.Replacement

public section
namespace Wiener.Replacement

theorem _root_.PParabolic.Existence.Internal.Replacement.source_cell_objective_energy_limit
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : Tendsto z atTop (𝓝 Z))
    (hmin : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
        hn p ho hb hp (t.val-s.val) q f a (z j)) atTop
      (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
        hn p ho hb hp (t.val-s.val) q f a)))))  :
  (
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a u v : PParabolic.HilbertVec n),
      |‖a+u‖^p.val - ‖a+v‖^p.val| ≤
        C*(‖a‖^(p.val-1)+‖u‖^(p.val-1)+‖v‖^(p.val-1))*‖u-v‖) ∧ (
    Tendsto (fun j => ∫ y, ‖a y+(z j).gradientLp y.1‖^p.val
      ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) atTop
      (𝓝 (∫ y, ‖a y+Z.gradientLp y.1‖^p.val
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))) ∧
    PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
      (t.val-s.val) q f a Z = sInf (Set.range
        (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val-s.val) q f a))) := by
  exact ⟨PParabolic.Existence.Internal.Replacement.shifted_power_difference_bound p,
    PParabolic.Existence.Internal.Replacement.normalized_cell_power_energy_limit n hn p hp D ho hb b T s t hst q f a z Z hz hmin⟩

end Wiener.Replacement

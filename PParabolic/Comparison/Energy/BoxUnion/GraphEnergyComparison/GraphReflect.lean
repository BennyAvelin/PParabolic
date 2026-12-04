/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.SuperExtension
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.reflectGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.reflectGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
/-- Reversing both dual terms changes a graph supersolution sign to a subsolution sign. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_reflect {a b : ℝ}
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (q : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hsuper : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (-e t) (v t)+(-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0 := by
  intro v hv hpos
  have h := hsuper v hv hpos
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (-e t) (v t)+(-q) (v t)) =
      (fun t => -(e t (v t)+q (v t))) := by
    funext t
    simp only [neg_apply,neg_add]
  rw [heq,integral_neg]
  exact neg_nonpos.mpr h
end
end Wiener.Resolutivity.Dirichlet
end

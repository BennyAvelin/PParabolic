/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! The source energy-solution data for one smooth lift. -/

@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

-- Elaborate the generated SizeOf instance separately from the structure.
set_option genSizeOf false in
/-- The source energy-solution data for one smooth lift: its zero-trace
correction, continuous L² path, time derivative, actual weak equation, and
zero initial correction. -/
structure _root_.PParabolic.BoxUnionEnergySolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) where
  correction : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD
  path : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H)
  derivative : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD)
  correctionMemLp : MemLp correction p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
  derivativeMemLp : MemLp derivative p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
  pathRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (correction t) = path.interior t
  pathDerivative : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD path derivative
  weakEquation : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F correction derivative
  initialZero : path (⟨a, le_rfl, le_add_of_nonneg_right hH.le⟩ :
    PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H)) = 0


deriving instance SizeOf for PParabolic.BoxUnionEnergySolution

end Wiener.Resolutivity.Dirichlet

end

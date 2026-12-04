/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_energy_solution_unique {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a H : ℝ) (hH : 0 < H) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (R : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∀ R' : PParabolic.BoxUnionEnergySolution p hD hDb hH F,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), R'.path t = R.path t := by
  intro R' t
  have hab : a < a + H := by linarith
  have huniq := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lifted_correction_unique hn p hD hDb hab F
    R'.correction R.correction R'.derivative R.derivative R'.path R.path
    R'.correctionMemLp R.correctionMemLp R'.derivativeMemLp R.derivativeMemLp
    R'.pathRep R.pathRep R'.pathDerivative R.pathDerivative
    R'.weakEquation R.weakEquation R'.initialZero R.initialZero
  exact (huniq.2.2.2.2.2.2.1 t).2

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_energy_solution_compose {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a H : ℝ) (hH : 0 < H) (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (w : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)] (fun t => W.interior t))
    (hderiv : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W d)
    (heq : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w d)
    (hinit : W (PParabolic.FunctionSpaces.Evolution.initialTime (show a < a + H by linarith)) = 0) :
    ∃ R : PParabolic.BoxUnionEnergySolution p hD hDb hH F,
      ∀ R' : PParabolic.BoxUnionEnergySolution p hD hDb hH F,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), R'.path t = R.path t := by
  let R : PParabolic.BoxUnionEnergySolution p hD hDb hH F := ⟨w, W, d, hw, hd, hrep, hderiv, heq, hinit⟩
  exact ⟨R, Wiener.Resolutivity.Dirichlet.dd12_energy_solution_unique hn p hD hDb a H hH F R⟩

end Wiener.Resolutivity.Dirichlet
end

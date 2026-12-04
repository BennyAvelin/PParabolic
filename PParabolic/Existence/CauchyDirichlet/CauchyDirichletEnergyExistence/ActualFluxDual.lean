/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxOperator
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyScalar
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Minty perturbations for the actual shifted source operator. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualDualGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualDualHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

/-- The source shifted flux paired with every source time graph test. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  fun u => (((ContinuousLinearMap.apply ℝ ℝ).flip).lpPairing
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q p.q) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F u)

/-- The source nonlinear operator is continuous in the full dual norm. -/
private theorem dd12ActualFluxTimeDual_continuous {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F) := by
  exact (((ContinuousLinearMap.apply ℝ ℝ).flip).lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    p.dual.q p.q).continuous.comp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator_continuous hn p hD hDb hab F)

/-- The full positive perturbation limit and the Minty flux identification,
for the fixed source lift and source time-space carrier. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_flux_perturbation_identification {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (flux : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hvar : ∀ v, 0 ≤ (flux - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F v) (u - v)) :
    (∀ z, Tendsto (fun t : ℝ => (flux - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F
      (u - t • z)) z) (𝓝[>] (0 : ℝ))
      (𝓝 ((flux - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F u) z))) ∧
    flux = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F u := by
  have hc := Wiener.Resolutivity.Dirichlet.dd12ActualFluxTimeDual_continuous hn p hD hDb hab F
  exact ⟨fun z => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_perturbation_tendsto _ hc u flux z,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_variational_identification _ hc u flux hvar⟩
end Wiener.Resolutivity.Dirichlet
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Identity of the weak-limit Euler flux with the actual shifted source flux. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Assuming `hg` identifies the gradient profile with the lift gradient, the source flux equals the shifted Euler operator at every time. -/
private theorem dd12_weak_source_flux_at {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v =
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v := by
  ext z
  exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source hn p hD hDb F t _ (hg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v z).symm
/-- Assuming `hg`, the weak-limit source flux profile equals the averaged shifted flux on each Euler cell. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_source_flux_profile_eq {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)
    (N : ℕ) (w : Fin (N + 2) → PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab N g w =
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N) (fun t =>
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => w k.succ) t)) := by
  have hf : (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => w k.succ) t)) =
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => w k.succ) t)) := by
    funext t
    exact Wiener.Resolutivity.Dirichlet.dd12_weak_source_flux_at hn p hD hDb F g hg t _
  exact congrArg (fun f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) =>
    @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) f) hf
end Wiener.Resolutivity.Dirichlet
end

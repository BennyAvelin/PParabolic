/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeProfileBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLpRepresentative
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointSlopeBridge
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The fixed weak-limit slope class has the literal source profile. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Identify the weak-limit slope class with the actual Euler slope. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_slope_class_eq {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (N : ℕ) (w : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (dN : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hdN : (fun t => dN t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab N w) :
    ∃ hdn : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k =>
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      hdn.toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k =>
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc)))) = dN := by
  have he := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_source_slope_eq p hD hab N w).trans (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_eq p hD hab N w)
  have hh := hdN.trans (Filter.Eventually.of_forall (fun t => congrFun he t))
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_lp_rep (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ dN _ hh
end Wiener.Resolutivity.Dirichlet
end

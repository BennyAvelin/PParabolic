/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeProfileBridge
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The endpoint slope class is the weak-limit slope class. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The endpoint affine-slope class is the original weak Euler slope class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_class_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b) (N : ℕ)
    (w : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (dN : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hdN : (fun t => dN t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab N w) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos N) w = dN := by
  apply Lp.ext
  have hrep : (fun t => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos N) w) t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (Nat.succ_pos N) w := by
    exact (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos N)
      (fun k => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • (w k.succ - w k.castSucc)))) p.dual.q).coeFn_toLp
  have heq := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_source_slope_eq p hD hab N w
  have he : PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab N w =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (Nat.succ_pos N) w :=
    Filter.Eventually.of_forall (fun t => congrFun heq t)
  exact hrep.trans (he.symm.trans hdN.symm)
end Wiener.Resolutivity.Dirichlet
end

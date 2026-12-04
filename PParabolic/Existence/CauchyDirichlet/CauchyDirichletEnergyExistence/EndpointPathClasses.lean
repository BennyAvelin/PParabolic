/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Endpoint path classes agree with the given Euler path classes. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The endpoint step class is the actual step-profile class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_step_class_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b) (N : ℕ)
    (w : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (z : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hz : z = (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos N) (fun k => w k.succ) p.q).toLp
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos N) (fun k => w k.succ))) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos N) w = z := hz.symm
/-- The endpoint affine class is the actual affine-profile class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_affine_class_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b) (N : ℕ)
    (w : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (z : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hz : z = (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos N) w p.q).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos N) w (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos N) w = z := hz.symm
end Wiener.Resolutivity.Dirichlet
end

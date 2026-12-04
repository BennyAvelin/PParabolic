/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerBarDualIntegrability
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
open MeasureTheory
open scoped Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.time_integral_norm {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (p : PParabolic.Exponent) (G : Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ‖(G : ℝ → E) t.val‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = ‖G‖ ^ p.val := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun x : ℝ => ‖(G : ℝ → E) x‖ ^ p.val)]
  exact (PParabolic.Analysis.Internal.lp_norm_rpow_integral p G).symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQ_point {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) (t : ℝ) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t = ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) :
        ℝ → StrongDual ℝ d.V) t‖ := by
  rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerQ_integral_identity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)‖ ^ p.conjugate := by
  let G := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)
  have h := PParabolic.Existence.Internal.Existence.Rothe.time_integral_norm d.T p.dual G
  have heq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖(G : ℝ → StrongDual ℝ d.V) t.val‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t =>
      congrArg (fun x : ℝ => x ^ p.conjugate) (PParabolic.Existence.Internal.Existence.Rothe.eulerQ_point d t.val))
  exact heq.trans h

end Wiener.Existence.Rothe
end

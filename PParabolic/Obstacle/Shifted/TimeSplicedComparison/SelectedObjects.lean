/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c21_selected_state_eq_limit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : r.selected.base.objects.w = r.lim.u := by
  have hw : r.selected.base.objects.w = r.selected.base.c11Limits.u :=
    congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w) r.selected.base.objects_are_c11_limits
  exact hw.trans (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d => l.u) r.selected.base_c11Limits)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    r.selected.base.objects.U t = r.ULimit t.val := r.selected.base_path t

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : r.maps.G r.selected.base.objects.w = r.maps.G r.lim.u :=
  congrArg r.maps.G (Wiener.Resolutivity.Obstacle.c21_selected_state_eq_limit d r)

end Wiener.Resolutivity.Obstacle
end

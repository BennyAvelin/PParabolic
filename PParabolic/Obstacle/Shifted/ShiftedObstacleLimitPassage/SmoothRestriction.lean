/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private theorem c29_const_background_pair {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (W : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (hW : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    ((W b.coefficient).U,(W b.coefficient).G (W b.coefficient).u) =
      ((smooth b).U,(smooth b).G (smooth b).u) := by
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d b.coefficient := ⟨fun _ => b,tendsto_const_nhds⟩
  have h := (hW b.coefficient).2.2.1 seq
  have hU : (smooth b).U = (W b.coefficient).U := by
    apply ContinuousMap.ext
    intro t
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hn
    have hp : 0 < ‖(smooth b).U t-(W b.coefficient).U t‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    obtain ⟨k,hk⟩ := (h.1 _ hp).exists
    exact (lt_irrefl ‖(smooth b).U t-(W b.coefficient).U t‖) (hk t)
  have hG : (smooth b).G (smooth b).u = (W b.coefficient).G (W b.coefficient).u :=
    tendsto_nhds_unique tendsto_const_nhds h.2
  exact Prod.ext hU.symm hG.symm

/-- Assuming `pin` identifies each smooth-background limit with its regularized
solutions and `hC26` supplies the approximation-independent limits, there is a
family of limits that agrees with the given smooth family for every background
coefficient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_c26_with_smooth_restriction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (hC26 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin) :
    ∃ W : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26PhysicalFamily d smooth W ∧
      ∀ b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d,
        ((W b.coefficient).U,(W b.coefficient).G (W b.coefficient).u) =
          ((smooth b).U,(smooth b).G (smooth b).u) := by
  rcases hC26 with ⟨W,hW⟩
  exact ⟨W,hW,Wiener.Resolutivity.Obstacle.c29_const_background_pair d smooth W hW⟩
end Wiener.Resolutivity.Obstacle
end

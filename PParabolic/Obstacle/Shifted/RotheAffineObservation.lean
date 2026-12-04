/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RothePairObservation
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

/-- Scalar observations of graph-affine paths represent their Hilbert affine paths. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_affine_observation_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (p : PParabolic.Exponent) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (knots : Fin (N + 1) → V) (v : V) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation J p T v (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp p hT hN knots) : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hT hN (fun k => J (knots k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v)) := by
  have ha := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation_ae J p T v (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp p hT hN knots)
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp_inclusion J p hT hN knots
  filter_upwards [ha, hb] with t ha' hb'
  rw [ha', hb']
end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

namespace Wiener.Resolutivity.Obstacle

open MeasureTheory

noncomputable section

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7MintyActualGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7MintyActualGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7MintyActualDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7MintyActualDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- The Nemytskii map agrees with the source operator at almost every common
good time. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C7RotheMintySourceActual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (B : d.X → d.XStar) where
  source : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      (B v).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (v.1 t)

/-- Assuming `h` identifies `B` with the source operator at common good times,
the pairing is integrable and equals the displayed flux and penalty integral
for almost every time. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7RotheMintySourceActual_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (B : d.X → d.XStar)
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C7RotheMintySourceActual d epsilon he B) (v w : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (v.1 t) (w.1 t) t)
          (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
        (B v).1 t (w.1 t) =
          ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (v.1 t) (w.1 t) t x
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  filter_upwards [h.source v, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t hs ht
  have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t ht (v.1 t) (w.1 t)
  refine ⟨hp.1, ?_⟩
  exact (congrArg (fun F : StrongDual ℝ d.V => F (w.1 t)) (hs ht)).trans hp.2

end
end Wiener.Resolutivity.Obstacle

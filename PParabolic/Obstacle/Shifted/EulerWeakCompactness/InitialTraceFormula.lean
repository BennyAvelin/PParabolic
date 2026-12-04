/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped Topology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_initial_formula
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ} (hT : 0 < T)
    (J : V →L[ℝ] H) (A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H))
    (g gRaw : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V)
    (hzero : A (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0)
    (hraw : ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (v : V),
      inner ℝ (A t) (J v) - inner ℝ (A (PParabolic.FunctionSpaces.Evolution.initialTime hT)) (J v) =
        ∫ τ, gRaw τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)
    (hae : g =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] gRaw) :
    ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (v : V),
      inner ℝ (A t) (J v) =
        ∫ τ, g τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
  intro t v
  have h0 : inner ℝ (A (PParabolic.FunctionSpaces.Evolution.initialTime hT)) (J v) = 0 := by
    rw [hzero]
    exact inner_zero_left _
  have hs : inner ℝ (A t) (J v) =
      ∫ τ, gRaw τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t := by
    simpa only [h0, sub_zero] using hraw t v
  refine hs.trans (integral_congr_ae ?_)
  exact (ae_restrict_of_ae hae).mono (fun _ ht => congrArg (fun F : StrongDual ℝ V => F v) ht.symm)


end Wiener.Resolutivity.Obstacle
end

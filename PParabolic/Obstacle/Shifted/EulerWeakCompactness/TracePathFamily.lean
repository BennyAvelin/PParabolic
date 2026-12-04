/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.InitialTraceFormula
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_path_family
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ} (hT : 0 < T)
    (J : V →L[ℝ] H) (rawV us : ℕ → PParabolic.FunctionSpaces.Evolution.Time 0 T → V)
    (rawG fs : ℕ → PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V)
    (U : ℕ → ℝ → H) (B : ℝ)
    (hzero : ∀ j, U j 0 = 0)
    (hbound : ∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), ‖U j t.val‖ ≤ B)
    (hurep : ∀ j, us j =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] rawV j)
    (hfrep : ∀ j, fs j =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] rawG j)
    (hpaths : ∀ j, ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (rawV j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), s.val ≤ t.val → ∀ v : V,
        inner ℝ (A t) (J v) - inner ℝ (A s) (J v) =
          ∫ τ, rawG j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, U j t.val = A t)) :
    ∃ A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H),
      (∀ j t, ‖A j t‖ ≤ B) ∧
      (∀ j, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (us j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => A j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (v : V),
        inner ℝ (A j t) (J v) =
          ∫ τ, fs j τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) ∧
      (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), U j t.val = A j t) := by
  let A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H) := fun j => Classical.choose (hpaths j)
  have hs (j : ℕ) := Classical.choose_spec (hpaths j)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact (congrArg norm ((hs j).2.2 t)).symm.le.trans (hbound j t)
  · intro j
    have hm : (fun t => J (us j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => J (rawV j t)) := (hurep j).mono (fun _ ht => congrArg J ht)
    exact hm.trans (hs j).1
  · intro j
    have h0 : A j (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 :=
      ((hs j).2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hT)).symm.trans (hzero j)
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_initial_formula hT J (A j) (fs j) (rawG j) h0
      (fun t v => (hs j).2.1 (PParabolic.FunctionSpaces.Evolution.initialTime hT) t t.property.1 v) (hfrep j)
  · intro j
    exact (hs j).2.2

end Wiener.Resolutivity.Obstacle
end

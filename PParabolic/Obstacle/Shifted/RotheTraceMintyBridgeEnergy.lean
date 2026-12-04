/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceEnergyFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceEnergyFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceEnergyHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_source_energy_identity
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : PParabolic.Exponent} {T : ℝ} (J : V →L[ℝ] H) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Evolution.Time 0 T → V) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H))
    (hderiv : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hUzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0) :
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T =
      (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 := by
  obtain ⟨W, hW, _⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent J hT hu hf hderiv
  have hWU : W = U :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT W U (hW.1.symm.trans hUae)
  have henergy0 := hW.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT) hT.le
  rw [hWU, hUzero] at henergy0
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = univ := by
    ext t
    simp only [Set.mem_univ, iff_true, PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, mem_ofPred_eq,
      PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
    exact ⟨t.property.1, t.property.2.le⟩
  have hm : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hs, Measure.restrict_univ]
  rw [hm] at henergy0
  calc
    _ = (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2 := henergy0.symm
    _ = _ := by simp

end Wiener.Resolutivity.Obstacle
end

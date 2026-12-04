/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesQ
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Convergence of the source cell averages along a selected subsequence. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
open Wiener.Evolution

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_qAverage_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (sigma : ℕ → ℕ) (hsigma : StrictMono sigma) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ⟨p.dual.q_one_lt.le⟩
    Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (sigma j + 1) (by omega)) atTop
      (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage_tendsto d sigma hsigma

end Wiener.Existence.Rothe
end

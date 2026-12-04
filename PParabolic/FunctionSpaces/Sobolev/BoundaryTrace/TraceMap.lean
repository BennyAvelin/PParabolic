/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SurfaceMeasure
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceMap.Functional
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceEstimate
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Unique continuous spatial boundary trace with literal smooth values. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- Original-data unique continuous trace into actual Euclidean boundary Lp.
The uniform norm constant is chosen before the arbitrary Sobolev input. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (_hb : Bornology.IsBounded D) (_hl : PParabolic.Analysis.HasLipschitzBoundary D) :
    ∃! T : PParabolic.Sobolev p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D),
      (∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ),
        (T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) : PParabolic.HilbertVec n → ℝ)
          =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ z : PParabolic.Sobolev p hD, ‖T z‖ ≤ B * ‖z‖ := by
  obtain ⟨C, hC, hestimate⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_trace_estimate _hn hD _hb _hl p
  apply PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace_of_smooth_estimate_dense p hD C hC hestimate
  intro z ε hε
  obtain ⟨φ, hφ, hc, hclose, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_globalSmoothClass_approx _hn p hD _hb _hl z hε
  exact ⟨φ, hφ, hc, hclose⟩

end Wiener.BoundaryTrace
end

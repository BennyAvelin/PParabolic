/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceMap
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! The unique continuous spatial trace and its complete smooth-value characterization. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- The unique continuous linear boundary trace supplied by the original-data
existence theorem, with no evaluation of arbitrary Sobolev representatives. -/
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) :
    PParabolic.Sobolev p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) :=
  (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace hn p hD hb hl).choose

/-- Literal boundary values of every global compact smooth function. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) : PParabolic.HilbertVec n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec) := by
  exact (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace hn p hD hb hl).choose_spec.1.1 φ hφ hc

/-- Smooth values characterize the trace among all continuous linear maps;
no separate estimate is required of the competing map. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_eq_iff {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (T : PParabolic.Sobolev p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) :
    T = PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl ↔
      ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        (T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) : PParabolic.HilbertVec n → ℝ)
          =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec) := by
  constructor
  · intro hT
    rw [hT]
    exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p hD hb hl
  · intro hT
    apply (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace hn p hD hb hl).unique
      (py₂ := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace hn p hD hb hl).choose_spec.1)
    refine ⟨hT, ‖T‖ + 1, by positivity, ?_⟩
    intro z
    calc
      ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      _ ≤ (‖T‖ + 1) * ‖z‖ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- One positive constant controls the trace in the original full Sobolev norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : PParabolic.Sobolev p hD,
      ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl z‖ ≤ B * ‖z‖ := by
  exact (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace hn p hD hb hl).choose_spec.1.2

end Wiener.BoundaryTrace
end

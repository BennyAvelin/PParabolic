/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity

@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private instance proveRN155cActualGraphDualNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD

private instance proveRN155cActualGraphDualNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD

private instance proveRN155cActualDualTimeNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup p hD T

private instance proveRN155cActualDualTimeNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T

private instance proveRN155cActualDualTimeModule
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    Module ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T).toModule

/-- Reflexivity and weak compactness applied to the solution,
derivative, and flux sequences. -/
private theorem cData_c11_actual_weak_triple_of_bounds
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (C : ℝ) (hμfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hBound : ∀ k, ‖u (N + k)‖ ≤ C ∧ ‖du (N + k)‖ ≤ C ∧
      ‖xi (N + k)‖ ≤ C) :
    ∃ uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (u (N + ρ k))) atTop (𝓝 (L uLimit))) ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (du (N + ρ k))) atTop (𝓝 (L duLimit))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (N + ρ k))) atTop (𝓝 (L xiLimit))) := by
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hμfinite
  have hUref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeLpReflexive p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T d.T_pos
  have hDuref0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeDualLpReflexive p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos
  have hDuref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) := by
    simpa only [proveRN155cActualDualTimeNormedAddCommGroup,
      proveRN155cActualDualTimeNormedSpace] using hDuref0
  have hXiref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :=
    PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual
      (α := PParabolic.Space n × ℝ) (E := PParabolic.HilbertVec n) (μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.dual
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_common_weak_subsequence_three
    (X := PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (Y := PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (Z := Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    hUref hDuref hXiref
    (fun k => u (N + k)) (fun k => du (N + k)) (fun k => xi (N + k))
    ⟨C, fun k => (hBound k).1⟩
    ⟨C, fun k => (hBound k).2.1⟩
    ⟨C, fun k => (hBound k).2.2⟩

end Wiener.Resolutivity.Obstacle
end

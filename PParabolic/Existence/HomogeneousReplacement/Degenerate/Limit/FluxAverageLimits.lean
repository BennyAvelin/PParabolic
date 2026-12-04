/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAveragePairing
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageDuality
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.FluxAverage
end Wiener.Replacement.FluxAverage


/-! Uniformly bounded unaveraged fluxes and their literal time-cell averages
have the same weak limits. Averaging is applied after nonlinear evaluation;
no coefficient is averaged here. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Replacement.FluxAverage
open Evolution Evolution.StrongTimeAveraging
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {b T : ℝ} {n : ℕ}

/-- Holder's pairing bound and self-adjointness move the entire error onto the
fixed original Lp direction. -/
private theorem pairing_error_le (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (g : Lp (PParabolic.HilbertVec n) p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ‖PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt hN f) g - PParabolic.Analysis.Internal.fluxLpPairing p f g‖ ≤
      ‖PParabolic.Analysis.Internal.fluxLpPairing (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (n := n) p‖ * ‖f‖ *
        ‖PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN g - g‖ := by
  rw [PParabolic.Existence.Internal.Replacement.FluxAverage.pairing_averageLp, ← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

private theorem tendsto_pairing_error (p : PParabolic.Exponent) (hbt : b < T)
    (f : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C)
    (g : Lp (PParabolic.HilbertVec n) p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j => PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt (Nat.succ_pos j) (f j)) g -
      PParabolic.Analysis.Internal.fluxLpPairing p (f j) g) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ‖PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt (Nat.succ_pos j) g - g‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp p hbt g).sub (tendsto_const_nhds (x := g))).norm
  have hu := ht.const_mul (‖PParabolic.Analysis.Internal.fluxLpPairing (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (n := n) p‖ * C)
  simp only [mul_zero] at hu
  apply squeeze_zero_norm _ hu
  intro j
  exact (pairing_error_le p hbt (Nat.succ_pos j) (f j) g).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC j)
      (norm_nonneg (PParabolic.Analysis.Internal.fluxLpPairing (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (n := n) p)))
      (norm_nonneg _)

/-- The error tends to zero for every original continuous dual test. The exact
finite-dimensional Lp dual representation is derived, not hypothesized. -/
private theorem tendsto_dual_error (p : PParabolic.Exponent) (hbt : b < T)
    (f : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C)
    (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))) :
    Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt (Nat.succ_pos j) (f j)) - L (f j))
      atTop (𝓝 0) := by
  obtain ⟨g, rfl⟩ := PParabolic.Existence.Internal.Replacement.FluxAverage.exists_eq_fluxLpPairing p L
  exact tendsto_pairing_error p hbt f hC g

/-- Full weak-limit equivalence against all original continuous linear tests.
The only sequence estimate assumed is the original uniform conjugate-Lp bound. -/
private theorem weak_limit_iff (p : PParabolic.Exponent) (hbt : b < T)
    (f : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt (Nat.succ_pos j) (f j))) atTop (𝓝 (L F))) ↔
    (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))),
      Tendsto (fun j => L (f j)) atTop (𝓝 (L F))) := by
  constructor
  · intro h L
    simpa only [sub_zero, sub_sub_cancel] using (h L).sub (tendsto_dual_error p hbt f hC L)
  · intro h L
    simpa only [zero_add, sub_add_cancel] using (tendsto_dual_error p hbt f hC L).add (h L)

/-- Vanishing pairing error for any actual uniform meshes tending to zero. -/
private theorem tendsto_pairing_error_mesh (p : PParabolic.Exponent) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (f : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C)
    (g : Lp (PParabolic.HilbertVec n) p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Tendsto (fun j => PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt (hN j) (f j)) g -
      PParabolic.Analysis.Internal.fluxLpPairing p (f j) g) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ‖PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt (hN j) g - g‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp_cells p hbt N hN (PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_cells_of_mesh hbt N hN hmesh) g).sub
        (tendsto_const_nhds (x := g))).norm
  have hu := ht.const_mul (‖PParabolic.Analysis.Internal.fluxLpPairing (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (n := n) p‖ * C)
  simp only [mul_zero] at hu
  apply squeeze_zero_norm _ hu
  intro j
  exact (pairing_error_le p hbt (hN j) (f j) g).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC j)
      (norm_nonneg (PParabolic.Analysis.Internal.fluxLpPairing (μ := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (n := n) p)))
      (norm_nonneg _)

/-- Full continuous-dual error, for arbitrary vanishing uniform meshes. -/
private theorem tendsto_dual_error_mesh (p : PParabolic.Exponent) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (f : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C)
    (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))) :
    Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt (hN j) (f j)) - L (f j)) atTop (𝓝 0) := by
  obtain ⟨g, rfl⟩ := PParabolic.Existence.Internal.Replacement.FluxAverage.exists_eq_fluxLpPairing p L
  exact tendsto_pairing_error_mesh p hbt N hN hmesh f hC g

/-- Source bridge on the original classes and all their continuous dual tests.
The mesh and uniform norm bound are the only additional local data. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.weak_limit_iff_mesh (p : PParabolic.Exponent) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (f : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt (hN j) (f j))) atTop (𝓝 (L F))) ↔
    (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))),
      Tendsto (fun j => L (f j)) atTop (𝓝 (L F))) := by
  constructor
  · intro h L
    simpa only [sub_zero, sub_sub_cancel] using
      (h L).sub (Wiener.Replacement.FluxAverage.tendsto_dual_error_mesh p hbt N hN hmesh f hC L)
  · intro h L
    simpa only [zero_add, sub_add_cancel] using
      (Wiener.Replacement.FluxAverage.tendsto_dual_error_mesh p hbt N hN hmesh f hC L).add (h L)

/-- Literal representative version: averaging is the existing Bochner cell
average in the time variable, rather than an abstract projection. -/
private theorem weak_limit_iff_uniformTimeAverageProduct (p : PParabolic.Exponent) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (f : ℕ → α × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hf : ∀ j, MemLp (f j) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    {C : ℝ} (hC : ∀ j, ‖(hf j).toLp (f j)‖ ≤ C)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))),
      Tendsto (fun j => L ((PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p.dual hbt (hN j) (hf j)).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (hN j) (f j)))) atTop (𝓝 (L F))) ↔
    (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))),
      Tendsto (fun j => L ((hf j).toLp (f j))) atTop (𝓝 (L F))) := by
  have heq (j) := PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp_toLp p.dual hbt (hN j) (hf j)
  simp_rw [← heq]
  exact PParabolic.Existence.Internal.Replacement.FluxAverage.weak_limit_iff_mesh p hbt N hN hmesh (fun j => (hf j).toLp (f j)) hC F

/-- On the source cylinder a bounded spatial domain supplies the finite-measure
instance internally. Empty domains and zero-dimensional targets are included. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.weak_limit_iff_spaceTime {D : Set (PParabolic.Space n)} (hD : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (hbt : b < T) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (f : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hf : ∀ j, MemLp (f j) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    {C : ℝ} (hC : ∀ j, ‖(hf j).toLp (f j)‖ ≤ C)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∃ ha : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (hN j) (f j)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
        Tendsto (fun j => L ((ha j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (hN j) (f j))))
          atTop (𝓝 (L F))) ↔
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
        Tendsto (fun j => L ((hf j).toLp (f j))) atTop (𝓝 (L F))) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  exact ⟨fun j => PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p.dual hbt (hN j) (hf j),
    Wiener.Replacement.FluxAverage.weak_limit_iff_uniformTimeAverageProduct p hbt N hN hmesh f hf hC F⟩

end Wiener.Replacement.FluxAverage

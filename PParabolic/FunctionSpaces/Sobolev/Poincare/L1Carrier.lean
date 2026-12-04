/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
namespace Wiener
end Wiener

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener
/-- Endpoint representatives; no trace or approximation data are required. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.W11Function {n : ℕ} (D : Set (PParabolic.Space n)) := PParabolic.FunctionSpaces.W1pFunction D 1
/-- An open ball for the Euclidean norm, in spatial coordinates. -/
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.poincareBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) : Set (PParabolic.Space n) :=
  {x | ‖PParabolic.HilbertVec.ofVec (x - x₀)‖ < R}
/-- Literal Lebesgue average; the theorems use positive-radius balls. -/
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.ballAverage {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    (f : PParabolic.Space n → ℝ) : ℝ :=
  (volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal⁻¹ * ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, f x
end Wiener
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.isOpen_poincareBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    IsOpen (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) := by
  exact isOpen_lt (((PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_id.sub continuous_const)).norm) continuous_const

private theorem poincareBall_subset_coordinateBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    PParabolic.FunctionSpaces.Internal.poincareBall x₀ R ⊆ Metric.ball x₀ R := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt ?_ hx
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x - x₀)) i

theorem _root_.PParabolic.FunctionSpaces.Internal.isBounded_poincareBall {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    Bornology.IsBounded (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :=
  Metric.isBounded_ball.subset (Wiener.poincareBall_subset_coordinateBall x₀ R)

theorem _root_.PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) < ⊤ :=
  (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x₀ R).measure_lt_top

theorem _root_.PParabolic.FunctionSpaces.Internal.volume_poincareBall_pos {n : ℕ} (x₀ : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    0 < volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) := by
  apply (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x₀ R).measure_pos volume
  refine ⟨x₀, ?_⟩
  simpa [PParabolic.FunctionSpaces.Internal.poincareBall] using hR

theorem _root_.PParabolic.FunctionSpaces.Internal.integrable_abs_sub_ballAverage {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ)
    (f : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) :
    IntegrableOn (fun x => |f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f.toFun|)
      (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) := by
  have hc : IntegrableOn (fun _ : PParabolic.Space n => PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f.toFun)
      (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R) :=
    integrableOn_const (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne
  exact ((memLp_one_iff_integrable.mp f.memLp).sub hc).abs

end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.FiniteMeasureNormConvergence
public import PParabolic.Existence.Rothe.Variational.AffineStepGap
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Strong convergence of the actual affine/step gap at every finite time
exponent. Only the uniform knot and squared-jump budgets of the same arrays
are used. No limiting evolution or time compactness is asserted.
-/

public section

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine finite Euler budgets imply vanishing affine/step mismatch in
all finite time Lr spaces, including 1 <= r < 2, for these same knot arrays. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero
    {b T : ℝ} (hbt : b < T)
    (u : (j : ℕ) → Fin ((j + 1) + 1) → E) (A B : ℝ)
    (hknots : ∀ j k, ‖u j k‖ ^ 2 ≤ A)
    (hjumps : ∀ j, (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ B)
    (r : ℝ) (hr : 1 ≤ r) :
    Tendsto (fun j => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → E := fun j t =>
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t
  have hA : 0 ≤ A := (sq_nonneg ‖u 0 0‖).trans (hknots 0 0)
  have hM (j : ℕ) : MemLp (f j) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt (Nat.succ_pos j) (u j) 2
  have hbound (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f j t‖ ≤ 2 * Real.sqrt A := by
    refine Eventually.of_forall fun t => ?_
    have hk (k : Fin ((j + 1) + 1)) : ‖u j k‖ ≤ Real.sqrt A :=
      (Real.le_sqrt (norm_nonneg _) hA).mpr (hknots j k)
    have hh := PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt (Nat.succ_pos j) (u j) hk (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hs : ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t‖ ≤
        Real.sqrt A := hk (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ
    calc
      ‖f j t‖ ≤
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ +
            ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ) t‖ :=
        norm_sub_le _ _
      _ ≤ Real.sqrt A + Real.sqrt A := add_le_add hh hs
      _ = 2 * Real.sqrt A := (two_mul _).symm
  have hsq : Tendsto (fun j => ∫ t, ‖f j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).mul_const B
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hupper
    exact (PParabolic.Existence.Internal.Evolution.integral_sq_affineProfile_sub_step_le hbt (Nat.succ_pos j) (u j)).trans
      (mul_le_mul_of_nonneg_left (hjumps j) (PParabolic.Existence.Internal.Evolution.uniformStep_succ_pos hbt j).le)
  exact PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_integral_sq_zero_of_uniform_bound hr hM hbound hsq

end Wiener.Evolution

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Uniform positive-length partitions of the source time interval.
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The partition nodes are the source formula `b + k * ((T-b)/K)`.
The initial datum is never assigned a value in the Dirichlet space.
-/

@[expose] public section

noncomputable section
namespace Wiener.Evolution

/-- The positive step length of a uniform partition.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStep (b T : ℝ) (K : ℕ) : ℝ := (T - b) / K

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K) :
    0 < PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K :=
  div_pos (sub_pos.mpr hbt) (Nat.cast_pos.mpr hK)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count {b T : ℝ} {K : ℕ} (hK : 0 < K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * K = T - b := by
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK))

/-- The closed time associated with each uniform partition point, including both endpoints.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTime {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (k : Fin (K + 1)) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := by
  have hh := (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hk : (k.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  refine ⟨b + k.val * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K, ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
  · have hmul := mul_le_mul_of_nonneg_right hk hh
    rw [mul_comm (K : ℝ), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK] at hmul
    linarith

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (k : Fin (K + 1)) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k).val = b + k.val * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK 0 = PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
  apply Subtype.ext
  simp [PParabolic.FunctionSpaces.Evolution.initialTime]

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (Fin.last K) = PParabolic.FunctionSpaces.Evolution.terminalTime hbt := by
  apply Subtype.ext
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_last, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
  rw [mul_comm, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count hK]
  ring

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (k : Fin K) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ {b T : ℝ} (hbt : b < T) {K : ℕ}
    (hK : 0 < K) (k : Fin K) :
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val < (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := by
  exact sub_pos.mp ((PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k).symm ▸ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)

end Wiener.Evolution
end

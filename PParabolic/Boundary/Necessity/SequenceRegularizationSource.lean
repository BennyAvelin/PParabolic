/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.SequenceRegularization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

noncomputable section
open Set Filter Wiener
open scoped Topology ENNReal NNReal BigOperators
open Wiener.Necessity

public section
namespace Wiener.Necessity

theorem _root_.PParabolic.Boundary.Internal.Necessity.source_regularization_ratio (p K : ℝ) (hp2 : p < 2)
    (hK : 0 < K) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    (∀ j i : ℤ, PParabolic.Capacity.Necessity.regularizationAlpha p * PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) j i ≤
      PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) (j+1) i ∧
      PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) (j+1) i ≤
        (PParabolic.Capacity.Necessity.regularizationAlpha p)⁻¹ * PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) j i) ∧
    (∀ j : ℕ, 0 < PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ∧
    (∀ j : ℕ, (PParabolic.Capacity.Necessity.regularizationAlpha p) * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j ≤ PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d (j+1) ∧
      PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d (j+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p)⁻¹ * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) := by
  have ha : 0 < PParabolic.Capacity.Necessity.regularizationAlpha p := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : PParabolic.Capacity.Necessity.regularizationAlpha p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  exact ⟨PParabolic.Capacity.Internal.Necessity.regularization_weight_ratio (PParabolic.Capacity.Necessity.regularizationAlpha p) ha ha1,
    PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive (PParabolic.Capacity.Necessity.regularizationAlpha p) K ha ha1 hK d hd hs hne⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.source_regularization_sum (p K : ℝ) (hp2 : p < 2)
    (hK : 0 < K) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) :
    (∀ i : ℕ, Summable (fun j : ℕ => PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) j (i+1)) ∧
      (∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) j (i+1)) ≤
        (∑' k : ℤ, (PParabolic.Capacity.Necessity.regularizationAlpha p) ^ k.natAbs) ∧
      (∑' k : ℤ, (PParabolic.Capacity.Necessity.regularizationAlpha p) ^ k.natAbs) =
        1 + 2 * (∑' k : ℕ, (PParabolic.Capacity.Necessity.regularizationAlpha p) ^ (k+1)) ∧
      1 + 2 * (∑' k : ℕ, (PParabolic.Capacity.Necessity.regularizationAlpha p) ^ (k+1)) =
        (1+PParabolic.Capacity.Necessity.regularizationAlpha p)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p)) ∧
    Summable (fun j : ℕ => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ∧
    (∑' j : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) =
      K * ∑' i : ℕ, d i * (∑' j : ℕ, PParabolic.Capacity.Internal.Necessity.regularizationKernel (PParabolic.Capacity.Necessity.regularizationAlpha p) j (i+1)) ∧
    (∑' j : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ≤ K * ((1+(PParabolic.Capacity.Necessity.regularizationAlpha p))/(1-(PParabolic.Capacity.Necessity.regularizationAlpha p))) * ∑' i : ℕ, d i := by
  have ha : 0 < PParabolic.Capacity.Necessity.regularizationAlpha p := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : PParabolic.Capacity.Necessity.regularizationAlpha p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  exact ⟨PParabolic.Capacity.Internal.Necessity.regularization_kernel_sum (PParabolic.Capacity.Necessity.regularizationAlpha p) ha ha1,
    PParabolic.Capacity.Internal.Necessity.regularized_sequence_sum (PParabolic.Capacity.Necessity.regularizationAlpha p) K ha ha1 hK d hd hs⟩

end Wiener.Necessity

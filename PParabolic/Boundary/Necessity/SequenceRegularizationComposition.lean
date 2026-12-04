/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SequenceRegularizationSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open scoped BigOperators
namespace Wiener.Necessity
/-- Source indexing: a=N-1; d i is d_(N+i), extended by zero in the finite case. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.sequence_regularization_source (a : ℤ) (p K : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hK : 0 < K) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    (∀ j : ℕ, 0 < PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ∧
    (∀ j : ℕ, PParabolic.Capacity.Necessity.regularizationAlpha p * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j ≤
      PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d (j+1) ∧
      PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d (j+1) ≤
        (PParabolic.Capacity.Necessity.regularizationAlpha p)⁻¹ * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ∧
    Summable (fun j : ℕ => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ∧
    (∑' j : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) ≤
      K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p)) * ∑' i : ℕ, d i ∧
    (∀ i : ℕ, PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i =
      PParabolic.Capacity.Necessity.regularizationGamma p * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d i) ∧
    (2/(PParabolic.Capacity.Necessity.regularizationAlpha p*PParabolic.Capacity.Necessity.regularizationGamma p) ≤ K →
      ∀ i : ℕ, 0 < d i → 2*d i ≤ PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ a p K d i) := by
  have hr := PParabolic.Boundary.Internal.Necessity.source_regularization_ratio p K hp2 hK d hd hs hne
  have ht := PParabolic.Boundary.Internal.Necessity.source_regularization_sum p K hp2 hK d hd hs
  refine ⟨hr.2.1,hr.2.2,ht.2.1,ht.2.2.2,?_,?_⟩
  · intro i
    exact (PParabolic.Capacity.Internal.Necessity.regularized_wider_scale a p K (by linarith) hp2 hK d hd hs hne i).2
  · intro hlarge i hi
    exact (PParabolic.Capacity.Internal.Necessity.regularized_dominates_d a p K (by linarith) hp2 hK hlarge d hd hs i hi).2.2.2
end Wiener.Necessity

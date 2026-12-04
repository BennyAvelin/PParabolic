/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Necessity.PotentialWienerCriterion
public import PParabolic.Boundary.Necessity.PotentialWienerHeight
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! The potential Wiener criterion in terms of nonsummability. -/

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace PParabolic

/-- The origin is regular exactly when the potential Wiener series fails to be summable
at every positive height. -/
theorem wienerCriterion {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (potentialWienerTerm p Θ hΘ a ha) := by
  classical
  -- This bridge is proved locally.
  have divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
    unfold Analysis.Internal.Selection.DivergesNonnegativeSeries
    constructor
    · intro hdiv hsum
      apply hdiv
      refine ⟨∑' j, f j, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact hsum.sum_le_tsum _ (fun i _ => hf i)
    · intro hsum hbounded
      obtain ⟨C, hC⟩ := hbounded
      apply hsum
      apply summable_of_sum_range_le hf (c := f 0 + C)
      intro N
      have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
      have hn : 0 ∉ Finset.Icc 1 N := by simp
      rw [Finset.sum_insert hn] at hle
      exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))
  have hdiv (a : ℝ) (ha : 0 < a) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries (potentialWienerTerm p Θ hΘ a ha) ↔
        ¬ Summable (potentialWienerTerm p Θ hΘ a ha) :=
    divergence_iff_not_summable _
      (Boundary.Internal.Necessity.potential_term_nonneg p Θ hΘ a ha)
  have hregular : Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ ↔
      IsRegularBoundaryPoint p Θ ⟨0, hzero⟩ := Iff.rfl
  simpa only [hdiv, hregular] using
    (Boundary.Internal.Legacy.Necessity.potential_wiener_criterion hn p hp Θ hΘ _hbΘ hzero)

end PParabolic

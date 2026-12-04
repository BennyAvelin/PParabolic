/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Brouwer.PolynomialApproximation
namespace Wiener
end Wiener


/-! Coordinate restrictions generate precisely the polynomial restrictions. -/

public section

open Set

namespace Wiener

/-- Time first, followed by the spatial coordinates: the generated algebra is
exactly the polynomial range and separates points of the compact subtype. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.coordinate_algebra_polynomial_range_and_separates {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) :
    let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
      ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
      (fun i => ⟨fun z => z.val.1 i,
        (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
    Algebra.adjoin ℝ (Set.range c) = (MvPolynomial.aeval c).range ∧
      (Algebra.adjoin ℝ (Set.range c)).SeparatesPoints := by
  dsimp only
  let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
    ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    (fun i => ⟨fun z => z.val.1 i,
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
  change Algebra.adjoin ℝ (Set.range c) = (MvPolynomial.aeval c).range ∧
    (Algebra.adjoin ℝ (Set.range c)).SeparatesPoints
  refine ⟨Algebra.adjoin_range_eq_range_aeval ℝ c, ?_⟩
  rw [Algebra.adjoin_range_eq_range_aeval ℝ c]
  intro x y hxy
  have hne : ∃ i : Fin (n + 1), c i x ≠ c i y := by
    by_contra h
    push Not at h
    apply hxy
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact h i.succ
    · exact h 0
  obtain ⟨i, hi⟩ := hne
  exact ⟨c i, ⟨c i, ⟨⟨MvPolynomial.X i, MvPolynomial.aeval_X c i⟩, rfl⟩⟩, hi⟩

end Wiener

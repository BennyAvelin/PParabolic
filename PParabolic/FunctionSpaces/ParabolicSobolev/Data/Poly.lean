/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.PolyInterface
namespace Wiener
end Wiener


public section

namespace Wiener

/-- Strict uniform polynomial approximation on a compact space-time set.
For the empty subtype, the selected polynomial is zero, so the supremum
convention is the empty supremum `0`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_polynomial_uniform_approximation_on_compact_set
    {n : ℕ} (hn : 1 ≤ n) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (f : C(K, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
      ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
      (fun i => ⟨fun z => z.val.1 i,
        (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
    ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
      sSup (Set.range fun z : K =>
        ‖(MvPolynomial.aeval c P - f) z‖) < ε ∧
      (¬ K.Nonempty → P = 0) := by
  dsimp only
  let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
    ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    (fun i => ⟨fun z => z.val.1 i,
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
  obtain ⟨_hcompact, _hcoord, _hseparates, ⟨P, _hpoint, hmax, hempty⟩⟩ :=
    PParabolic.FunctionSpaces.Internal.polynomial_interface_on_compact_set hn K hK f ε hε
  refine ⟨P, ?_, hempty⟩
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hbound, hstrict⟩ := hmax hne
    apply lt_of_le_of_lt ?_ hstrict
    apply csSup_le
    · exact ⟨‖(MvPolynomial.aeval c P - f) z₀‖, z₀, rfl⟩
    · rintro x ⟨z, rfl⟩
      exact hbound z
  · have hrange : Set.range (fun z : K =>
        ‖(MvPolynomial.aeval c P - f) z‖) = ∅ := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact hne ⟨z.val, z.property⟩
      · simp
    rw [hrange]
    simpa using hε

end Wiener

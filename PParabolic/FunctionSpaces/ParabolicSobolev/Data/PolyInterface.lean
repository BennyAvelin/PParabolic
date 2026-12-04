/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.CoordinateAlgebra
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.StoneWeierstrass
namespace Wiener
end Wiener


public section

namespace Wiener

/-- The full coordinate-polynomial interface on a compact space-time set, including the
empty subtype case. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.polynomial_interface_on_compact_set {n : ℕ} (_hn : 1 ≤ n)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (f : C(K, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
      ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
      (fun i => ⟨fun z => z.val.1 i,
        (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
    CompactSpace K ∧
      Algebra.adjoin ℝ (Set.range c) = (MvPolynomial.aeval c).range ∧
      (Algebra.adjoin ℝ (Set.range c)).SeparatesPoints ∧
      ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
        (∀ z : K, ‖(MvPolynomial.aeval c P) z - f z‖ < ε) ∧
        (K.Nonempty → ∃ z₀ : K,
          (∀ z : K, ‖(MvPolynomial.aeval c P) z - f z‖ ≤
            ‖(MvPolynomial.aeval c P) z₀ - f z₀‖) ∧
          ‖(MvPolynomial.aeval c P) z₀ - f z₀‖ < ε) ∧
        (¬ K.Nonempty → P = 0) := by
  dsimp only
  have hcoord := PParabolic.FunctionSpaces.Internal.coordinate_algebra_polynomial_range_and_separates K
  have happ := PParabolic.FunctionSpaces.Internal.exists_polynomial_max_approximation K hK f ε hε
  exact ⟨isCompact_iff_compactSpace.mp hK, hcoord.1, hcoord.2, happ⟩

end Wiener

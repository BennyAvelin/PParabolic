/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.CoordinateAlgebra
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
namespace Wiener
end Wiener


/-! Polynomial approximation with the empty compact subtype handled explicitly. -/

@[expose] public section

open Set

namespace Wiener

/-- Real space-time polynomials approximate continuous data on a compact set.
For a nonempty set the maximum error is attained and strictly below epsilon;
for the empty subtype the chosen polynomial is zero. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_polynomial_max_approximation {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (f : C(K, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
      ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
      (fun i => ⟨fun z => z.val.1 i,
        (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
    ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
      (∀ z : K, ‖(MvPolynomial.aeval c P) z - f z‖ < ε) ∧
      (K.Nonempty → ∃ z₀ : K,
        (∀ z : K, ‖(MvPolynomial.aeval c P) z - f z‖ ≤
          ‖(MvPolynomial.aeval c P) z₀ - f z₀‖) ∧
        ‖(MvPolynomial.aeval c P) z₀ - f z₀‖ < ε) ∧
      (¬ K.Nonempty → P = 0) := by
  classical
  dsimp only
  let c : Fin (n + 1) → C(K, ℝ) := Fin.cases
    ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    (fun i => ⟨fun z => z.val.1 i,
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range c)
  let ev : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] C(K, ℝ) := MvPolynomial.aeval c
  have hcoord := PParabolic.FunctionSpaces.Internal.coordinate_algebra_polynomial_range_and_separates K
  have hA : A = ev.range := by
    change Algebra.adjoin ℝ (Set.range c) = (MvPolynomial.aeval c).range
    simpa only [ev] using hcoord.1
  have hsep : A.SeparatesPoints := by
    change (Algebra.adjoin ℝ (Set.range c)).SeparatesPoints
    exact hcoord.2
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_cases hne : K.Nonempty
  · obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
        A hsep f f.continuous ε hε
    have hgpoly : g.val ∈ ev.range := by
      rw [← hA]
      exact g.property
    obtain ⟨P, hP⟩ := hgpoly
    have hpoly (z : K) : (ev P) z = g.val z :=
      congrArg (fun F : C(K, ℝ) => F z) hP
    let e : K → ℝ := fun z => ‖g.val z - f z‖
    have hecont : Continuous e := by
      dsimp [e]
      fun_prop
    have hne' : (Set.univ : Set K).Nonempty := by
      rcases hne with ⟨z, hz⟩
      exact ⟨⟨z, hz⟩, Set.mem_univ _⟩
    obtain ⟨z₀, hz₀, hmax⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set K)).exists_isMaxOn hne'
        hecont.continuousOn
    refine ⟨P, ?_, ?_, ?_⟩
    · intro z
      rw [hpoly z]
      exact hg z
    · intro _
      refine ⟨z₀, ?_, ?_⟩
      · intro z
        rw [hpoly z, hpoly z₀]
        simpa only [e, Set.mem_ofPred_eq] using hmax (Set.mem_univ z)
      · rw [hpoly z₀]
        exact hg z₀
    · intro hcontra
      exact (hcontra hne).elim
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro z
      exact (hne ⟨z.val, z.property⟩).elim
    · intro hcontra
      exact (hne hcontra).elim
    · intro _
      rfl

end Wiener

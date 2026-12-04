/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section

/-! The intrinsic Wiener test: its formulas, admissible set, and supremum. -/

noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Wiener
open scoped BigOperators ENNReal

/-- The intrinsic-test formulas, admissible set, and supremum. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.sufficiency_intrinsic_definition_composition {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j) :
    PParabolic.intrinsicTime j = (2 : ℝ)⁻¹ ^ j ∧
    (∀ q : ℝ, ∀ hq : 0 < q,
      let s := PParabolic.intrinsicTime j
      let r := PParabolic.intrinsicRadius p j q hq
      let K := PParabolic.intrinsicTestSet T j q hq
      let Q := PParabolic.intrinsicTestCylinder T j q hq
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
      r = (q ^ (p.val - 2) * s) ^ (1 / p.val) ∧
      K = T.thetaᶜ ∩
        (closure (PParabolic.euclideanBall r) ×ˢ Set.Icc (-4 * s) (-2 * s)) ∧
      Q = PParabolic.euclideanBall (8 * T.scale * r) ×ˢ Set.Ioo (-5 * s) s ∧
      d.radius = 8 * T.scale * r ∧
      d.bottom = -5 * s ∧
      d.top = s ∧
      d.height = a ∧
      d.compactSet = K ∧
      PParabolic.Capacity.cylinder d = Q ∧
      let μ := PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq =
          (μ (Subtype.val ⁻¹' d.compactSet)).toReal) ∧
    (∀ q : ℝ, q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ↔
      ∃ hq : 0 < q, q ≤ a ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq >
          T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n) ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j =
      sSup ({q : ℝ | ∃ hq : 0 < q, q ≤ a ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq >
          T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n} ∪ {0}) := by
  classical
  let A : Set ℝ := {q : ℝ | ∃ hq : 0 < q, q ≤ a ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq >
      T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n}
  have hA : PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j = A := by
    ext q
    simp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_hj, hq, hqa, htest⟩
      exact ⟨hq, hqa, htest⟩
    · rintro ⟨hq, hqa, htest⟩
      exact ⟨hj, hq, hqa, htest⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p hp T a ha j q hq⟩
  · intro q
    rw [hA]
    rfl
  · change sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) =
      sSup (A ∪ {0})
    rw [hA]

end Wiener.Sufficiency

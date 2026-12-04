/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Boundary.Necessity.IntrinsicCapacityChoices
public import PParabolic.Boundary.Sufficiency.IntrinsicTest

public section

/-! Necessity-side formulas for the intrinsic test definition, expressed using
intrinsic geometry and capacity. -/

noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener
open scoped BigOperators ENNReal

/-- The necessity intrinsic-test formulas and capacity-based admissibility,
expressed through the intrinsic objects. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_intrinsic_definition_composition {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) :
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
  have hsource :=
    PParabolic.Boundary.Internal.Sufficiency.sufficiency_intrinsic_definition_composition
      hn p hp T a ha j hj
  refine ⟨hsource.1, ?_, hsource.2.2.1, hsource.2.2.2⟩
  intro q hq
  have hgeometry := hsource.2.1 q hq
  rcases hgeometry with
    ⟨hr, hK, hQ, hRadius, hBottom, hTop, hHeight, hCompact, hCylinder,
      hMassFinite, _hCapacity⟩
  have hCapacity :=
    PParabolic.Boundary.Internal.Necessity.capc_a_generic_CompactData_bridge
      hn p hp T a ha j q hq
  exact ⟨hr, hK, hQ, hRadius, hBottom, hTop, hHeight, hCompact, hCylinder,
    hMassFinite, hCapacity⟩

end Wiener.Necessity

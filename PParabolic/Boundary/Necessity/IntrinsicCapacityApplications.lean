/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicCapacity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- The failed-test bound follows from the literal supremum defining
`omega_a`, assuming `ρ` equals the source intrinsic radius (`hρ`). -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsic_capacity_failed_test {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (q ρ : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (hω : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q)
    (hρ : ρ = PParabolic.intrinsicRadius p j q hq) :
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq ≤ T.threshold * q * ρ ^ n := by
  rw [hρ]
  by_contra hcap
  have hlarge : T.threshold * q *
      (PParabolic.intrinsicRadius p j q hq) ^ n <
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq :=
    lt_of_not_ge hcap
  have hmem : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j :=
    ⟨hj, hq, hqa, hlarge⟩
  have hbounded : BddAbove
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hxa, _hcap⟩
      exact hxa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  have hqle : q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
    change q ≤ sSup
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0})
    exact le_csSup hbounded (Or.inl hmem)
  linarith

end Wiener.Necessity

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CanonicalRepresentativeUse
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- A bounded superparabolic function equals its past essential lower limit. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_representative_display
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hsuper : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hbounded : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) :
    ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ U),
      (u z : EReal) = PParabolic.pastEssLiminf U u ⟨z,hz⟩ := by
  exact PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_canonical_use_site hn p hp U hU u hsuper hbounded

end Wiener.Necessity
end

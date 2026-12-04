/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.LowerComparison
public import PParabolic.FunctionSpaces.API.DirichletValueMaps
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Comparison.Weak.NegativePart.NonnegOfHomogeneousAndNonnegativeLift.NegativePartComparison

/-! Proof of theorem `PParabolic.nonneg_of_homogeneous_and_nonnegative_lift` (manuscript, `bridge:negative-part-membership`).-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic
open FunctionSpaces FunctionSpaces.Evolution

namespace Internal.TierA

/-- (manuscript, `bridge:negative-part-membership`): Expose the closed-time and
spacetime nonnegativity conclusion from the comparison result.
-/
theorem nonneg_of_homogeneous_and_nonnegative_lift
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (z t) =
        Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0)
    (d : Time b T → DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (timeMeasure b T))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo b T →
      (∫ t, inner ℝ ((U + Z).interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) *
          deriv ψ t.val ∂timeMeasure b T) =
        -(∫ t, d t φ * ψ t.val ∂timeMeasure b T))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ t, ∫ x, -(U + Z).interior t x *
          deriv (fun s => φ (x,s)) t.val +
        inner ℝ (Equation.pFlux p
          ((u t).val.snd x + (z t).gradientLp x))
          (smoothSpatialGradient (fun y => φ (y,t.val)) x)
          ∂spatialMeasure D ∂timeMeasure b T) = 0) :
    (∀ t : ClosedTime b T, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (U + Z) t x) ∧
    (∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (U + Z).interior t x) := by
  exact PParabolic.Internal.TierA.NonnegOfHomogeneousAndNonnegativeLift.nonneg_closedPath_of_negative_part_comparison
    hn p hp2 ho hb hbt U Z u z hu hz huU hzZ hU0 hZ0 d hd hderiv heq

end Internal.TierA
end PParabolic

end

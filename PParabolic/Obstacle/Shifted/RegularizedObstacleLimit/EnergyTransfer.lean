/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_ereal_limsup_of_bounded_real {f : ℕ → ℝ} {B : ℝ}
    (_hB : 0 ≤ B) (hBound : ∀ k, ‖f k‖ ≤ B)
    (hLimsup : Filter.limsup f atTop ≤ 0) :
    Filter.limsup (fun k => (f k : EReal)) atTop ≤ 0 := by
  have hRealBound : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      (le_trans (le_abs_self _) (hBound k)))
  have hRealCobound : atTop.IsCoboundedUnder (· ≤ ·) f :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun k => neg_le_of_abs_le (hBound k))
  let FE : ℕ → EReal := fun k => (f k : EReal)
  have hERealBound : atTop.IsBoundedUnder (· ≤ ·) FE :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      EReal.coe_le_coe_iff.mpr (le_trans (le_abs_self _) (hBound k)))
  have hERealCobound : atTop.IsCoboundedUnder (· ≤ ·) FE :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun k => EReal.coe_le_coe_iff.mpr
        (neg_le_of_abs_le (hBound k)))
  have hRealUpper (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop, f k < r :=
    (Filter.limsup_le_iff hRealCobound hRealBound).1 hLimsup r hr
  have hERealUpper (y : EReal) (hy : (0 : EReal) < y) :
      ∀ᶠ k in atTop, FE k ≤ y := by
    cases y with
    | bot => simp at hy
    | top => exact Eventually.of_forall fun _ => le_top
    | coe r =>
      have hr : 0 < r := EReal.coe_lt_coe_iff.mp hy
      exact (hRealUpper r hr).mono fun k hk => EReal.coe_le_coe_iff.mpr hk.le
  have hERealLimsup : Filter.limsup FE atTop ≤ (0 : EReal) :=
    (Filter.limsup_le_iff' hERealCobound hERealBound).2 hERealUpper
  simpa only [FE] using hERealLimsup

end Wiener.Resolutivity.Obstacle
end

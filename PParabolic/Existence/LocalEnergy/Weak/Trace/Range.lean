/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Existence.Reaction.IntervalInvariance
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! The actual localized path inherits the original nonnegative essential state
range at every energy time, including the endpoints of interior windows. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Trace.interval_of_raw (hbt : b < T) (hb : Bornology.IsBounded D)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) {V : PParabolic.Space n × ℝ → ℝ} {q : PParabolic.Space n → ℝ} {M : ℝ}
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * V (x,t.val))
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y ∧ V y ≤ M) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x ∧ P t x ≤ M := by
  apply P.interval_of_ae hbt hb
  have hbsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V (x,t.val) ∧ V (x,t.val) ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound)
  filter_upwards [hshare, hbsec] with t ht hMt
  filter_upwards [ht, hMt] with x hx hMx
  rw [hx]
  exact ⟨mul_nonneg (hq0 x) hMx.1,
    (mul_le_of_le_one_left hMx.1 (hq1 x)).trans hMx.2⟩

end Wiener.LocalEnergy.Weak.Trace
end

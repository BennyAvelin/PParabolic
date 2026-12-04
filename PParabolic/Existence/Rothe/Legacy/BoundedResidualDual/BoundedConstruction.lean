/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Analysis.LpSections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.Sections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.DualBase
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener


/-! A bounded source is composed with its spatial sections. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

/-- A bounded space-time residual determines its time-dependent dual functional
with the source norm bound. -/
theorem _root_.PParabolic.Existence.Internal.source_A6_dual_from_bounded {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    ∃ G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T,
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  let hSections := @PParabolic.Existence.Internal.source_A6_spatial_sections n hn p D hD hDb hDpos T hT g
  let F := Classical.choose hSections
  have hF := Classical.choose_spec hSections
  have hFsm := hF.1
  have hFsec := hF.2.1
  have hFbound := hF.2.2
  exact @PParabolic.Existence.Internal.source_A6_dual_of_sections n p D hD hDb hDpos T hT g F hFsm hFsec hFbound

end Wiener
end

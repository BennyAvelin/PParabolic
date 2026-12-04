/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Normalized.OriginalData
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Continuous source values agree with their literal full-neighborhood canonical values. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open LocalEnergy.Singular.Lower

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.canonicalLower_eq_of_continuous_source :
  ∀ {n : ℕ} (U : PParabolic.Space n × ℝ → ℝ),
    ContinuousOn U (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) →
    ∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1,
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y = (U y.val : EReal) := by
  intro n U hU y
  have ho : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1) :=
    (PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo
  exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ ho U y
    ((hU y.val y.property).continuousAt (ho.mem_nhds y.property))

end Wiener.Reception.Singular

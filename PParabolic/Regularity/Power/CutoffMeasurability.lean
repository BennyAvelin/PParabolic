/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.JointCutoff
public import PParabolic.Equation.Weak.Basic.Definitions
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Actual cutoff and physical partial derivatives are measurable on the
source cylinder from joint C1 regularity alone. -/

public section
noncomputable section

open Set MeasureTheory

namespace Wiener.LocalEnergy.Power

/-- Continuity of the actual joint time derivative on the open source domain. -/
private theorem continuousOn_testTimeDerivative {n : ℕ} {phi : PParabolic.Space n × ℝ → ℝ}
    {S : Set (PParabolic.Space n × ℝ)} (hS : IsOpen S) (hphi : ContDiffOn ℝ 1 phi S) :
    ContinuousOn (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi) S :=
  (hphi.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const

/-- The scalar cutoff and both actual physical derivative fields are
measurable for the literal product cylinder measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable {n : ℕ} {U : Set (PParabolic.Space n)} {a b : ℝ}
    {phi : PParabolic.Space n × ℝ → ℝ} (hU : MeasurableSet U)
    (hphi : ContDiffOn ℝ 1 phi (univ ×ˢ Ioo a b)) :
    AEStronglyMeasurable phi (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b) ∧
      AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b) ∧
      AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b) := by
  have hsub : U ×ˢ Ioo a b ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b :=
    prod_mono (subset_univ U) Subset.rfl
  have hs : IsOpen ((univ : Set (PParabolic.Space n)) ×ˢ Ioo a b) := isOpen_univ.prod isOpen_Ioo
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  exact ⟨(hphi.continuousOn.mono hsub).aestronglyMeasurable (hU.prod measurableSet_Ioo),
    ((PParabolic.Regularity.Internal.LocalEnergy.Power.continuousOn_testSpatialGradient hs hphi).mono hsub).aestronglyMeasurable
      (hU.prod measurableSet_Ioo),
    ((Wiener.LocalEnergy.Power.continuousOn_testTimeDerivative hs hphi).mono hsub).aestronglyMeasurable
      (hU.prod measurableSet_Ioo)⟩

end Wiener.LocalEnergy.Power

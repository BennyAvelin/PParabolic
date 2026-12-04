/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Geometry
public import PParabolic.Regularity.Moser.Iteration.EssentialSupremum
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Singular
end Wiener.LocalEnergy.Upper.Singular


/-! Measure facts for the physical singular cylinders. -/

public section
noncomputable section
open MeasureTheory Set
namespace Wiener.LocalEnergy.Upper.Singular
open Moser

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_finite (n : ℕ) (r : ℝ) :
    IsFiniteMeasure (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r) := by
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (1-r) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  infer_instance

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_ne_zero {n : ℕ} {r : ℝ} (hr : 0 < r) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≠ 0 := by
  have hball : 0 < volume (PParabolic.euclideanBall (n := n) r) :=
    (PParabolic.Analysis.isOpen_euclideanBall r).measure_pos volume ⟨0, by
      simpa only [PParabolic.euclideanBall, Set.mem_ofPred_eq, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hr⟩
  have htime : 0 < volume (Ioo (1-r) 1) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hr])
  have hmass : PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r univ ≠ 0 := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact mul_ne_zero hball.ne' htime.ne'
  exact fun hz => hmass (by rw [hz]; rfl)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_mono {n : ℕ} {r s : ℝ} (h : r ≤ s) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s := by
  apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
  · intro x hx
    exact lt_of_lt_of_le hx h
  · intro t ht
    exact ⟨(sub_le_sub_left h 1).trans_lt ht.1, ht.2⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_le_source {n : ℕ} {r : ℝ} (hr : r ≤ 1) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 := by
  apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
  · intro x hx
    exact lt_of_lt_of_le hx hr
  · intro t ht
    exact ⟨(sub_nonneg.mpr hr).trans_lt ht.1, ht.2⟩

end Wiener.LocalEnergy.Upper.Singular

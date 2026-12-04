/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentRNMapIdentity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
private theorem c11ParentC9_scalar_bounds {a b lo hi : ℝ}
    (h : a = b) (hh : lo ≤ a ∧ a ≤ hi) : lo ≤ b ∧ b ≤ hi :=
  ⟨hh.1.trans_eq h, h.symm.trans_le hh.2⟩
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C9_to_RN {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let C9Data : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
        Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → Prop :=
      fun epsilon u mu R =>
        (∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          Pmap u y ≥ d.psiExtension y - epsilon) ∧
        (∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          0 ≤ mu y ∧ mu y ≤ Lp.posPart R y) ∧
        (∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          -epsilon * Lp.posPart R y ≤
            mu y * (Pmap u y - d.psiExtension y) ∧
          mu y * (Pmap u y - d.psiExtension y) ≤ 0)
    ∀ (epsilon : ℝ)
      (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (mu R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d epsilon u mu R → C9Data epsilon u mu R := by
  intro Pmap C9Data epsilon u mu R hSource
  have hP := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_RN_map_agreement d).1
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data at hSource
  refine ⟨?_, hSource.2.1, ?_⟩
  · filter_upwards [hSource.1, hP u] with y hLow hp
    exact hLow.trans_eq hp
  · filter_upwards [hSource.2.2, hP u] with y hProduct hp
    exact Wiener.Resolutivity.Obstacle.c11ParentC9_scalar_bounds
      (congrArg (fun a : ℝ => mu y * (a - d.psiExtension y)) hp) hProduct
end Wiener.Resolutivity.Obstacle
end

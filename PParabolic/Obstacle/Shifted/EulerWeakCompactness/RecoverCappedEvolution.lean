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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule
private theorem c11ParentC7_scalar_transport {a b c d : ℝ}
    (h : a = b) (hca : c = a) (hbd : b = d) : c = d :=
  hca.trans (h.trans hbd)
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C7_to_RN {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let hC10GradientMaps := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose hC10GradientMaps
    let C7Data : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T → (ℝ → d.H) → Prop :=
      fun epsilon u du U =>
        ContinuousOn U (Set.Icc 0 d.T) ∧
        U 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
        (∀ (w : d.V) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -(∫ t, inner ℝ
              (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
              deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ v : d.X,
          (∫ t, du t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, (inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
                (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                (Pmap u y - d.psiExtension y) * Pmap v y)
              ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
            ∫ y, d.q y * Pmap v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    ∀ (epsilon : ℝ)
      (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (U : ℝ → d.H),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U → C7Data epsilon u du U := by
  intro Pmap hGrad Gmap C7Data epsilon u du U
  have hMaps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_RN_map_agreement d
  intro hSource
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · as_aux_lemma =>
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hSource
      exact hSource.1
  · as_aux_lemma =>
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hSource
      exact hSource.2.1
  · as_aux_lemma =>
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hSource
      exact hSource.2.2.1
  · as_aux_lemma =>
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hSource
      intro w phi hs hc ht
      exact hSource.2.2.2.1 w phi hs hc ht
  · as_aux_lemma =>
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hSource
      intro v
      refine Wiener.Resolutivity.Obstacle.c11ParentC7_scalar_transport (hSource.2.2.2.2 v) ?_ ?_
      · apply congrArg₂ (fun a b : ℝ => a + b)
        · rfl
        · apply integral_congr_ae
          filter_upwards [hMaps.1 u, hMaps.1 v, hMaps.2 u, hMaps.2 v]
            with y hpU hpV hgU hgV
          exact congrArg₂ (fun a b : ℝ => a + b)
            (congrArg₂ (fun a b : PParabolic.HilbertVec n =>
              inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y a) b) hgU.symm hgV.symm)
            (congrArg₂ (fun a b : ℝ =>
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                (a - d.psiExtension y) * b) hpU.symm hpV.symm)
      · apply integral_congr_ae
        filter_upwards [hMaps.1 v] with y hpV
        exact congrArg (fun a : ℝ => d.q y * a) hpV
end Wiener.Resolutivity.Obstacle
end

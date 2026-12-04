/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentSourceDerivative
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.StepOneGrouped
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule

private theorem c11Parent_extract_energy {A B C D E F : Type*}
    {P : A → B → C → D → E → Prop} {Q : E → F → Prop}
    (h : ∃ a b c d e, P a b c d e ∧ ∃ f, Q e f) : ∃ e f, Q e f := by
  rcases h with ⟨_a, _b, _c, _d, e, _hp, f, hf⟩
  exact ⟨e, f, hf⟩

private theorem c11Parent_map_exists₂ {E F : Type*} {P Q : E → F → Prop}
    (f : ∀ e v, P e v → Q e v) (h : ∃ e v, P e v) : ∃ e v, Q e v := by
  rcases h with ⟨e, v, h⟩
  exact ⟨e, v, f e v h⟩

private theorem c11Parent_flatten_energy {A B C D E F G H : Prop}
    (h : ((A ∧ B ∧ C) ∧ D ∧ E ∧ F ∧ G) ∧ H) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H :=
  ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2.1, h.1.2.2.1,
    h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U) :
    ∃ v : d.X, ∃ V : ℝ → d.H,
      ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y =
          max (d.psiExtension y - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y > 0 →
          -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) =
              max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d v y =
          if PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y > 0 then
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y else 0) ∧
      (∀ t, 0 ≤ t → t ≤ d.T →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            if PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y > 0 then
              inner ℝ
                (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                  PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y))
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y)
            else 0 ∂volume =
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) *
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y ∂volume ∧
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) *
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y ∂volume ≤ 0) := by
  have hFields := hC7
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hFields
  have hSource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_step_one_source_energy_grouped d
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d)
    u du U epsilon he hFields.1 hFields.2.1 hFields.2.2.1
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_derivative d epsilon u du U hC7) hFields.2.2.2.2
  have hRawEnergy := Wiener.Resolutivity.Obstacle.c11Parent_extract_energy hSource
  exact Wiener.Resolutivity.Obstacle.c11Parent_map_exists₂ (fun _ _ hData => Wiener.Resolutivity.Obstacle.c11Parent_flatten_energy hData) hRawEnergy

end Wiener.Resolutivity.Obstacle
end

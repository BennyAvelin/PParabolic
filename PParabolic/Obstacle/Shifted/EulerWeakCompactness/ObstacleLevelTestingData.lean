/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentSourceEnergy
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Joint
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

private theorem c11C9_map_exists₂ {E F : Type*} {P Q : E → F → Prop}
    (f : ∀ e v, P e v → Q e v) (h : ∃ e v, P e v) : ∃ e v, Q e v := by
  rcases h with ⟨e, v, h⟩
  exact ⟨e, v, f e v h⟩

private theorem c11C9_drop_energy_fields {A B C D E F G H : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H) : A ∧ B ∧ C ∧ E ∧ H :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem c11C9_ae_transport {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hm : μ = ν) {P : α → Prop}
    (hp : ∀ᵐ y ∂μ, P y) : ∀ᵐ y ∂ν, P y := by
  cases hm
  exact hp

private theorem c11C9_cap_transfer (epsilon s m b h r : ℝ)
    (hm : m = b) (hr : r = h)
    (hc : 0 ≤ b ∧ b ≤ h ∧ -epsilon * h ≤ b * s ∧ b * s ≤ 0) :
    (0 ≤ m ∧ m ≤ r) ∧ (-epsilon * r ≤ m * s ∧ m * s ≤ 0) := by
  cases hm
  cases hr
  exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩

 theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_C9_bundle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (mu R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hMu : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y))
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d epsilon u mu R ∧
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
  have hEnergy := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_energy d epsilon he u du U hC7
  have hMinimal := Wiener.Resolutivity.Obstacle.c11C9_map_exists₂
    (fun _ _ hData => Wiener.Resolutivity.Obstacle.c11C9_drop_energy_fields hData) hEnergy
  have hCapOut := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_capped_penalty_step2_joint d epsilon he
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d) u hMinimal
  have hBarrier := Wiener.Resolutivity.Obstacle.c11C9_ae_transport (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d) hCapOut.1
  have hCap := Wiener.Resolutivity.Obstacle.c11C9_ae_transport (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d) hCapOut.2
  have hRpos : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Lp.posPart R y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := by
    filter_upwards [hR.2.1, hR.2.2.2.2.2.2.2.1] with y hr hp
    exact hp.trans (congrArg (fun z : ℝ => max z 0) hr)
  have hBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (0 ≤ mu y ∧ mu y ≤ Lp.posPart R y) ∧
      (-epsilon * Lp.posPart R y ≤ mu y *
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) ∧
        mu y * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) ≤ 0) := by
    filter_upwards [hCap, hMu, hRpos] with y hc hm hr
    exact Wiener.Resolutivity.Obstacle.c11C9_cap_transfer epsilon
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) (mu y)
      (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y))
      (max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) (Lp.posPart R y) hm hr hc
  have hC9 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d epsilon u mu R := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data
    exact ⟨hBarrier, hBounds.mono (fun _ h => h.1), hBounds.mono (fun _ h => h.2)⟩
  exact ⟨hC9, hEnergy⟩

end Wiener.Resolutivity.Obstacle
end

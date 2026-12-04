/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentRNMapIdentity
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TransportCappedEvolution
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
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C10_RN {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hSource : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full d) :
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
    let C10Bound : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        (ℝ → d.H) →
        Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
        Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → Prop :=
      fun C u du U xi mu =>
        (⨆ t : Set.Icc (0 : ℝ) d.T, ‖U t.1‖) +
          ‖u‖ + ‖du‖ + ‖xi‖ + ‖mu‖ ≤ C
    let C10Full : Prop :=
      ∃ C : ℝ, ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ 1 →
        ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
          (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
          (U : ℝ → d.H)
          (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
          (mu : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
          C7Data epsilon u du U →
          ((xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
            fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) →
          ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
            fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (Pmap u y - d.psiExtension y)) →
          C10Bound C u du U xi mu
    C10Full := by
  intro Pmap hGrad Gmap C7Data C10Bound C10Full
  have hMaps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_RN_map_agreement d
  have h := hSource
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full at h
  refine ⟨Classical.choose h, ?_⟩
  intro e he he1 u du U xi mu h7 hx hm
  have h7Source := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C7_from_RN d e u du U h7
  have hxSource : (xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y) := by
    filter_upwards [hx, hMaps.2 u] with y hxy hg
    exact hxy.trans (congrArg (fun a : PParabolic.HilbertVec n =>
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y a) hg.symm)
  have hmSource : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta e (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) := by
    filter_upwards [hm, hMaps.1 u] with y hmy hp
    exact hmy.trans (congrArg (fun a : ℝ =>
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta e (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (a - d.psiExtension y)) hp.symm)
  exact (Classical.choose_spec h) e he he1 u du U xi mu h7Source hxSource hmSource
end Wiener.Resolutivity.Obstacle
end

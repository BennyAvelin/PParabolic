/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.CommonSubsequence
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SourcePlanFixedWitnessStatement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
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
    ∀ (_hC10 : C10Full)
      (epsilon : ℕ → ℝ)
      (_hepsilon_pos : ∀ k, 0 < epsilon k)
      (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
      (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (U : ℕ → ℝ → d.H)
      (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (mu : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (_hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
      (_hXi : ∀ k,
        (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
          fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap (u k) y))
      (_hMu : ∀ k,
        (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
          fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pmap (u k) y - d.psiExtension y))
      (_hC7 : ∀ k, C7Data (epsilon k) (u k) (du k) (U k))
      (_hC9 : ∀ k, C7Data (epsilon k) (u k) (du k) (U k) →
        C9Data (epsilon k) (u k) (mu k) R),
    ∀ (uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (σ : ℕ → ℕ),
      (StrictMono σ ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (du (σ k))) atTop (𝓝 (L duLimit))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (σ k))) atTop (𝓝 (L xiLimit))) ∧
      0 ≤ muLimit ∧ muLimit ≤ Lp.posPart R ∧
      (∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (σ k) y * v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
          atTop (𝓝 (∫ y, muLimit y * v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))))) →
      (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duLimit t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∃ ULimit : ℝ → d.H,
      ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U (σ k) t)) atTop (𝓝 (L (ULimit t)))))
end Wiener.Resolutivity.Obstacle
end

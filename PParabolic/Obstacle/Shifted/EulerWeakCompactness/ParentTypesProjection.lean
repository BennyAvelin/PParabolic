/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.StepOneGrouped
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Joint
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointObstacleBarrier
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakStarConversion
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentEquation
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentPlanLiteral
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


@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))) ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace d)

@[irreducible] public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)

@[irreducible] public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  Classical.choose (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d))

@[irreducible] public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) → (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) → (ℝ → d.H) → Prop :=
  fun epsilon u du U =>
    ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ v : (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      (∫ t, du t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y))
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) *
              PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y) ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))

@[irreducible] public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → Prop :=
  fun epsilon u mu R =>
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y ≥ d.psiExtension y - epsilon) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ Lp.posPart R y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -epsilon * Lp.posPart R y ≤
        mu y * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) ∧
      mu y * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y) ≤ 0)

@[irreducible] public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  let C10Bound : ℝ → (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) → (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) → (ℝ → d.H) →
      Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → Prop :=
    fun C u du U xi mu =>
      (⨆ t : Set.Icc (0 : ℝ) d.T, ‖U t.1‖) + ‖u‖ + ‖du‖ + ‖xi‖ + ‖mu‖ ≤ C
  ∃ C : ℝ, ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ 1 →
    ∀ (u : (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) (du : (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) (U : ℝ → d.H)
      (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (mu : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U →
      ((xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d u y)) →
      ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d u y - d.psiExtension y)) →
      C10Bound C u du U xi mu

public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) (du : ℕ → (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T))
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) (duLimit : (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T))
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ) : Prop :=
  StrictMono sigma ∧
  (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T), Tendsto (fun k => L (u (sigma k))) atTop (𝓝 (L uLimit))) ∧
  (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T), Tendsto (fun k => L (du (sigma k))) atTop (𝓝 (L duLimit))) ∧
  (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    Tendsto (fun k => L (xi (sigma k))) atTop (𝓝 (L xiLimit))) ∧
  0 ≤ muLimit ∧ muLimit ≤ Lp.posPart R ∧
  (∀ v : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    Tendsto (fun k => ∫ y, mu (sigma k) y * v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      atTop (𝓝 (∫ y, muLimit y * v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))))


public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentPlanFixedWitnessStatement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SourcePlanFixedWitnessStatement d
public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step2_complete_input_type {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentPlanFixedWitnessStatement d
public theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_step2_type_identity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step2_complete_input_type d = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11SourcePlanFixedWitnessStatement d := rfl

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

@[irreducible] public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
      (∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x) ∧
      (∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x) ∧
      ∃ uLimit : d.X, ∃ duLimit : d.XStar,
      ∃ xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ∃ muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∃ sigma : ℕ → ℕ,
        StrictMono sigma ∧
        (∀ L : StrongDual ℝ d.X,
          Tendsto (fun k => L (u (sigma k))) atTop (𝓝 (L uLimit))) ∧
        (∀ L : StrongDual ℝ d.XStar,
          Tendsto (fun k => L (du (sigma k))) atTop (𝓝 (L duLimit))) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
          Tendsto (fun k => L (xi (sigma k))) atTop (𝓝 (L xiLimit))) ∧
        (∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
          Tendsto (fun k => ∫ y, mu (sigma k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
            atTop (𝓝 (∫ y, muLimit y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
        ∃ ULimit : ℝ → d.H,
          ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
            ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
          (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
            Tendsto (fun k => L (U (sigma k) t)) atTop (𝓝 (L (ULimit t)))) ∧
          (∀ (w : d.V) (φ : ℝ → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
            (∫ t, duLimit t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
              -(∫ t, inner ℝ
                (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
                deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
          (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d uLimit y ≥ d.psiExtension y) ∧
          (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
            0 ≤ muLimit y ∧ muLimit y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
          (∀ w : d.X,
            (∫ t, duLimit t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
              ∫ y, inner ℝ ((xiLimit : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y)
                (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + ((muLimit : PParabolic.Space n × ℝ → ℝ) y)) *
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)


end Wiener.Resolutivity.Obstacle
end

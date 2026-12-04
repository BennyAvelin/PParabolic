/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.ComposeEnergyBounds
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.JointObstacleLevelTest
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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
attribute [local irreducible] PParabolic.MixedGraph
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXAdd d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXAdd d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXSpace d)

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance ℝ
    (inferInstance : NormedField ℝ) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c12C12ParentSourceXStarSpace d)



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_penalty_product_energy_source
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hPsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (_hGsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, G v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
    (hRho : ∀ k, (rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)))
    (hC7 : ∀ k, ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y-d.psiExtension y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC11 :
      (∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L (du k)) atTop (𝓝 (L du₀))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi k)) atTop (𝓝 (L xi₀))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, rho k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U k t)) atTop (𝓝 (L (U₀ t)))) ∧
      ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ w : d.X,
        (∫ t, du₀.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (xi₀ y) (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∃ h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => rho k y * (P (u k) y-d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧
        Tendsto (fun k => epsilon k * ‖h₁‖) atTop (𝓝 0) ∧
        Tendsto (fun k => ‖g k‖) atTop (𝓝 0)) ∧
    Filter.limsup (fun k => ∫ y, inner ℝ (xi k y)
      (G (u k) y-G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0 := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_penalty_product_energy d P G _hPsource _hGsource epsilon hepsilon
    _hepsilon_zero u du U xi rho u₀ du₀ U₀ xi₀ rho₀ hXi hRho hC7
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C9_step1_joint d P G _hPsource _hGsource epsilon hepsilon u du U) hC11

end Wiener.Resolutivity.Obstacle
end

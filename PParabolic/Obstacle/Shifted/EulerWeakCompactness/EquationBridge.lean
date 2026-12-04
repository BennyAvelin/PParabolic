/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.EquationBridgeIntegrability
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11EqXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11EqXStarNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11EqXStarNormedSpace {n : ℕ} {p : PParabolic.Exponent}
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11EqXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11EqXStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11EqXStarNormedSpace d)

private def c11ParentC10RawEquation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ v : d.X,
    (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private theorem c11ParentScalarCombine (T A B C D E F Q R : ℝ)
    (hA : A = C) (hB : B = D) (hQ : R = Q)
    (hJoin : F = C + D) (hInt : E = F) (hSource : T + E = Q) :
    T + A + B = R := by
  calc
      T + A + B = T + C + D := by rw [hA, hB]
      _ = T + (C + D) := by rw [← add_assoc]
      _ = T + F := congrArg (fun z : ℝ => T + z) hJoin.symm
      _ = T + E := congrArg (fun z : ℝ => T + z) hInt.symm
      _ = Q := hSource
      _ = R := hQ.symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentC10RawEquation_of_C7 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U)
    (hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (hq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (fun y => d.q y))
    (hPsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
    (hGsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x)
    (hFsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) :
    ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  classical
  let Pmap := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d
  let Gmap := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hC7
  have hSourceEquation := hC7.2.2.2.2
  have hGradAE : ∀ w : d.X,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => Gmap w y := by
    intro w
    exact Lp.ext_iff.mp
      (@PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity n p d Gmap hGsections w).symm
  have hFluxAE : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u
  have hValueAE (w : d.X) : (F w : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (Pmap w : PParabolic.Space n × ℝ → ℝ) :=
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections n p d w (F w) (Pmap w)
      (hFsections w) (hPsections w)
  have hFluxTerm (v : d.X) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_flux_integral_identity d Gmap u v hFluxAE hGradAE
  have hPenaltyTerm (v : d.X) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_penalty_integral_identity d epsilon h F Pmap u v hcoeff
      (hValueAE u) (hValueAE v)
  have hQTerm (v : d.X) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_q_integral_identity d F Pmap v hq (hValueAE v)
  intro v
  let T : ℝ := ∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let A : ℝ := ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let B : ℝ := ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
    (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let C : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
    (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let D : ℝ := ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
    (Pmap u y - d.psiExtension y) * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let E : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
    (Gmap v y) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (Pmap u y - d.psiExtension y) * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let Q : ℝ := ∫ y, d.q y * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let R : ℝ := ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hA : A = C := hFluxTerm v
  have hB : B = D := hPenaltyTerm v
  have hQ : R = Q := hQTerm v
  have hInt : E = C + D := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_canonical_integral_split d epsilon he u v
  have hSource : T + E = Q := by
    dsimp [T, E, Q]
    exact hSourceEquation v
  have hCombined := Wiener.Resolutivity.Obstacle.c11ParentScalarCombine T A B C D E (C + D) Q R
    hA hB hQ rfl hInt hSource
  change T + A + B = R
  exact hCombined

end Wiener.Resolutivity.Obstacle
end

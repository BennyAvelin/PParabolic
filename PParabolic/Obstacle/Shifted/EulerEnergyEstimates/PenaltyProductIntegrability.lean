/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationEvidenceXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationEvidenceXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationEvidenceXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2EquationEvidenceXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_gradient_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hGradEq : ∀ w : d.X, Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w) :
    ∀ w : d.X,
      (Gmap w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by
  intro w
  exact Lp.ext_iff.mp (hGradEq w)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_value_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (hFV : F = Vmap) :
    (F u : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (Vmap u : PParabolic.Space n × ℝ → ℝ) :=
  Lp.ext_iff.mp (congrArg (fun L => L u) hFV)

private theorem cDataC10_step2_beta_pointwise {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (h : PParabolic.Space n × ℝ → ℝ)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (u : d.X) (y : PParabolic.Space n × ℝ)
    (hyCoeff : h y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (hyFu : F u y = Vmap u y) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) := by
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) =
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
          min (max (-(Vmap u y - d.psiExtension y)) 0 / epsilon) 1 := rfl
    _ = -h y * min (max (-(F u y - d.psiExtension y)) 0 / epsilon) 1 := by
      have hpair : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y,
          Vmap u y - d.psiExtension y) = (h y, F u y - d.psiExtension y) :=
        Prod.ext hyCoeff.symm (congrArg (fun z : ℝ => z - d.psiExtension y) hyFu.symm)
      simpa only [Prod.fst, Prod.snd] using
        congrArg (fun z : ℝ × ℝ =>
          -z.1 * min (max (-z.2) 0 / epsilon) 1) hpair
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) :=
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source epsilon h y _).symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_penalty_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (h : PParabolic.Space n × ℝ → ℝ)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (u : d.X)
    (hCoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (hFV : F = Vmap) :
    ∀ v : d.X,
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y) := by
  have hFu := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_value_ae d F Vmap u hFV
  intro v
  have hFv := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_value_ae d F Vmap v hFV
  filter_upwards [hCoeff, hFu, hFv] with y hyCoeff hyFu hyFv
  have hPenalty := Wiener.Resolutivity.Obstacle.cDataC10_step2_beta_pointwise d h F Vmap epsilon u y
    hyCoeff hyFu
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * Vmap v y :=
          congrArg (fun z : ℝ => z * Vmap v y) hPenalty
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y :=
          congrArg (fun z : ℝ =>
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * z) hyFv.symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_cappedPenalty_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (u : d.X) :
    let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
    let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
    MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
      ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  classical
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hFSpec := Classical.choose_spec
    (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hBetaSpec := (hFSpec.2.2 epsilon he).2
  have hPenaltyData := (Classical.choose_spec hBetaSpec).1 u
  let betaLp : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose hPenaltyData
  have hBetaLp :
      ((betaLp : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) :=
    (Classical.choose_spec hPenaltyData).1
  change MemLp
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
    ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  apply (memLp_congr_ae hBetaLp.symm).mpr
  exact Lp.memLp betaLp

end Wiener.Resolutivity.Obstacle
end

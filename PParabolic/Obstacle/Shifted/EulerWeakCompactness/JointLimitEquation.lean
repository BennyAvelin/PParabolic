/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.LocallyConvex.Separation

import PParabolic.Obstacle.Shifted.EulerWeakCompactness.PreservationOfObstacleBarrier
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Limit passage for jointly measurable product representatives. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5EquationCDataXStarNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5EquationCDataXStarNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))) ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5EquationCDataXStarModule
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ
    (Lp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5EquationCDataXStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5EquationCDataXStarNormedSpace d)


private theorem c11_add_add_eq_sub {a b c d : ℝ} (h : a + b + c = d) :
    a + b = d - c := by
  calc
    a + b = (a + b + c) - c := (add_sub_cancel_right (a + b) c).symm
    _ = d - c := congrArg (fun z : ℝ => z - c) h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_joint_equation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (qFun : PParabolic.Space n × ℝ → ℝ) (Pfun : d.X → PParabolic.Space n × ℝ → ℝ)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hqFun : qFun =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ))
    (hPfun : ∀ w, (P w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Pfun w)
    (hGfun : ∀ w, (G w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Gfun w)
    (hC7eq : ∀ k (w : d.X),
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (uk k) y - d.psiExtension y) * P w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ k (w : d.X),
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
          (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        (∫ y, qFun y * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pfun (uk k) y - d.psiExtension y)) * Pfun w y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  intro k w
  have hC10Uk := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d (epsilon k)
    (hepsilon k) (P (uk k)) (G (uk k))
  have hFluxInt : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hC10Uk.1 (Lp.memLp (G w))
  have hBetaEq : (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d (epsilon k) y
      (P (uk k) y - d.psiExtension y)) =ᵐ[μ]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uk k) y - d.psiExtension y) := by
    filter_upwards with y
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerResidual]
      using (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uk k) y - d.psiExtension y)).symm
  have hBetaLp : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (uk k) y - d.psiExtension y)) ∞ μ :=
    (memLp_congr_ae hBetaEq).mp hC10Uk.2.1
  have hPenaltyInt : Integrable (fun y =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uk k) y - d.psiExtension y) * P w y) μ :=
    (hBetaLp.mono_exponent (show p.dual.q ≤ ∞ from le_top)).integrable_mul
      (Lp.memLp (P w))
  have hSplit := integral_add hFluxInt hPenaltyInt
  have hC7Source :
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (G (uk k) y)) (G w y) ∂μ +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (uk k) y - d.psiExtension y) * P w y ∂μ =
        ∫ y, d.q y * P w y ∂μ := by
    calc
      _ = (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (G (uk k) y)) (G w y) ∂μ +
            ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (uk k) y - d.psiExtension y) * P w y ∂μ) :=
        add_assoc _ _ _
      _ = (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (G (uk k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (uk k) y - d.psiExtension y) * P w y) ∂μ :=
        congrArg _ hSplit.symm
      _ = ∫ y, d.q y * P w y ∂μ := hC7eq k w
  have hFluxRep :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (Gfun (uk k) y)) (Gfun w y) ∂μ) =
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (G (uk k) y)) (G w y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hGfun (uk k), hGfun w] with y hgu hgw
    exact (congrArg₂ (fun (a b : PParabolic.HilbertVec n) =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y a) b) hgu hgw).symm
  have hPenaltyRep :
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (Pfun (uk k) y - d.psiExtension y) * Pfun w y ∂μ) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uk k) y - d.psiExtension y) * P w y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hPfun (uk k), hPfun w] with y hpu hpw
    exact (congrArg₂ (fun (a b : ℝ) =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (a - d.psiExtension y) * b) hpu hpw).symm
  have hQRep :
      (∫ y, qFun y * Pfun w y ∂μ) = ∫ y, d.q y * P w y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hqFun, hPfun w] with y hq' hpw
    exact congrArg₂ (fun (a b : ℝ) => a * b) hq' hpw.symm
  have hNegativeRep :
      (∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pfun (uk k) y - d.psiExtension y)) * Pfun w y ∂μ) =
        -(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pfun (uk k) y - d.psiExtension y) * Pfun w y ∂μ) := by
    calc
      _ = ∫ y, -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pfun (uk k) y - d.psiExtension y) * Pfun w y) ∂μ := by
            apply integral_congr_ae
            filter_upwards with y
            ring
      _ = -(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pfun (uk k) y - d.psiExtension y) * Pfun w y ∂μ) := integral_neg _
  have hJoint :
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (Gfun (uk k) y)) (Gfun w y) ∂μ =
      (∫ y, qFun y * Pfun w y ∂μ) +
        ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pfun (uk k) y - d.psiExtension y)) * Pfun w y ∂μ := by
    calc
      _ = (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (G (uk k) y)) (G w y) ∂μ := congrArg _ hFluxRep
      _ = (∫ y, d.q y * P w y ∂μ) -
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (uk k) y - d.psiExtension y) * P w y ∂μ :=
            Wiener.Resolutivity.Obstacle.c11_add_add_eq_sub hC7Source
      _ = (∫ y, qFun y * Pfun w y ∂μ) +
          ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pfun (uk k) y - d.psiExtension y)) * Pfun w y ∂μ := by
            calc
              _ = (∫ y, d.q y * P w y ∂μ) +
                  (-(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
                    (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                    (P (uk k) y - d.psiExtension y) * P w y ∂μ)) :=
                    sub_eq_add_neg _ _
              _ = (∫ y, qFun y * Pfun w y ∂μ) +
                  (-(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
                    (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                    (Pfun (uk k) y - d.psiExtension y) * Pfun w y ∂μ)) :=
                    congrArg₂ (fun (a b : ℝ) => a + (-b))
                      hQRep.symm hPenaltyRep.symm
              _ = (∫ y, qFun y * Pfun w y ∂μ) +
                    ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
                      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                      (Pfun (uk k) y - d.psiExtension y)) * Pfun w y ∂μ :=
                    congrArg _ hNegativeRep.symm
  exact hJoint

private theorem c11_step3_flux_pairing_tendsto
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi_k : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiFun : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hxiFun : (xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiFun)
    (hGfun : ∀ w, (G w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Gfun w)
    (hStep1Xi : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xi_k k)) atTop (𝓝 (L xi)))
    (w : d.X) :
    Tendsto (fun k => ∫ y, inner ℝ (xi_k k y) (Gfun w y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
      (𝓝 (∫ y, inner ℝ (xiFun y) (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let FL := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  have hFlimBase : Tendsto
      (fun k => ∫ y, inner ℝ (xi_k k y) (G w y) ∂μ) atTop
      (𝓝 (∫ y, inner ℝ (xi y) (G w y) ∂μ)) := by
    have h := hStep1Xi (FL.flip (G w))
    simpa only [FL, ContinuousLinearMap.flip_apply,
      PParabolic.Analysis.Internal.fluxLpPairing_apply] using h
  have hTestEq : (∫ y, inner ℝ (xi y) (G w y) ∂μ) =
      ∫ y, inner ℝ (xiFun y) (Gfun w y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hxiFun, hGfun w] with y hxi' hG'
    exact congrArg₂ (inner ℝ) hxi' hG'
  have hSeqEq : (fun k => ∫ y, inner ℝ (xi_k k y) (G w y) ∂μ) =ᶠ[atTop]
      fun k => ∫ y, inner ℝ (xi_k k y) (Gfun w y) ∂μ := by
    filter_upwards with k
    apply integral_congr_ae
    filter_upwards [hGfun w] with y hy
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ (xi_k k y) z) hy
  have htmp := hFlimBase.congr' hSeqEq
  rw [hTestEq] at htmp
  exact htmp

private theorem c11_step3_sequence_equation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (xi_k : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu_k : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (qFun : PParabolic.Space n × ℝ → ℝ) (Pfun : d.X → PParabolic.Space n × ℝ → ℝ)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hxi : ∀ k, (xi_k k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
    (hmu : ∀ k, (mu_k k : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (Pfun (uk k) y - d.psiExtension y))
    (hJoint : ∀ k (w : d.X),
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
          (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        (∫ y, qFun y * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pfun (uk k) y - d.psiExtension y)) * Pfun w y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (k : ℕ) (w : d.X) :
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xi_k k y) (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      (∫ y, qFun y * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, mu_k k y * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hFluxPair : (∫ y, inner ℝ (xi_k k y) (Gfun w y) ∂μ) =
      ∫ y, inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y)) (Gfun w y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hxi k] with y hy
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (Gfun w y)) hy
  have hMuPair : (∫ y, mu_k k y * Pfun w y ∂μ) =
      ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (Pfun (uk k) y - d.psiExtension y)) * Pfun w y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmu k] with y hy
    exact congrArg (fun z : ℝ => z * Pfun w y) hy
  have h := hJoint k w
  calc
    _ = (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
          (Gfun w y) ∂μ := congrArg _ hFluxPair
    _ = (∫ y, qFun y * Pfun w y ∂μ) +
        ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (Pfun (uk k) y - d.psiExtension y)) * Pfun w y ∂μ := h
    _ = (∫ y, qFun y * Pfun w y ∂μ) +
          ∫ y, mu_k k y * Pfun w y ∂μ := congrArg _ hMuPair.symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_limit_equation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (xi_k : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu_k : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (du : Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (qFun : PParabolic.Space n × ℝ → ℝ)
    (xiFun : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (muFun : PParabolic.Space n × ℝ → ℝ)
    (Pfun : d.X → PParabolic.Space n × ℝ → ℝ)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hqFun : qFun =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ))
    (hxiFun : (xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiFun)
    (hmuFun : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] muFun)
    (hPfun : ∀ w, (P w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Pfun w)
    (hGfun : ∀ w, (G w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Gfun w)
    (hStep1Du : ∀ L : StrongDual ℝ
        (Lp (StrongDual ℝ
          (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure d.T)),
      Tendsto (fun k => L (duk k)) atTop (𝓝 (L du)))
    (hStep1Xi : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xi_k k)) atTop (𝓝 (L xi)))
    (hStep1Mu : ∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      Tendsto (fun k => ∫ y, mu_k k y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, muFun y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)))
    (hxi : ∀ k, (xi_k k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
    (hmu : ∀ k, (mu_k k : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (Pfun (uk k) y - d.psiExtension y))
    (hJoint : ∀ k (w : d.X),
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
          (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        (∫ y, qFun y * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
          ∫ y, (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pfun (uk k) y - d.psiExtension y)) * Pfun w y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ w : d.X,
      (∫ t, du t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xiFun y) (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (qFun y + muFun y) * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  intro w
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hTargetMem : MemLp (Pfun w) 1 μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_memLp_one_of_ae_eq (hPfun w) (Lp.memLp (P w))
      (le_of_lt p.q_one_lt)
  have hDlim : Tendsto
      (fun k => ∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) atTop
      (𝓝 (∫ t, du t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_cData_dual_pairing_weak_limit d w duk du hStep1Du
  have hFlim := Wiener.Resolutivity.Obstacle.c11_step3_flux_pairing_tendsto d G xi_k xi xiFun Gfun
    hxiFun hGfun hStep1Xi w
  have hMlim : Tendsto
      (fun k => ∫ y, mu_k k y * Pfun w y ∂μ) atTop
      (𝓝 (∫ y, muFun y * Pfun w y ∂μ)) := hStep1Mu (Pfun w) hTargetMem
  let left := fun k : ℕ =>
    (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (xi_k k y) (Gfun w y) ∂μ
  let right := fun k : ℕ =>
    (∫ y, qFun y * Pfun w y ∂μ) + ∫ y, mu_k k y * Pfun w y ∂μ
  have hleft : Tendsto left atTop (𝓝
      ((∫ t, du t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xiFun y) (Gfun w y) ∂μ)) := by
    exact hDlim.add hFlim
  have hright : Tendsto right atTop (𝓝
      ((∫ y, qFun y * Pfun w y ∂μ) + ∫ y, muFun y * Pfun w y ∂μ)) := by
    exact tendsto_const_nhds.add hMlim
  /- The source variational identity is rewritten using the jointly measurable product
     representatives. This derives the product equation
     from the source equation and the representative identifications. -/
  have hEq : ∀ k, left k = right k := by
    intro k
    change
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xi_k k y) (Gfun w y) ∂μ =
      (∫ y, qFun y * Pfun w y ∂μ) +
        ∫ y, mu_k k y * Pfun w y ∂μ
    exact Wiener.Resolutivity.Obstacle.c11_step3_sequence_equation d epsilon uk duk xi_k mu_k
      qFun Pfun Gfun hxi hmu hJoint k w
  have hleft' : Tendsto left atTop (𝓝
      ((∫ y, qFun y * Pfun w y ∂μ) + ∫ y, muFun y * Pfun w y ∂μ)) := by
    exact hright.congr' (Filter.Eventually.of_forall fun k => (hEq k).symm)
  have hsum := tendsto_nhds_unique hleft hleft'
  have hqSource := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d (epsilon 0) (hepsilon 0)
    (P w) (G w)).2.2.2.1
  have hqFunInt : Integrable (fun y => qFun y * Pfun w y) μ := by
    apply hqSource.congr
    filter_upwards [hqFun, hPfun w] with y hq' hp'
    calc
      d.q y * P w y = d.q y * Pfun w y :=
        congrArg (fun z : ℝ => d.q y * z) hp'
      _ = qFun y * Pfun w y :=
        congrArg (fun z : ℝ => z * Pfun w y) hq'.symm
  have hmuDual : MemLp (mu : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    (Lp.memLp mu).mono_exponent (show p.dual.q ≤ ∞ from le_top)
  have hmuSourcePair : Integrable (fun y => mu y * P w y) μ :=
    hmuDual.integrable_mul (Lp.memLp (P w))
  have hmuFunInt : Integrable (fun y => muFun y * Pfun w y) μ := by
    apply hmuSourcePair.congr
    filter_upwards [hmuFun, hPfun w] with y hm' hp'
    exact congrArg₂ (fun (a b : ℝ) => a * b) hm' hp'
  have hsum' : (∫ t, du t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (xiFun y) (Gfun w y) ∂μ =
      ∫ y, (qFun y + muFun y) * Pfun w y ∂μ := by
    calc
      _ = (∫ y, qFun y * Pfun w y ∂μ) +
          ∫ y, muFun y * Pfun w y ∂μ := hsum
      _ = ∫ y, (qFun y * Pfun w y + muFun y * Pfun w y) ∂μ :=
        (integral_add hqFunInt hmuFunInt).symm
      _ = ∫ y, (qFun y + muFun y) * Pfun w y ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        ring
  exact hsum'

end Wiener.Resolutivity.Obstacle

end

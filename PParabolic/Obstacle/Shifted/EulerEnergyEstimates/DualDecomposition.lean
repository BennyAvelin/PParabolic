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
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PairInjective
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompTimeFinite (T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10DualDecompProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_dual_decomposition
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (u : d.X) (du Qdual reaction Fdual : d.XStar)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hmuAE : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hqPair : ∀ v : d.X,
      (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hreactionPair : ∀ v : d.X,
      (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hfluxPair : ∀ v : d.X,
      (∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hIQ : ∀ v : d.X, Integrable
      (fun t => Qdual.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hIR : ∀ v : d.X, Integrable
      (fun t => reaction.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hIF : ∀ v : d.X, Integrable
      (fun t => Fdual.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    du = Qdual + reaction + -Fdual := by
  let target : d.XStar := Qdual + reaction + -Fdual
  have hTargetPair (v : d.X) :
      (∫ t, target.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
          ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    have htargetPairAE : (fun t => target.val t (v.val t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] fun t =>
          Qdual.val t (v.val t) + reaction.val t (v.val t) - Fdual.val t (v.val t) := by
      filter_upwards [Lp.coeFn_add Qdual reaction, Lp.coeFn_neg Fdual,
        Lp.coeFn_add (Qdual + reaction) (-Fdual)] with t hadd hneg hadd2
      have haddPair : (Qdual + reaction).val t (v.val t) =
          Qdual.val t (v.val t) + reaction.val t (v.val t) := by
        simpa only [Pi.add_apply, add_apply] using
          congrArg (fun z : StrongDual ℝ d.V => z (v.val t)) hadd
      have hnegPair : (-Fdual).val t (v.val t) =
          -(Fdual.val t (v.val t)) := by
        simpa only [Pi.neg_apply, neg_apply] using
          congrArg (fun z : StrongDual ℝ d.V => z (v.val t)) hneg
      calc
        target.val t (v.val t) =
            ((Qdual + reaction).val t + (-Fdual).val t) (v.val t) :=
              congrArg (fun z : StrongDual ℝ d.V => z (v.val t)) hadd2
        _ = (Qdual + reaction).val t (v.val t) + (-Fdual).val t (v.val t) :=
          by simp only [add_apply]
        _ = Qdual.val t (v.val t) + reaction.val t (v.val t) -
            Fdual.val t (v.val t) := by
          simpa only [sub_eq_add_neg] using
            congrArg₂ (fun a b : ℝ => a + b) haddPair hnegPair
    calc
      _ = ∫ t, Qdual.val t (v.val t) + reaction.val t (v.val t) -
          Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := integral_congr_ae htargetPairAE
      _ = _ := by
        calc
          _ = (∫ t, Qdual.val t (v.val t) + reaction.val t (v.val t)
                ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
                ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
              integral_sub ((hIQ v).add (hIR v)) (hIF v)
          _ = _ := congrArg (fun z : ℝ => z -
              ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
            (integral_add (hIQ v) (hIR v))
  have hPairTarget (v : d.X) :
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t, target.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    have hmuPair :
        (∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          -∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
            (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      have hprod : (fun y => mu y * F v y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
            (F u y - d.psiExtension y) * F v y) := by
        filter_upwards [hmuAE] with y hy
        calc
          mu y * F v y = (-PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
              (F u y - d.psiExtension y)) * F v y :=
            congrArg (fun z : ℝ => z * F v y) hy
          _ = -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
              (F u y - d.psiExtension y) * F v y) := neg_mul _ _
      calc
        _ = ∫ y, -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
            (F u y - d.psiExtension y) * F v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
              integral_congr_ae hprod
        _ = _ := integral_neg (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
          (F u y - d.psiExtension y) * F v y)
    calc
      _ = (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
            (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
          ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        linarith [hEquation v]
      _ = (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
          ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
        have hqEq := (hqPair v).symm
        have hfluxEq := (hfluxPair v).symm
        have hreactionEq := (hreactionPair v).trans hmuPair
        calc
          _ = (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
              ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
                (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
                congrArg (fun z : ℝ => z -
                  ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                    (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
                  ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
                    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hqEq
          _ = (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
              ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
              ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
                congrArg (fun z : ℝ =>
                  (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
                  ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                    (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d - z) hfluxEq
          _ = _ := by
            calc
              _ = (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
                  (-(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
                    (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) -
                  ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by ring
              _ = _ := congrArg (fun z : ℝ =>
                  (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z -
                  ∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) hreactionEq.symm
      _ = ∫ t, target.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := (hTargetPair v).symm
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeDual_pairing_injective d du target hPairTarget


end Wiener.Resolutivity.Obstacle
end

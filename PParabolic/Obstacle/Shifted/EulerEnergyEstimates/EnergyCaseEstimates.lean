/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Reaction
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ReactionCore
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.DualDecomposition
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PairInjective
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxPairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.DivergencePairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.QPairing
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxUniform
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseTimeFinite (T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2CaseProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance

private theorem cDataC10_step2_case_q_pairing
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        hD (u.val t) x)
    (qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ))
    (v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (D := d.D) hD d.T) :
    (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t (v.val t)
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  calc
    _ = ∫ y, qLp y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
      @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceA6TimeDual_pairing_to_product n p d.D
        hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d) qLp hqRep v (F v) (hF v)
    _ = ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      apply integral_congr_ae
      filter_upwards [hqRep] with y hy
      exact congrArg (fun z : ℝ => z * F v y) hy

private theorem cDataC10_step2_case_pairing_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D) (v : d.X) (g : d.XStar) :
    Integrable (fun t => g.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let _ : CompleteSpace (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD
  exact (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
    (PParabolic.FunctionSpaces.timeMeasure d.T) p.q p.dual.q v g).1

private theorem cDataC10_step2_caseFluxBound
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (Kflux : ℝ)
    (hFluxWitness : ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧ ‖flux‖ ≤ Kflux) :
    ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ≤ Kflux := by
  obtain ⟨flux, hfluxAE, hfluxNorm⟩ := hFluxWitness
  have hfluxEq : flux = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u := Lp.ext
    (hfluxAE.trans (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u).symm)
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u, by
    rw [← hfluxEq]
    exact hfluxNorm⟩

private theorem cDataC10_step2_caseReaction
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hh : MemLp h ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (he : 0 < epsilon)
    (B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hBpair : ∀ u, ∃ g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T g
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u)))
    (hBformula : ∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (B u) t (v.val t)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (u : d.X) :
    ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ reaction : d.XStar,
      ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      (∀ v : d.X,
        (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ‖mu‖ ≤ ‖hh.toLp h‖ ∧
      ‖reaction‖ ≤
        (d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ))) *
          ‖hh.toLp h‖ := by
  let hGData := hBpair u
  let g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose hGData
  have hGSpec := Classical.choose_spec hGData
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_reaction_of_witness n p d h F hh epsilon he u B g
    hGSpec.1 hGSpec.2 (fun v => hBformula u v)

private theorem cDataC10_step2_caseDecomposition
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        hD (u.val t) x)
    (qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ))
    (epsilon : ℝ) (u : d.X) (du : d.XStar)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (reaction : d.XStar)
    (hmuAE : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
    (hreactionPair : ∀ v : d.X,
      (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    du = (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : d.XStar) +
      reaction - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) := by
  let μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let Qdual : d.XStar :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)
  let Fdual : d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)
  have hqPair (v : d.X) :
      (∫ t, Qdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂μν :=
    cDataC10_step2_case_q_pairing d hD F hF qLp hqRep v
  have hfluxPair (v : d.X) :
      (∫ t, Fdual.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂μν :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual_pairing d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) v
  have hIQ (v : d.X) : Integrable
      (fun t => Qdual.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    cDataC10_step2_case_pairing_integrable d hD v Qdual
  have hIR (v : d.X) : Integrable
      (fun t => reaction.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    cDataC10_step2_case_pairing_integrable d hD v reaction
  have hIF (v : d.X) : Integrable
      (fun t => Fdual.val t (v.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    cDataC10_step2_case_pairing_integrable d hD v Fdual
  simpa only [sub_eq_add_neg] using
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_dual_decomposition d h F epsilon u du Qdual reaction
      Fdual mu hmuAE hEquation hqPair hreactionPair hfluxPair hIQ hIR hIF

private theorem cDataC10_step2_caseComponents
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x)
    (hh : MemLp h ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ))
    (epsilon : ℝ) (he : 0 < epsilon)
    (B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD d.T)
    (hBpair : ∀ u, ∃ g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (B u)))
    (hBformula : ∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (B u) t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (u : d.X) (du : d.XStar)
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (Kflux Kmu Kreact Kq Kdiv : ℝ)
    (hFluxWitness : ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧ ‖flux‖ ≤ Kflux)
    (hKmu : ‖hh.toLp h‖ ≤ Kmu)
    (hKreact : Kreact =
      (d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ))) * Kmu)
    (hQNorm : ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ Kq)
    (hKdiv : 0 ≤ Kdiv)
    (hDivBound : ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ Kdiv * ‖flux‖) :
    ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ reaction : d.XStar,
      ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      (∀ v : d.X,
        (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ‖mu‖ ≤ ‖hh.toLp h‖ ∧
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
      du = (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : d.XStar) + reaction -
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ≤ Kflux ∧
      ‖mu‖ ≤ Kmu ∧
      ‖reaction‖ ≤ Kreact ∧
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ Kq ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)‖ ≤ Kdiv * Kflux := by
  let hFluxWitness' := hFluxWitness
  have hFluxBounds := cDataC10_step2_caseFluxBound d u Kflux hFluxWitness'
  let hReactionData := cDataC10_step2_caseReaction d h F hh epsilon he B
    hBpair hBformula u
  let mu := Classical.choose hReactionData
  have hReactionExist := Classical.choose_spec hReactionData
  let reaction := Classical.choose hReactionExist
  have hReactionSpec := Classical.choose_spec hReactionExist
  have hmuAE := hReactionSpec.1
  have hreactionPair := hReactionSpec.2.1
  have hmuNormRaw := hReactionSpec.2.2.1
  have hreactionNormRaw := hReactionSpec.2.2.2
  have hmuNorm : ‖mu‖ ≤ Kmu := hmuNormRaw.trans hKmu
  let hA6factor : ℝ := d.T ^ (1 / p.dual.q.toReal) *
      (volume d.D).toReal ^ (1 / (2 : ℝ))
  have hA6factor_nonneg : 0 ≤ hA6factor := by
    dsimp [hA6factor]
    exact mul_nonneg
      (Real.rpow_nonneg (le_of_lt d.T_pos) _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hreactionNorm : ‖reaction‖ ≤ Kreact := by
    calc
      ‖reaction‖ ≤ hA6factor * ‖hh.toLp h‖ := by
        simpa only [hA6factor] using hreactionNormRaw
      _ ≤ hA6factor * Kmu := mul_le_mul_of_nonneg_left hKmu hA6factor_nonneg
      _ = Kreact := hKreact.symm
  let Qdual : d.XStar :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)
  let Fdual : d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)
  have hdecomp := @cDataC10_step2_caseDecomposition n p d hD h F hF qLp hqRep
    epsilon u du mu reaction hmuAE hreactionPair hEquation
  have hFdualNorm : ‖Fdual‖ ≤ Kdiv * Kflux := by
    calc
      ‖Fdual‖ ≤ Kdiv * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ := hDivBound _
      _ ≤ Kdiv * Kflux :=
        mul_le_mul_of_nonneg_left hFluxBounds.2 hKdiv
  exact ⟨mu, reaction, hmuAE, hreactionPair, hmuNormRaw, hFluxBounds.1, hdecomp,
    hFluxBounds.2, hmuNorm, hreactionNorm, hQNorm, hFdualNorm⟩

private theorem cDataC10_step2_caseCommonBound
    {α β γ : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ]
    (flux : α) (mu : β) (reaction q f du : γ)
    (Kflux Kmu Kreact Kq Kdiv : ℝ)
    (hKflux : 0 ≤ Kflux) (hKmu : 0 ≤ Kmu) (hKreact : 0 ≤ Kreact)
    (hKq : 0 ≤ Kq) (hKdiv : 0 ≤ Kdiv)
    (hflux : ‖flux‖ ≤ Kflux) (hmu : ‖mu‖ ≤ Kmu)
    (hreaction : ‖reaction‖ ≤ Kreact) (hq : ‖q‖ ≤ Kq)
    (hf : ‖f‖ ≤ Kdiv * Kflux) (hdecomp : du = q + reaction - f) :
    let Ktotal := Kflux + Kmu + Kreact + Kq + Kdiv * Kflux
    0 ≤ Ktotal ∧ ‖flux‖ ≤ Ktotal ∧ ‖mu‖ ≤ Ktotal ∧
      ‖reaction‖ ≤ Ktotal ∧ ‖q‖ ≤ Ktotal ∧ ‖f‖ ≤ Ktotal ∧ ‖du‖ ≤ Ktotal := by
  dsimp only
  have hKdivTerm : 0 ≤ Kdiv * Kflux := mul_nonneg hKdiv hKflux
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hKflux hKmu) hKreact) hKq) hKdivTerm
  · calc
      ‖flux‖ ≤ Kflux := hflux
      _ ≤ Kflux + Kmu := le_add_of_nonneg_right hKmu
      _ ≤ (Kflux + Kmu) + Kreact := le_add_of_nonneg_right hKreact
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq := le_add_of_nonneg_right hKq
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖mu‖ ≤ Kmu := hmu
      _ ≤ Kflux + Kmu := le_add_of_nonneg_left hKflux
      _ ≤ (Kflux + Kmu) + Kreact := le_add_of_nonneg_right hKreact
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq := le_add_of_nonneg_right hKq
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖reaction‖ ≤ Kreact := hreaction
      _ ≤ (Kflux + Kmu) + Kreact := le_add_of_nonneg_left (add_nonneg hKflux hKmu)
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq := le_add_of_nonneg_right hKq
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖q‖ ≤ Kq := hq
      _ ≤ ((Kflux + Kmu) + Kreact) + Kq :=
        le_add_of_nonneg_left (add_nonneg (add_nonneg hKflux hKmu) hKreact)
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux := le_add_of_nonneg_right hKdivTerm
  · calc
      ‖f‖ ≤ Kdiv * Kflux := hf
      _ ≤ (((Kflux + Kmu) + Kreact) + Kq) + Kdiv * Kflux :=
        le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg hKflux hKmu) hKreact) hKq)
  · rw [hdecomp]
    calc
      ‖q + reaction - f‖ ≤ ‖q + reaction‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ (‖q‖ + ‖reaction‖) + ‖f‖ := by
        calc
          ‖q + reaction‖ + ‖f‖ = ‖f‖ + ‖q + reaction‖ := by ac_rfl
          _ ≤ ‖f‖ + (‖q‖ + ‖reaction‖) :=
            add_le_add_right (norm_add_le q reaction) _
          _ = (‖q‖ + ‖reaction‖) + ‖f‖ := by ac_rfl
      _ ≤ (Kq + Kreact) + Kdiv * Kflux :=
        add_le_add (add_le_add hq hreaction) hf
      _ ≤ Kflux + Kmu + Kreact + Kq + Kdiv * Kflux := by
        calc
          Kq + Kreact + Kdiv * Kflux = (Kreact + Kq) + Kdiv * Kflux := by ring
          _ ≤ ((Kflux + Kmu) + Kreact) + Kq + Kdiv * Kflux := by
            calc
              Kreact + Kq + Kdiv * Kflux ≤
                  Kreact + Kq + Kdiv * Kflux + (Kflux + Kmu) :=
                le_add_of_nonneg_right (add_nonneg hKflux hKmu)
              _ = ((Kflux + Kmu) + Kreact) + Kq + Kdiv * Kflux := by ring
          _ = Kflux + Kmu + Kreact + Kq + Kdiv * Kflux := by ring

private theorem cDataC10_step2_caseFinal
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x)
    (hh : MemLp h ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ))
    (epsilon : ℝ) (he : 0 < epsilon)
    (B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD d.T)
    (hBpair : ∀ u, ∃ g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (B u)))
    (hBformula : ∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (B u) t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (u : d.X) (du : d.XStar)
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (Kflux Kmu Kreact Kq Kdiv : ℝ)
    (hKflux : 0 ≤ Kflux) (hKmu : 0 ≤ Kmu) (hKreact : 0 ≤ Kreact)
    (hKq : 0 ≤ Kq) (hKdiv : 0 ≤ Kdiv)
    (hFluxWitness : ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧ ‖flux‖ ≤ Kflux)
    (hMuNorm : ‖hh.toLp h‖ ≤ Kmu)
    (hKreactEq : Kreact =
      (d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ))) * Kmu)
    (hQNorm : ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ Kq)
    (hDivBound : ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ Kdiv * ‖flux‖)
    (C : ℝ) (hC : C = Kflux + Kmu + Kreact + Kq + Kdiv * Kflux) :
    ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ reaction : d.XStar,
      ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      (∀ v : d.X,
        (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ‖mu‖ ≤ ‖hh.toLp h‖ ∧
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
      du = (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : d.XStar) + reaction -
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ≤ C ∧ ‖mu‖ ≤ C ∧
      ‖reaction‖ ≤ C ∧
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ C ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)‖ ≤ C ∧
      ‖du‖ ≤ C := by
  let hComponents := cDataC10_step2_caseComponents d hD h F hF hh qLp hqRep
    epsilon he B hBpair hBformula u du hEquation Kflux Kmu Kreact Kq Kdiv
    hFluxWitness hMuNorm hKreactEq hQNorm hKdiv hDivBound
  let mu := Classical.choose hComponents
  have hReactionExist := Classical.choose_spec hComponents
  let reaction := Classical.choose hReactionExist
  have hCaseSpec := Classical.choose_spec hReactionExist
  rcases hCaseSpec with
    ⟨hmuAE, hreactionPair, hmuSourceBound, hfluxAE, hdecomp, hfluxBound,
      hmuBound, hreactionBound, hqBound, hdualBound⟩
  let Qdual : d.XStar := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)
  let Fdual : d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)
  have hBounds := cDataC10_step2_caseCommonBound
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) mu reaction Qdual Fdual du
    Kflux Kmu Kreact Kq Kdiv hKflux hKmu hKreact hKq hKdiv
    hfluxBound hmuBound hreactionBound hQNorm hdualBound hdecomp
  rcases hBounds with ⟨_, hfluxK, hmuK, hreactionK, hqK, hdualK, hduK⟩
  exact ⟨mu, reaction, hmuAE, hreactionPair, hmuSourceBound, hfluxAE, hdecomp,
    (by simpa only [hC] using hfluxK),
    (by simpa only [hC] using hmuK),
    (by simpa only [hC] using hreactionK),
    (by simpa only [hC] using hqK),
    (by simpa only [hC] using hdualK),
    (by simpa only [hC] using hduK)⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_caseWithControl
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hD : IsOpen d.D)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x)
    (hh : MemLp h ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hCoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hqRep : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ))
    (epsilon : ℝ) (he : 0 < epsilon)
    (B : d.X → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD d.T)
    (hBpair : ∀ u, ∃ g : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T (B u)))
    (hBformula : ∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (B u) t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (M : ℝ)
    (hControl : ∀ epsilon : ℝ, 0 < epsilon → ∀ u : d.X, ∀ du : d.XStar,
      ∀ U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T,
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) →
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du →
      (∀ v : d.X,
        (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      ‖U‖ ≤ M ∧ ‖u‖ ≤ M ∧
        ∫ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y‖ ^ p.val
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≤ M)
    (Kflux Kmu Kreact Kq Kdiv : ℝ)
    (hUniformFlux : ∀ grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ‖grad‖ ≤ M →
      ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (grad y)) ∧
          ‖flux‖ ≤ Kflux)
    (hKflux : 0 ≤ Kflux) (hKmu : 0 ≤ Kmu) (hKreact : 0 ≤ Kreact)
    (hKq : 0 ≤ Kq) (hKdiv : 0 ≤ Kdiv)
    (hMuNorm : ‖hh.toLp h‖ ≤ Kmu)
    (hKreactEq : Kreact =
      (d.T ^ (1 / p.dual.q.toReal) * (volume d.D).toReal ^ (1 / (2 : ℝ))) * Kmu)
    (hQNorm : ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ Kq)
    (hDivBound : ∀ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux‖ ≤ Kdiv * ‖flux‖)
    (C : ℝ) (hC : C = Kflux + Kmu + Kreact + Kq + Kdiv * Kflux)
    (u : d.X) (du : d.XStar)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hUrep : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (fun t =>
        if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    (hDerivative : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ reaction : d.XStar,
      ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y)) ∧
      (∀ v : d.X,
        (∫ t, reaction.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, mu y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ‖mu‖ ≤ ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ∧
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)) ∧
      du = (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        hD d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) : d.XStar) + reaction -
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ≤ C ∧ ‖mu‖ ≤ C ∧
      ‖reaction‖ ≤ C ∧
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) hD d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)‖ ≤ C ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)‖ ≤ C ∧
      ‖du‖ ≤ C ∧
      ∀ v : d.X,
        (∫ t, -(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)
          t (v.val t)) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hctrl := hControl epsilon he u du U hU0 hUrep hDerivative hEquation
  have huM : ‖u‖ ≤ M := hctrl.2.1
  have hgradNorm : ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u‖ ≤ M :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec d u).2.trans huM
  let hFluxWitness := hUniformFlux (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u) hgradNorm
  let hFinal := Wiener.Resolutivity.Obstacle.cDataC10_step2_caseFinal d hD h F hF hh qLp hqRep epsilon he B
    hBpair hBformula u du hEquation Kflux Kmu Kreact Kq Kdiv
    hKflux hKmu hKreact hKq hKdiv hFluxWitness hMuNorm hKreactEq hQNorm
    hDivBound C hC
  let mu := Classical.choose hFinal
  have hReactionExist := Classical.choose_spec hFinal
  let reaction := Classical.choose hReactionExist
  have hCaseSpec := Classical.choose_spec hReactionExist
  rcases hCaseSpec with
    ⟨hmuAE, hreactionPair, hmuSourceBound, hfluxAE, hdecomp, hfluxBound,
      hmuBound, hreactionBound, hqBound, hdualBound, hduBound⟩
  have hLpEq : hh.toLp h = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) := Lp.ext
    (hh.coeFn_toLp.trans (hCoeff.trans
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).coeFn_toLp.symm))
  have hmuCoefficientBound : ‖mu‖ ≤
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ := by
    calc
      ‖mu‖ ≤ ‖hh.toLp h‖ := hmuSourceBound
      _ = ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ :=
        congrArg norm hLpEq
  exact ⟨mu, reaction, hmuAE, hreactionPair, hmuCoefficientBound,
    hfluxAE, hdecomp, hfluxBound, hmuBound,
    hreactionBound, hqBound, hdualBound, hduBound,
    fun v => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual_source_divergence_pairing d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) v⟩

end Wiener.Resolutivity.Obstacle
end

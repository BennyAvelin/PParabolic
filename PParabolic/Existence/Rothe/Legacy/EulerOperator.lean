/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.EulerOperator
public import PParabolic.Existence.Rothe.TimeSpaces
public import PParabolic.Existence.Rothe.Legacy.CDataEvolution

public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapSpecification
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapPairing
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The source flux and capped penalty assembled as the Euler operator. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerOperator84259d82 (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.instContinuousENorm_wiener {E : Type*} [SeminormedAddGroup E] : ContinuousENorm E := by
  refine ⟨?_⟩
  convert ENNReal.continuous_ofReal.comp continuous_norm using 1
  ext x
  simp [enorm]

local instance _root_.PParabolic.Existence.Internal.instEulerOperator6910c200 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Existence.Internal.instEulerOperator0b2e83c3 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Existence.Internal.instEulerOperatord226f6eb {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.instEulerOperatorf0455502 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerStrongDualContinuousENorm {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : ContinuousENorm (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDataDualContinuousENorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : ContinuousENorm (StrongDual ℝ d.V) := by
  change ContinuousENorm (StrongDual ℝ
    (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerStrongDualContinuousENorm p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The original weak derivative predicate is the evolution-data predicate after adaptation. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity_evolution {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (G : d.XStar) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u G ↔
      PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity
        (↑d : PParabolic.RotheData n p) u G := Iff.rfl

/-- The fixed residual, represented by its literal source formula. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerResidual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y

/-- The positive residual coefficient on the full space-time carrier. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ := max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerResidual d y) 0

/-- The literal capped penalty, with the positive residual coefficient. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (y : PParabolic.Space n × ℝ) (s : ℝ) : ℝ :=
  -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * min (max (-s) 0 / epsilon) 1

/-- The positive residual coefficient is the adapted abstract coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_evolution {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d = PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficient
      (↑d : PParabolic.RotheData n p) := rfl

/-- The original capped penalty is the adapted abstract capped penalty. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta_evolution {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d = PParabolic.Existence.Internal.Existence.Rothe.eulerBeta
      (↑d : PParabolic.RotheData n p) := by
  funext epsilon y s
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta, PParabolic.Existence.Internal.Existence.Rothe.eulerBeta,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_evolution]
  rfl

/-- The fixed residual class has this literal positive-part representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_eq_positivePart {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (Lp.posPart R : PParabolic.Space n × ℝ → ℝ) := by
  obtain ⟨R, hfacts, _⟩ := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_residual_parent d).exists_source_residual
  rcases hfacts with ⟨hmeasure, hRae, hRinf, hPinf, hRdual, hPdual, hNdual,
    hplus, hminus, hnonneg, hle, hidentity⟩
  have hmax : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => max (R y) 0 := by
    filter_upwards [hRae] with y hy
    change max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 = max (R y) 0
    rw [hy]
  have hplusEq : (Lp.posPart R : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => max (R y) 0 := by
    filter_upwards [hplus] with y hy
    exact hy
  exact ⟨R, ⟨hmeasure, hRae, hRinf, hPinf, hRdual, hPdual, hNdual,
    hplus, hminus, hnonneg, hle, hidentity⟩, hmax.trans hplusEq.symm⟩

/-- The positive coefficient is essentially bounded on the original cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficient_memLp
    (↑d : PParabolic.RotheData n p)

/-- The source spatial gradient as a continuous map from the actual graph carrier. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let toSob : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] PParabolic.Sobolev p hD :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap
  let grad : PParabolic.Sobolev p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))).comp
      (PParabolic.Sobolev p hD).subtypeL
  let first : d.V →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    (WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp d.D)).comp d.V.subtypeL
  exact grad.comp (toSob.comp first)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d = PParabolic.Existence.Internal.Existence.Rothe.gradientMap
      (↑d : PParabolic.RotheData n p) := rfl

/-- The graph gradient projection is the source weak-gradient class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v = v.val.fst.val.snd := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap d]
  exact PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply
    (↑d : PParabolic.RotheData n p) v

/-- The space-time shifted flux for a fixed spatial graph element. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.fluxProduct
    (d := (↑d : PParabolic.RotheData n p)) v

/-- The flux is integrable against every fixed source graph gradient. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerFluxProduct_memLp
    (↑d : PParabolic.RotheData n p) v

/-- The product flux representative is the literal shifted flux. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1) := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct
  let dE : PParabolic.RotheData n p := ↑d
  let vE : dE.V := v
  change (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct dE vE : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Rothe.productMeasure dE] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1)
  have hflux := PParabolic.Existence.Internal.Existence.Rothe.fluxProduct_ae
    (d := dE) vE
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hflux, hself] with y hy hmem
  rw [hy]
  have hmemE : y ∈ dE.Q := by
    change y ∈ d.Q
    exact hmem
  rw [PParabolic.RotheData.fullF, dif_pos hmemE]
  change dE.F ⟨y, hmemE⟩
      ((PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE vE) y.1) =
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1)
  rfl

/-- The flux component as the continuous spatial V-dual functional. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (g : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) :
    StrongDual ℝ (PParabolic.MixedGraph p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) :=
  (PParabolic.Analysis.Internal.fluxLpPairing p g).comp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (g : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (w : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d g w =
      ∫ x, inner ℝ (g x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  change PParabolic.Analysis.Internal.fluxLpPairing p g (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w) = _
  exact PParabolic.Analysis.Internal.fluxLpPairing_apply p g (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃! e : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≃ₗᵢ[ℝ]
        Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure d.T),
      ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => f (x,t) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique
    (↑d : PParabolic.RotheData n p)

/-- The unique product-to-time section map for the fixed source cylinder. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique d).exists

/-- The fixed-data section equivalence agrees with the canonical evolution one. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv_evolution {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d = PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv
      (↑d : PParabolic.RotheData n p) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  have hc := Classical.choose_spec
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique d).exists f
  have hg := Classical.choose_spec
    (PParabolic.Existence.Internal.Existence.Rothe.eulerProductSectionEquiv_existsUnique
      (↑d : PParabolic.RotheData n p)).exists f
  filter_upwards [hc, hg] with t hc hg
  exact Lp.ext (hc.trans hg.symm)

/-- The product-to-time flux equivalence agrees with the one for evolution
data, by the unique section characterization. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.fluxSectionEquiv_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d =
      PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv
        (↑d : PParabolic.RotheData n p) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv_evolution d

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv_eulerOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d =
      PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSectionEquiv
        (↑d : PParabolic.RotheData n p) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  have hc := Classical.choose_spec
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique d).exists f
  have hg := Classical.choose_spec
    (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorProductSectionEquiv_existsUnique
      (↑d : PParabolic.RotheData n p)).exists f
  filter_upwards [hc, hg] with t hc hg
  exact Lp.ext (hc.trans hg.symm)

/-- The spatial-flux sections, represented by the unique product-Lp section map. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections_eulerOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v =
      PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections
        (↑d : PParabolic.RotheData n p) v := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv_eulerOperator]
  rfl

private theorem cDataEulerFluxSections_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have heq := Classical.choose_spec
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique d).exists
  have hsection : ∀ᵐ t ∂ν,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v) t :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
          fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v (x,t) :=
    heq (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v)
  have hprod := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct_ae d v
  have hprodSection : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d v (x,t) =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hprod)
  filter_upwards [hsection, hprodSection] with t hs hp
  filter_upwards [hs, hp] with x hs hp
  exact hs.trans hp

private theorem cDataEulerFluxSections_pairing_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (fun x : PParabolic.Space n =>
        inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) := by
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) := cDataEulerFluxSections_ae d v
  filter_upwards [hsec] with t ht
  filter_upwards [ht] with x hx
  exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) hx

private theorem cDataEuler_ae_product_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hP)

/-- The fixed spatial value, repeated over the source time interval. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerStaticValueProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct
    (d := (↑d : PParabolic.RotheData n p)) v

/-- The static product value has the original graph-value sections. -/
private theorem cDataEulerStaticValueProduct_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerStaticValueProduct d v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 := by
  exact PParabolic.Existence.Internal.Existence.Rothe.staticValueProduct_ae
    (d := (↑d : PParabolic.RotheData n p)) v

/-- The selected bounded penalty output for the fixed graph value and residual coefficient. -/
private def cDataEulerPenaltyOutput {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop
    (d := (↑d : PParabolic.RotheData n p)) epsilon he v

private theorem cDataEulerPenaltyOutput_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    (cDataEulerPenaltyOutput d epsilon he v : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 -
            d.psiExtension y) := by
  let dE : PParabolic.RotheData n p := ↑d
  have hcoeff : dE.coefficient = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := rfl
  have h := PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop_ae dE epsilon he v
  filter_upwards [h] with y hy
  calc
    cDataEulerPenaltyOutput d epsilon he v y =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon dE.coefficient y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 -
            dE.psiExtension y) := by
      change (PParabolic.Existence.Internal.Existence.Rothe.penaltyOutputTop dE epsilon he v :
        PParabolic.Space n × ℝ → ℝ) y = _
      exact hy
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1 -
          d.psiExtension y) := by
      rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source, hcoeff]
      rfl

/-- The bounded time-dual representative of the capped penalty for a fixed
spatial value. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    d.XStar := by
  let dE : PParabolic.RotheData n p := ↑d
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
    (PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual dE epsilon he v)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual_evolution {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v =
      PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual
        (↑d : PParabolic.RotheData n p) epsilon he v := by
  rfl

/-- The capped-penalty construction supplies the exact bounded output. -/
private theorem cDataEulerPenaltyTimeDual_source {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
        d.psiExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d)
        d.psiExtension_smooth.continuous.aestronglyMeasurable
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerStaticValueProduct d v))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.penaltyTimeDual_source
    (d := (↑d : PParabolic.RotheData n p)) epsilon he v

private theorem cDataEulerPenaltyTimeDual_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable
        (fun x : PParabolic.Space n =>
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t w =
        ∫ x,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  let g : Lp ℝ ∞ μν := cDataEulerPenaltyOutput d epsilon he v
  let pincl : PParabolic.Space n → ℝ := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w
  let pvw : PParabolic.Space n → ℝ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w
  let betaValue : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v y.1 - d.psiExtension y)
  let pen : PParabolic.Space n × ℝ → ℝ := fun y => betaValue y * pvw y.1
  have hgprod : MemLp (g : PParabolic.Space n × ℝ → ℝ) p.dual.q μν :=
    (Lp.memLp g).mono_exponent le_top
  have hgsections := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hgprod
  have hincl : MemLp pincl p.q μ :=
    (memLp_congr_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w)).mpr
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w))
  have hrawSections := cDataEuler_ae_product_sections d (cDataEulerPenaltyOutput_ae d epsilon he v)
  have hpoint : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      g (x,t) * pincl x = pen (x,t) := by
    filter_upwards [hrawSections] with t ht
    filter_upwards [ht, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w] with x hg hv
    change (g (x,t) = betaValue (x,t)) at hg
    change pincl x = pvw x at hv
    simp [pen, hg, hv]
  have hrawInt : ∀ᵐ t ∂ν,
      Integrable (fun x => g (x,t) * pincl x) μ := by
    filter_upwards [hgsections] with t ht
    exact ht.integrable_mul hincl
  have hpenInt : ∀ᵐ t ∂ν, Integrable (fun x => pen (x,t)) μ := by
    filter_upwards [hrawInt, hpoint] with t hI hp
    exact hI.congr hp
  have hpair := cDataEulerPenaltyTimeDual_source d epsilon he v
  filter_upwards [hpenInt, hpair, hpoint] with t hI hp hpoint_t
  refine ⟨hI, ?_⟩
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t w =
        ∫ x, g (x,t) * pincl x ∂μ := hp w
    _ = ∫ x, pen (x,t) ∂μ := integral_congr_ae hpoint_t

/-- The Gelfand-triple pivot embedding for the fixed data. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    d.H →L[ℝ] StrongDual ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The pivot pairing is the Hilbert pairing with the source inclusion. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : d.H) (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d z v = inner ℝ z
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := by
  exact (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)).2.2.2.2 z v

/-- The source initial Euler value. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : d.V := 0

/-- The capped-penalty witness for the original data. -/
abbrev _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cappedPenalty_parent d

/-- The penalty residual witness agrees a.e. with the positive coefficient. -/
private theorem cDataEulerC5Parent_residual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ h : PParabolic.Space n × ℝ → ℝ,
      Measurable h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ᵐ y ∂(volume.restrict d.Q), h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
  obtain ⟨h, hmeas, hnonneg, hres, _⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d
  have hresProd : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hres
  have hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
    filter_upwards [hresProd] with y hy
    change h y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y at hy ⊢
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerResidual] using hy
  exact ⟨h, hmeas, hnonneg, hres, hcoeff⟩

/-- The flux action as an Lᵖ′ time section in V*. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →L[ℝ] V) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ U :=
  (ContinuousLinearMap.compL ℝ U V ℝ).flip T

section SpatialFluxMap
variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.graphNormedAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.graphNormedSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.dualNormedAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.dualNormedSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore
    (G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) := by
  let pre : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) →L[ℝ]
      StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    (ContinuousLinearMap.compL ℝ (PParabolic.MixedGraph p hD)
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip G
  exact pre.comp (PParabolic.Analysis.Internal.fluxLpPairing p)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore_apply
    (G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (w : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD G F w =
      ∫ x, inner ℝ (F x) (G w x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD G F w = _
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerFluxMapCore_apply hD G F w

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore
    (G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (T : ℝ)
    (f : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure T)) :
    Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD G).compLpL p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) f

private theorem cDataEulerFluxTimeDualCore_ae
    (G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (T : ℝ)
    (f : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore hD G T f : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD G (f t) := by
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD G).coeFn_compLpL f
end SpatialFluxMap

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)

/-- The flux action as an Lᵖ′ time section in V*. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v)

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataFluxTimeDualGraphDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V) inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataFluxTimeDualGraphDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V) inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
private theorem cDataEulerFluxMapCore_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) =
      PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap
          (↑d : PParabolic.RotheData n p)) := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap]
  apply ContinuousLinearMap.ext
  intro F
  apply ContinuousLinearMap.ext
  intro w
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore_apply _ _ F w).trans
    ((PParabolic.Existence.Internal.Existence.Rothe.eulerFluxMapCore_apply _ _ F w).symm)

/-- The source time-flux dual class agrees with the adapted evolution class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.fluxTimeDual_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v =
      PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual
        (↑d : PParabolic.RotheData n p) v := by
  let dE : PParabolic.RotheData n p := ↑d
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataFluxTimeDualGraphDualAdd d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataFluxTimeDualGraphDualSpace d
  have hcore := Wiener.Resolutivity.Obstacle.cDataEulerFluxMapCore_toEvolutionData d
  have htimeCore : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v) =
      PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore hD
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE) dE.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v) := by
    apply Lp.ext
    have hc := Wiener.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore_ae hD
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v)
    have hg := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore_ae hD
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE) dE.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v)
    filter_upwards [hc, hg] with t hc hg
    calc
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v) t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t) := hc
      _ = PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore hD
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t) := congrArg
        (fun (A : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ]
            StrongDual ℝ d.V) => A (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t)) hcore
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore hD
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE) dE.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v) t := hg.symm
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDualCore hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v) =
    PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore hD
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE) dE.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorFluxSections dE v)
  exact htimeCore.trans (congrArg
    (fun (f : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
        p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDualCore hD
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE) dE.T f)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections_eulerOperator d v))

private theorem cDataEulerFluxTimeDual_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v w : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable
        (fun x : PParabolic.Space n =>
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t w =
        ∫ x,
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hpair := cDataEulerFluxSections_pairing_ae d v w
  have hsection := cDataEulerFluxSections_ae d v
  have hrawInt : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Integrable
        (fun x : PParabolic.Space n =>
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    filter_upwards [hsection] with t ht
    have hInt := PParabolic.Analysis.Internal.integrable_dual_inner p
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t))
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w))
    have hpoint : (fun x : PParabolic.Space n =>
        inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) := by
      filter_upwards [ht] with x hx
      rw [hx]
    exact hInt.congr hpoint
  have hmap := cDataEulerFluxTimeDualCore_ae
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v)
  filter_upwards [hrawInt, hpair, hmap] with t hInt hpoint hmap_t
  refine ⟨hInt, ?_⟩
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t w =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t) w := by
      exact congrArg (fun F : StrongDual ℝ d.V => F w) hmap_t
    _ = ∫ x,
        inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore_apply
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t) w
    _ = ∫ x,
        inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_congr_ae hpoint

noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v

/-- The source Euler operator, represented by its bounded penalty and flux time
sections. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ℝ → StrongDual ℝ d.V :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass d epsilon he v : ℝ → StrongDual ℝ d.V)

/-- The constructed Euler operator is an Lᵖ′ time section. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  change MemLp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass d epsilon he v :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact Lp.memLp _

/-- The constructed Euler operator is strongly measurable in time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_memLp d epsilon he v).aestronglyMeasurable

private theorem cDataEulerB_integrable_aux {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T)] :
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have hmem : MemLp
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass d epsilon he v :
        ℝ → StrongDual ℝ (PParabolic.MixedGraph p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
  change Integrable
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass d epsilon he v :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (PParabolic.FunctionSpaces.timeMeasure d.T)
  exact hmem.integrable
    p.dual.q_one_lt.le

/-- The constructed Euler operator is Bochner integrable on the source interval. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact @Wiener.Resolutivity.Obstacle.cDataEulerB_integrable_aux n p d epsilon he v hfinite

/-- The source spatial integrand for the constructed Euler operator. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (v w : d.V) (t : ℝ) : PParabolic.Space n → ℝ :=
  fun x =>
    inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
          d.psiExtension (x,t)) *
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x

private theorem cDataEulerFluxTimeDual_aePairing_all {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ w : d.V,
      Integrable
        (fun x : PParabolic.Space n =>
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x))
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t w =
        ∫ x,
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hsection := cDataEulerFluxSections_ae d v
  have hmap := cDataEulerFluxTimeDualCore_ae
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v)
  filter_upwards [hsection, hmap] with t hsection_t hmap_t
  intro w
  let f : PParabolic.Space n → ℝ := fun x =>
    inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
  let g : PParabolic.Space n → ℝ := fun x =>
    inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
  have hInt : Integrable f (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t))
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w))
  have hpoint : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] g := by
    filter_upwards [hsection_t] with x hx
    simp only [f, g]
    exact congrArg (fun z : PParabolic.HilbertVec n =>
      inner ℝ z (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) hx
  refine ⟨hInt.congr hpoint, ?_⟩
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t w =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t) w := by
      exact congrArg (fun F : StrongDual ℝ d.V => F w) hmap_t
    _ = ∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore_apply
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSections d v t) w
    _ = ∫ x, g x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_congr_ae hpoint

private theorem cDataEulerPenaltyTimeDual_aePairing_all {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ w : d.V,
      Integrable
        (fun x : PParabolic.Space n =>
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t w =
        ∫ x,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let μν := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  let g : Lp ℝ ∞ μν := cDataEulerPenaltyOutput d epsilon he v
  let betaValue : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v y.1 - d.psiExtension y)
  have hgprod : MemLp (g : PParabolic.Space n × ℝ → ℝ) p.dual.q μν :=
    (Lp.memLp g).mono_exponent le_top
  have hgsections := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hgprod
  have hrawSections := cDataEuler_ae_product_sections d
    (cDataEulerPenaltyOutput_ae d epsilon he v)
  have hpair := cDataEulerPenaltyTimeDual_source d epsilon he v
  filter_upwards [hgsections, hrawSections, hpair] with t hg_t hraw_t hpair_t
  intro w
  let pincl : PParabolic.Space n → ℝ := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w
  let pvalue : PParabolic.Space n → ℝ := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w
  have hincl : MemLp pincl p.q μ :=
    (memLp_congr_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w)).mpr
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w))
  have hrawInt : Integrable (fun x => g (x,t) * pincl x) μ :=
    hg_t.integrable_mul hincl
  have hpoint : (fun x => g (x,t) * pincl x) =ᵐ[μ]
      (fun x => betaValue (x,t) * pvalue x) := by
    filter_upwards [hraw_t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w] with x hg hw
    change g (x,t) = betaValue (x,t) at hg
    change pincl x = pvalue x at hw
    rw [hg, hw]
  have hInt : Integrable (fun x => betaValue (x,t) * pvalue x) μ :=
    hrawInt.congr hpoint
  refine ⟨hInt, ?_⟩
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t w =
        ∫ x, g (x,t) * pincl x ∂μ := hpair_t w
    _ = ∫ x, betaValue (x,t) * pvalue x ∂μ := integral_congr_ae hpoint

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aePairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ w : d.V,
      Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t w =
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hflux := Wiener.Resolutivity.Obstacle.cDataEulerFluxTimeDual_aePairing_all d v
  have hpen := Wiener.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual_aePairing_all d epsilon he v
  have hsum : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass d epsilon he v :
      ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] fun t =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t := by
    change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v : d.XStar) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] _
    exact Lp.coeFn_add (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v)
  have hsumB : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t := by
    filter_upwards [hsum] with t ht
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB.eq_def] using ht
  filter_upwards [hflux, hpen, hsumB] with t hflux_t hpen_t hB
  intro w
  rcases hflux_t w with ⟨hfluxInt, hfluxEq⟩
  rcases hpen_t w with ⟨hpenInt, hpenEq⟩
  have hsumInt : Integrable
      (fun x : PParabolic.Space n =>
        inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
            d.psiExtension (x,t)) *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x)
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := hfluxInt.add hpenInt
  have hsumInt' : Integrable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t)
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    change Integrable (fun x : PParabolic.Space n =>
      inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
            d.psiExtension (x,t)) *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x)
      (PParabolic.FunctionSpaces.spatialMeasure d.D)
    exact hsumInt
  refine ⟨hsumInt', ?_⟩
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t w =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v t w +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v t w := by
      exact congrArg (fun F : StrongDual ℝ d.V => F w) hB
    _ =
        (∫ x,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) +
        (∫ x,
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) := by
      exact congrArg₂ (fun a b : ℝ => a + b) hpenEq hfluxEq
    _ =
        (∫ x,
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) +
        (∫ x,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) := add_comm _ _
    _ = ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      exact (integral_add hfluxInt hpenInt).symm

end Wiener.Resolutivity.Obstacle

end

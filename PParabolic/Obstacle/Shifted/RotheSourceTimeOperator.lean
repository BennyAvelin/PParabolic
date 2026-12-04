/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
public import PParabolic.Existence.Rothe.TimeFluxEstimates
public import PParabolic.Existence.Rothe.RotheSourceTimeOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
public import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgePointwise
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualMapPairing
import PParabolic.Obstacle.Shifted.RotheSourceOperatorUnique
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpDualAdd d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpCLMSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := F) (𝕜' := ℝ)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpTimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpSpaceFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstanceAs
      (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))

/-- The fixed penalty applied to the joint value of a source-time input. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductPenalty {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) : d.XStar :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map d.dimension_pos p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos epsilon he
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) d.psiExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d)
      d.psiExtension_smooth.continuous.aestronglyMeasurable (P u))

/-- The source-time operator is assembled from the joint flux and penalty output. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) : d.XStar :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) +
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductPenalty d epsilon he P u

/-- The joint gradient map agrees with the abstract product gradient by the
unique time-section characterization. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.timeGradientProduct_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u =
      PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct
        (↑d : PParabolic.RotheData n p) u := by
  let dE : PParabolic.RotheData n p := ↑d
  letI : NormedAddCommGroup dE.V := by
    change NormedAddCommGroup d.V
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpGraphAdd d
  letI : NormedSpace ℝ dE.V := by
    change NormedSpace ℝ d.V
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceOpGraphSpace d
  have hsection : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d =
      PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv dE := by
    apply LinearIsometryEquiv.ext
    intro f
    apply Lp.ext
    have hc := Classical.choose_spec
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists f
    have he := Classical.choose_spec
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv_existsUnique dE).exists f
    filter_upwards [hc, he] with t hc he
    exact Lp.ext (hc.trans he.symm)
  have hInv := congrArg LinearIsometryEquiv.symm hsection
  have hJ :
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u =
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE).compLpL p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T) u := by
    exact congrArg
      (fun G : d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) =>
        G.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap d)
  change (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d).symm
      ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u) =
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv dE).symm
      ((PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE).compLpL p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) u)
  calc
    _ = (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv dE).symm
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u) :=
      congrArg (fun e => e
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u)) hInv
    _ = (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientSectionEquiv dE).symm
        ((PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE).compLpL p.q
          (PParabolic.FunctionSpaces.timeMeasure d.T) u) := congrArg _ hJ

/-- The actual time-dependent flux product agrees with the adapted field's
product flux. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.timeFluxProduct_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u =
      PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct
        (↑d : PParabolic.RotheData n p) u := by
  let dE : PParabolic.RotheData n p := ↑d
  apply Lp.ext
  have hc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u
  have he := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct_ae dE u
  have hfield : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ∀ z : PParabolic.HilbertVec n,
      PParabolic.RotheData.fullF dE y z =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z := by
    change ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure dE, ∀ z : PParabolic.HilbertVec n,
      PParabolic.RotheData.fullF dE y z =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.fullF_toEvolutionData_ae d
  have hgrad := (Lp.ext_iff).mp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.timeGradientProduct_toEvolutionData d u)
  filter_upwards [hc, he, hfield, hgrad] with y hc he hfield hgrad
  calc
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y) := hc
    _ = PParabolic.RotheData.fullF dE y
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeGradientProduct dE u y) := by
      rw [hgrad]
      exact (hfield (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)).symm
    _ = PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxProduct dE u y := he.symm

private theorem sourceOpSpatialFluxBridge_t75 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d = PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap
        (↑d : PParabolic.RotheData n p)) := by
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) = _
  exact congrArg (fun g : d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) =>
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) g)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap d)

private theorem sourceOpTimeFluxBridge_t75 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux = PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual
      (↑d : PParabolic.RotheData n p) flux := by
  let dE : PParabolic.RotheData n p := ↑d
  let S := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d
  let R := PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMapCore
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE)
  let E := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d
  let G := PParabolic.Existence.Internal.Existence.Rothe.eulerFluxSectionEquiv dE
  have hc : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux : ℝ → StrongDual ℝ d.V) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => S (E flux t) :=
    S.coeFn_compLpL (E flux)
  have hg : (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual dE flux :
      ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] fun t => R (G flux t) :=
    R.coeFn_compLpL (G flux)
  have hs : E flux = G flux := congrArg (fun e => e flux)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.fluxSectionEquiv_toEvolutionData d)
  have hm : S = R := sourceOpSpatialFluxBridge_t75 d
  apply Lp.ext
  filter_upwards [hc, hg] with t hc hg
  have ht := congrArg (fun f : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) => f.val t) hs
  exact hc.trans ((congrArg₂
    (fun (M : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V)
      (v : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) => M v) hm ht).trans hg.symm)

private theorem sourceOpPenaltyBridge_t75 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductPenalty d epsilon he P u =
      PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty
        (↑d : PParabolic.RotheData n p) epsilon he P u := by
  simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductPenalty, PParabolic.Existence.Internal.Existence.Rothe.rotheProductPenalty,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_evolution]
  rfl

/-- The whole source-time operator agrees after identifying its flux and
penalty product sections. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator d epsilon he P u =
      PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator
        (↑d : PParabolic.RotheData n p) epsilon he P u := by
  have hf := Wiener.Resolutivity.Obstacle.sourceOpTimeFluxBridge_t75 d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u)
  have hg := congrArg (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeFluxToDual
      (↑d : PParabolic.RotheData n p))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.timeFluxProduct_toEvolutionData d u)
  exact congrArg₂ (fun a b : d.XStar => a + b) (hf.trans hg)
    (Wiener.Resolutivity.Obstacle.sourceOpPenaltyBridge_t75 d epsilon he P u)

private theorem sourceOp_ae_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {R : PParabolic.Space n × ℝ → Prop} (hR : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, R y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, R (x,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hR)

/-- Joint gradient sections recover the spatial gradient of the same source input. -/
private theorem rotheProductGradient_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x := by
  have hraw := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u)
  have hsec := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec d u).1
  filter_upwards [hraw, hsec] with t hrawt hsect
  filter_upwards [hrawt, hsect] with x hx hy
  exact hx.symm.trans hy

/-- The flux dual has the common-time formula for the actual source input. -/
private theorem rotheProductFlux_commonTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u) t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht (u.val t)) := by
  let flux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u
  let E := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d
  let S := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d
  have hE := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique d).exists flux
  have hraw := sourceOp_ae_sections d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u)
  have hgrad := rotheProductGradient_sections d u
  have hdual : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux : ℝ → StrongDual ℝ d.V) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => S (E flux t) := by
    exact S.coeFn_compLpL (E flux)
  filter_upwards [hE, hraw, hgrad, hdual] with t hEt hrawt hgradt hdualt
  intro ht
  have hflux : E flux t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht (u.val t) := by
    apply Lp.ext
    filter_upwards [hEt, hrawt, hgradt,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t ht (u.val t)] with x hEx hrx hgx hcx
    exact hEx.trans (hrx.trans ((congrArg
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)) hgx).trans hcx.symm))
  exact hdualt.trans (congrArg S hflux)

/-- The penalty dual has the common-time formula for the same joint value map. -/
private theorem rotheProductPenalty_commonTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u t) x) ∧ (∀ u, ‖P u‖ ≤ ‖u‖)) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductPenalty d epsilon he P u t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht (u.val t) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d
  let psi := d.psiExtension
  let hh := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d
  let hpsi : AEStronglyMeasurable psi (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    d.psiExtension_smooth.continuous.aestronglyMeasurable
  let top := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop p epsilon he h psi hh hpsi (P u)
  have hpair := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Map_spec d.dimension_pos p hD
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos
    epsilon he h psi hh hpsi (P u)).1
  have hraw := sourceOp_ae_sections d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyOutputTop_ae p epsilon he h psi hh hpsi (P u))
  filter_upwards [hpair, hraw, hP.1 u] with t hpairt hrawt hPt
  intro ht
  apply ContinuousLinearMap.ext
  intro w
  have hpen : (fun x : PParabolic.Space n => top (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht (u.val t) : PParabolic.Space n → ℝ) := by
    filter_upwards [hrawt, hPt,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_ae d epsilon he t ht (u.val t)] with x hrx hPx hcx
    change top (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h (x,t)
      (P u (x,t) - psi (x,t)) at hrx
    change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht (u.val t) x =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z : PParabolic.Space n => h (z,t)) x
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u.val t) x - psi (x,t)) at hcx
    rw [hPx] at hrx
    exact hrx.trans hcx.symm
  calc
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductPenalty d epsilon he P u t w =
        ∫ x, top (x,t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := hpairt w
    _ = ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht (u.val t) x *
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
      apply integral_congr_ae
      filter_upwards [hpen, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD w] with x hpx hwx
      exact congrArg₂ (fun a b : ℝ => a*b) hpx hwx
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht (u.val t) w :=
      (PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p _ _).symm

/-- The product construction is the fixed source operator on its common good-time set. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator_commonTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u t) x) ∧ (∀ u, ‖P u‖ ≤ ‖u‖)) (u : d.X) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator d epsilon he P u t =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime d epsilon he t ht (u.val t) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator_commonTime
    (↑d : PParabolic.RotheData n p) epsilon he P hP u
  have hr := (Lp.ext_iff).mp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator_toEvolutionData d epsilon he P u)
  filter_upwards [h, hr, (PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerB_toEvolutionData_ae d epsilon he).2] with t ht hr hb
  obtain ⟨htC, htE, hb⟩ := hb
  intro htOld
  exact hr.trans ((ht htE).trans (hb (u.val t)).symm)

end Wiener.Resolutivity.Obstacle
end

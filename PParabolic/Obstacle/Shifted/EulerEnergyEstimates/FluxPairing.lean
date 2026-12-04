/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairTimeFinite (T : ℝ) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairGraphNormedAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairGraphDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairGraphDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairXNormed d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10FluxPairXSpace d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) :
    (∫ t, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux t (u.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, inner ℝ (flux y) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let E := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxSectionEquiv d
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d
  let j : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  let J : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T →L[ℝ] Lp (Lp (PParabolic.HilbertVec n) p.q μ) p.q ν :=
    j.compLpL p.q ν
  let S := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore hD j
  let T := S.compLpL p.dual.q ν
  let grad := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u
  have hfluxSection : ∀ᵐ t ∂ν,
      (E flux t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => flux (x,t) := by
    exact Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerProductSectionEquiv_existsUnique d).exists flux
  have hgradSection : ∀ᵐ t ∂ν,
      (G grad t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => grad (x,t) := by
    exact Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists grad
  have hJ : ∀ᵐ t ∂ν, J u t = j (u.val t) := by
    exact j.coeFn_compLpL u
  have hGJ : ∀ᵐ t ∂ν,
      (G grad t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        (j (u.val t) : PParabolic.Space n → PParabolic.HilbertVec n) := by
    have heq : G grad = J u := by
      dsimp [grad, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct, J, G]
      exact G.apply_symm_apply _
    filter_upwards [hJ] with t ht
    have hEval : G grad t = J u t := congrArg (fun f => f t) heq
    have hEvalFun : (G grad t : PParabolic.Space n → PParabolic.HilbertVec n) =
        (J u t : PParabolic.Space n → PParabolic.HilbertVec n) :=
      congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q μ => (f : PParabolic.Space n → PParabolic.HilbertVec n)) hEval
    have hJfun : (J u t : PParabolic.Space n → PParabolic.HilbertVec n) =
        (j (u.val t) : PParabolic.Space n → PParabolic.HilbertVec n) :=
      congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q μ => (f : PParabolic.Space n → PParabolic.HilbertVec n)) ht
    exact EventuallyEq.of_eq (hEvalFun.trans hJfun)
  have hspatial : ∀ᵐ t ∂ν,
      (∫ x, inner ℝ (E flux t x) (j (u.val t) x) ∂μ) =
        ∫ x, inner ℝ (flux (x,t)) (grad (x,t)) ∂μ := by
    filter_upwards [hfluxSection, hgradSection, hGJ] with t hF hGrad hJt
    apply integral_congr_ae
    filter_upwards [hF, hGrad, hJt] with x hFx hGradx hJx
    exact congrArg₂ (fun a b : PParabolic.HilbertVec n => inner ℝ a b)
      hFx (hJx.symm.trans hGradx)
  have hprod : Integrable (fun y : PParabolic.Space n × ℝ => inner ℝ (flux y) (grad y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp flux) (Lp.memLp grad)
  have hFubini := integral_prod_symm
    (fun y : PParabolic.Space n × ℝ => inner ℝ (flux y) (grad y)) hprod
  have htime : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxToDual d flux :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[ν]
      fun t => S (E flux t) := by
    change (S.compLpL p.dual.q ν (E flux) :
      ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[ν] _
    exact S.coeFn_compLpL (E flux)
  calc
    _ = ∫ t, (S (E flux t)) (u.val t) ∂ν := by
      apply integral_congr_ae
      filter_upwards [htime] with t ht
      exact congrArg (fun f : StrongDual ℝ d.V => f (u.val t)) ht
    _ = ∫ t, ∫ x, inner ℝ (E flux t x) (j (u.val t) x) ∂μ ∂ν := by
      apply integral_congr_ae
      exact ae_of_all ν fun t =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxMapCore_apply hD j (E flux t) (u.val t)
    _ = ∫ t, ∫ x, inner ℝ (flux (x,t)) (grad (x,t)) ∂μ ∂ν := by
      apply integral_congr_ae
      exact hspatial
    _ = ∫ y, inner ℝ (flux y) (grad y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hFubini.symm

end Wiener.Resolutivity.Obstacle
end

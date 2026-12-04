/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakAdapter
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformEnergyAndEquation
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle


local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportXNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportXNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentStep2SupportXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentMainValueMeasurableSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := borel _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentMainValueBorelSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    BorelSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentMainValueSeparable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :=
  PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentMainHMeasurableSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSpace d.H := borel _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentMainHBorelSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    BorelSpace d.H := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentMainHSeparable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace.SeparableSpace d.H := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

section
variable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)

private abbrev C10ParentEquationBefore (epsilon : ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (du : d.XStar) : Prop :=
  ∀ v : d.X,
    (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
        (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private abbrev C10ParentEquationAfter (epsilon : ℝ)
    (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (du : d.XStar) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
        (Gmap v y) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
          (Vmap u y - d.psiExtension y) * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

private theorem c10Parent_integral_add_congr {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℝ) (f g : α → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    c + (∫ x, f x + g x ∂μ) =
      c + (∫ x, f x ∂μ) + (∫ x, g x ∂μ) := by
  have hAdd := integral_add hf hg
  calc
    _ = c + ((∫ x, f x ∂μ) + (∫ x, g x ∂μ)) :=
      congrArg (fun z : ℝ => c + z) hAdd
    _ = c + (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
      (add_assoc c (∫ x, f x ∂μ) (∫ x, g x ∂μ)).symm

private theorem c10Parent_sumIntegral_congr (c a b a' b' : ℝ)
    (ha : a = a') (hb : b = b') :
    c + a + b = c + a' + b' := by
  calc
    _ = c + a' + b := congrArg (fun z : ℝ => c + z + b) ha
    _ = c + a' + b' := congrArg (fun z : ℝ => c + a' + z) hb

private theorem c10Parent_pair_integrable (epsilon : ℝ) (he : 0 < epsilon)
    (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Vmap u y - d.psiExtension y) * Vmap v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hIntegrability := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d epsilon he
    (Vmap u) (Gmap u)
  have hFluxIntegrable : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hIntegrability.1 (Lp.memLp (Gmap v))
  have hPenaltyDual : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Vmap u y - d.psiExtension y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hIntegrability.2.1.mono_exponent le_top
  have hPenaltyIntegrable : Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Vmap u y - d.psiExtension y) * Vmap v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hPenaltyDual.integrable_mul (Lp.memLp (Vmap v))
  exact ⟨hFluxIntegrable, hPenaltyIntegrable⟩

private theorem c10Parent_combineStep2Equation (epsilon : ℝ)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (du : d.XStar)
    (hTermFlux : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
        (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hTermPenalty : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hTermQ : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hFluxIntegrable : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T, Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPenaltyIntegrable : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T, Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Vmap u y - d.psiExtension y) * Vmap v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hEquation : (∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
            (Vmap u y - d.psiExtension y) * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  intro v
  let timeTerm : ℝ := ∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  have hCombined := c10Parent_integral_add_congr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    timeTerm
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y))
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y)
    (hFluxIntegrable v) (hPenaltyIntegrable v)
  have hSeparate := c10Parent_sumIntegral_congr timeTerm
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
      (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hTermFlux v).symm (hTermPenalty v).symm
  calc
    timeTerm +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
            (Vmap u y - d.psiExtension y) * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      timeTerm +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hCombined
    _ = timeTerm +
        (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hSeparate
    _ = ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hEquation v
    _ = ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hTermQ v

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_rewrite_equation (epsilon : ℝ) (he : 0 < epsilon)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F Vmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hFsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hVsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Vmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hGsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (du : d.XStar)
    (hFluxAE : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y))
    (hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (hq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => d.q y)
    (hEquation : (∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
            (Vmap u y - d.psiExtension y) * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hFae (w : d.X) :
      (F w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (Vmap w : PParabolic.Space n × ℝ → ℝ) :=
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections n p d w (F w) (Vmap w)
      (hFsections w) (hVsections w)
  have hGradientMap (w : d.X) : Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w :=
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity n p d Gmap hGsections w
  have hGradAE (w : d.X) :
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => Gmap w y := by
    exact Lp.ext_iff.mp (hGradientMap w).symm
  have hTermFlux : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
        (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro v
    exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_flux_integral_identity n p d Gmap u v hFluxAE hGradAE
  have hTermPenalty : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro v
    exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_penalty_integral_identity n p d epsilon h F Vmap u v hcoeff
      (hFae u) (hFae v)
  have hTermQ : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro v
    exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_q_integral_identity n p d F Vmap v hq (hFae v)
  exact Wiener.Resolutivity.Obstacle.c10Parent_combineStep2Equation d epsilon h F Vmap Gmap u du
    hTermFlux hTermPenalty hTermQ
    (fun v => (Wiener.Resolutivity.Obstacle.c10Parent_pair_integrable d epsilon he Vmap Gmap u v).1)
    (fun v => (Wiener.Resolutivity.Obstacle.c10Parent_pair_integrable d epsilon he Vmap Gmap u v).2)
    hEquation


end

end Wiener.Resolutivity.Obstacle
end

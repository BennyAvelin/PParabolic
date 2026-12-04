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
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakAdapter
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformEnergyAndEquation
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentEquation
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


local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportXNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportXNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreStep2SupportXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreMainValueMeasurableSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := borel _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreMainValueBorelSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    BorelSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreMainValueSeparable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :=
  PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreMainHMeasurableSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MeasurableSpace d.H := borel _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreMainHBorelSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    BorelSpace d.H := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10ParentCoreMainHSeparable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace.SeparableSpace d.H := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

section
variable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)

private theorem c10Parent_scalar_sum_bound (a b c d e A B K : ℝ)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ K) (hd : d ≤ K) (he : e ≤ K) :
    a + b + c + d + e ≤ A + B + 3 * K := by
  linarith only [ha, hb, hc, hd, he]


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


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_uniform_penalty_estimates :
let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
    let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
        ∀ u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T, ∀ du : d.XStar,
          ∀ U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T,
            U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
              ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
              (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
                U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) →
            PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du →
            (∀ v : d.X,
              (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
                ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
                  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
                ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
                  (h) y
                  ((F) u y - d.psiExtension y) *
                  (F) v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
                ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y *
                  (F) v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
            ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
              ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
                fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
                  (h) y
                  ((F) u y - d.psiExtension y)) ∧
              ‖U‖ + ‖u‖ + ‖du‖ + ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ + ‖mu‖ ≤ C := by
  let hStep2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2 d
  have hStep2Spec := Classical.choose_spec hStep2
  have hStep2All := hStep2Spec.2.2
  let Cstep2 := Classical.choose hStep2
  have hCstep2 : 0 ≤ Cstep2 := hStep2Spec.1
  let hStep1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d
  let Vmap := Classical.choose hStep1
  have hVExists := Classical.choose_spec hStep1
  let Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose hVExists
  have hProps := Classical.choose_spec hVExists
  have hG := hProps.2.1
  have hConstants := hProps.2.2.2.2.2
  let c := Classical.choose hConstants
  have hCExists := Classical.choose_spec hConstants
  let Cenergy := Classical.choose hCExists
  have hA1Exists := Classical.choose_spec hCExists
  let A1 := Classical.choose hA1Exists
  have hA2Exists := Classical.choose_spec hA1Exists
  let A2 := Classical.choose hA2Exists
  have hRest := Classical.choose_spec hA2Exists
  have hc := hRest.1
  have hCenergy := hRest.2.1
  have hA1 := hRest.2.2.1
  have hA2 := hRest.2.2.2.1
  have hComplete := hRest.2.2.2.2.2
  let Kx : ℝ := max A1 A2 * (1 + 2 * Cenergy / c) +
    Real.sqrt (2 * Cenergy) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)
  let Cbound : ℝ := Real.sqrt (2 * Cenergy) + Kx + 3 * Cstep2
  refine ⟨Cbound, ?_, ?_⟩
  · positivity
  · intro epsilon he he1 u du U hU0 hUrep hDerivative hEquation
    let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
    let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
    have hStep2Out := hStep2All epsilon he he1 u du U hU0 hUrep
      hDerivative hEquation
    let mu := Classical.choose hStep2Out
    have hReactionExists := Classical.choose_spec hStep2Out
    let _reaction := Classical.choose hReactionExists
    have hFields := Classical.choose_spec hReactionExists
    have hmu := hFields.1
    have hFluxAE :
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y) := hFields.2.2.2.1
    have hFluxBound := hFields.2.2.2.2.2.1
    have hMuBound := hFields.2.2.2.2.2.2.1
    have hduBound := hFields.2.2.2.2.2.2.2.2.2.2.1
    have hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T u : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0 := hUrep
    have hUPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_sourcePath_to_evolution d u U hPath
    have hWeakPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_weak_time_adapter d u du
      (fun r => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u.val r))
      (Filter.Eventually.of_forall fun _ => rfl) hDerivative
    have hC5spec := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
    have hFspec := Classical.choose_spec hC5spec.2.2.2
    have hFsections := hFspec.1
    have hVsections := hProps.1
    have hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
      have hres := hC5spec.2.2.1
      change h =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      filter_upwards [hres] with y hy
      change h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
      exact hy
    have hq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => d.q y := by
      change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] fun y => d.q y
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d
    have hEquationForStep1 : Wiener.Resolutivity.Obstacle.C10ParentEquationAfter d epsilon Vmap Gmap u du :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_rewrite_equation d epsilon he h F Vmap Gmap
        hFsections hVsections hG u du hFluxAE hcoeff hq hEquation
    have hCompleteForObject := hComplete epsilon he u du U hUPath
      hU0 hWeakPath hEquationForStep1
    have hSup := hCompleteForObject.2.2.1
    have hXlow := hCompleteForObject.2.2.2.2.2.1
    have hXhigh := hCompleteForObject.2.2.2.2.2.2
    have hUbound : ‖U‖ ≤ Real.sqrt (2 * Cenergy) := by
      exact (ContinuousMap.norm_le U (Real.sqrt_nonneg _)).2 hSup
    have hKx : 0 ≤ Kx := by
      dsimp [Kx]
      positivity
    have hXbound : ‖u‖ ≤ Kx := by
      by_cases hp2 : p.val ≤ 2
      · have hx := hXlow hp2
        have hfac : 0 ≤ 1 + 2 * Cenergy / c := by positivity
        have hroot : 0 ≤ Real.sqrt (2 * Cenergy) := Real.sqrt_nonneg _
        have hmeasure : 0 ≤ (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
          Real.rpow_nonneg (by positivity) _
        calc
          ‖u‖ ≤ A1 * (1 + 2 * Cenergy / c) +
              Real.sqrt (2 * Cenergy) *
                (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := hx
          _ ≤ max A1 A2 * (1 + 2 * Cenergy / c) +
              Real.sqrt (2 * Cenergy) *
                (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac) le_rfl
      · have hgt : 2 < p.val := lt_of_not_ge hp2
        have hx := hXhigh hgt
        have hfac : 0 ≤ 1 + 2 * Cenergy / c := by positivity
        have hroot : 0 ≤ Real.sqrt (2 * Cenergy) := Real.sqrt_nonneg _
        have hmeasure : 0 ≤ (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
          Real.rpow_nonneg (by positivity) _
        calc
          ‖u‖ ≤ A2 * (1 + 2 * Cenergy / c) := hx
          _ ≤ max A1 A2 * (1 + 2 * Cenergy / c) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
          _ ≤ max A1 A2 * (1 + 2 * Cenergy / c) +
              Real.sqrt (2 * Cenergy) *
                (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
            exact le_add_of_nonneg_right (mul_nonneg hroot hmeasure)
    refine ⟨mu, hmu, ?_⟩
    exact Wiener.Resolutivity.Obstacle.c10Parent_scalar_sum_bound
      ‖U‖ ‖u‖ ‖du‖ ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ ‖mu‖
      (Real.sqrt (2 * Cenergy)) Kx Cstep2 hUbound hXbound hduBound hFluxBound hMuBound


end

end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution
public import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.ConstructionInputs
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUnique
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ApproximateEquationTransport
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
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
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportXNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportXNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30PenalizedBoundsStep2SupportXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

private theorem c30_neg_cappedPenalty_congr {α : Type*} (epsilon : ℝ)
    (h k : α → ℝ) (x : α) (s t : ℝ) (hh : h x = k x) (hst : s = t) :
    -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s = -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon k x t := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source, hh, hst]

private def C30UniformSourceBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (C : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
    ∀ (u : d.X) (du : d.XStar) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30C7SourceSpec d maps epsilon u du U →
      ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30ClosedReactionBoundAt d maps epsilon u du U mu C

private theorem c30_uniform_source_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) :
    ∃ C : ℝ, 0 ≤ C ∧ C30UniformSourceBound d maps C := by
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  let F := Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hC5spec := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hFspec := Classical.choose_spec hC5spec.2.2.2
  have hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
    have hres := hC5spec.2.2.1
    change h =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hres
  have hParent := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_uniform_penalty_estimates d
  let C : ℝ := Classical.choose hParent
  have hC0 : 0 ≤ C := (Classical.choose_spec hParent).1
  have hAll := (Classical.choose_spec hParent).2
  refine ⟨C, hC0, ?_⟩
  intro epsilon he he1 u du U h7
  have hEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_c10_equation_to_parent d epsilon he h
    F.toLinearMap.toFun (fun w => maps.P w) (fun w => maps.G w)
    hFspec.1 sections.value_sections.holds sections.gradient_sections.holds hcoeff u du h7.2.2.2
  have hOut := hAll epsilon he he1 u du U h7.1 h7.2.1 h7.2.2.1 hEquation
  let mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose hOut
  have hMu : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y
        (F.toLinearMap.toFun u y - d.psiExtension y)) := (Classical.choose_spec hOut).1
  have hNorm : ‖U‖ + ‖u‖ + ‖du‖ + ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u‖ + ‖mu‖ ≤ C :=
    (Classical.choose_spec hOut).2
  have hValue := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections d u (F.toLinearMap.toFun u) (maps.P u)
    (hFspec.1 u) (sections.value_sections.holds u)
  have hReaction : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y (maps.P u y - d.psiExtension y)) := by
    filter_upwards [hMu, hValue, hcoeff] with y hmu hval hc
    have hc' : h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := hc
    exact hmu.trans (c30_neg_cappedPenalty_congr epsilon h
      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (F.toLinearMap.toFun u y - d.psiExtension y) (maps.P u y - d.psiExtension y)
      hc' (congrArg (fun z : ℝ => z - d.psiExtension y) hval))
  have hResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30ClosedReactionBoundAt d maps epsilon u du U mu C := ⟨hReaction, hNorm⟩
  exact ⟨mu, hResult⟩


private theorem c30_real_derivative_to_c3 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du := by
  intro v φ hφ hc hs
  have hGiven := hderiv v φ hφ hc hs
  have hInt : (∫ t, inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
      deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u] with t ht
    exact congrArg (fun z : d.H => inner ℝ z
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t) ht
  exact hGiven.trans (congrArg Neg.neg hInt)

private theorem c30_real_source_adapter {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (epsilon : ℝ)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (h7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d maps.P maps.G epsilon u du U) :
    ∃ Uc : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30C7SourceSpec d maps epsilon u du Uc ∧
      ‖Uc‖ = (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t.val‖) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData at h7
  let Uc : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    ⟨fun t => U t.val, continuousOn_iff_continuous_domRestrict.mp h7.1⟩
  have hRep : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
      ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        Uc (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) := by
    filter_upwards [h7.2.2.1, ae_restrict_mem measurableSet_Ioo] with r hu hr
    have hIf : (if ht : r ∈ Set.Ioo (0 : ℝ) d.T then
        Uc (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, ht⟩) else 0) = U r := dif_pos hr
    exact hu.symm.trans hIf.symm
  refine ⟨Uc, ⟨h7.2.1, hRep, c30_real_derivative_to_c3 d u du h7.2.2.2.1,
    h7.2.2.2.2⟩, ?_⟩
  exact ContinuousMap.norm_eq_iSup_norm Uc

private theorem c30_transfer_bound (a b c d e f C : ℝ)
    (hab : a = b) (h : a + c + d + e + f ≤ C) : b + c + d + e + f ≤ C := by
  exact hab ▸ h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_source_bounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (epsilon : ℕ → ℝ) (he : ∀ j, 0 < epsilon j)
    (he1 : ∀ j, epsilon j ≤ 1) (u : ℕ → d.X) (du : ℕ → d.XStar)
    (U : ℕ → ℝ → d.H)
    (hC7 : ∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d maps.P maps.G (epsilon j) (u j) (du j) (U j)) :
    ∃ mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30C11SourceBounds d maps epsilon u du U mu := by
  obtain ⟨C, hC, hAll⟩ := Wiener.Resolutivity.Obstacle.c30_uniform_source_bound d maps sections
  have hAt (j : ℕ) : ∃ mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30ReactionBoundAt d maps (epsilon j) (u j) (du j) (U j) mu C := by
    obtain ⟨Uc, hUc, hNorm⟩ := Wiener.Resolutivity.Obstacle.c30_real_source_adapter d maps (epsilon j) (u j) (du j)
      (U j) (hC7 j)
    obtain ⟨mu, hmu⟩ := hAll (epsilon j) (he j) (he1 j) (u j) (du j) Uc hUc
    exact ⟨mu, hmu.1, Wiener.Resolutivity.Obstacle.c30_transfer_bound _ _ _ _ _ _ _ hNorm hmu.2⟩
  let mu (j : ℕ) : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose (hAt j)
  have hmu (j : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30ReactionBoundAt d maps (epsilon j) (u j) (du j) (U j) (mu j) C :=
    Classical.choose_spec (hAt j)
  exact ⟨mu, C, hC, hmu⟩


end Wiener.Resolutivity.Obstacle
end

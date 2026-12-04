/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.ConstructionInputs
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUnique
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ApproximateEquationTransport
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SelectedWeakLimits
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.RegularizedLimitInputs
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.ReactionInputs
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.PenalizedBounds
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.RegSolFromSelected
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportCLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportXNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportXNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30ExistenceStep2SupportXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

/-- The regularized carrier is constructed from penalized source solutions and
complete extraction/contact/VI parents; it is not a premise. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_regularized_solution_exists (p : PParabolic.Exponent) (n : ℕ) (d : PParabolic.ShiftedObstacleData n p) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) := by
  let maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps d
  let sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_sections d
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < epsilon j := by dsimp [epsilon]; positivity
  have he1 (j : ℕ) : epsilon j ≤ 1 := by
    dsimp [epsilon]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have he0 : Tendsto epsilon atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hsource (j : ℕ) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C7 d maps.P maps.G sections.value_sections.holds sections.gradient_sections.holds
    (epsilon j) (he j)
  choose u du U hSource using hsource
  have hBound := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_source_bounds d maps sections epsilon he he1 u du U hSource
  let mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := Classical.choose hBound
  have hMu : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30C11SourceBounds d maps epsilon u du U mu := Classical.choose_spec hBound
  obtain ⟨C, _hC, hMuAt⟩ := hMu
  have hReaction (j : ℕ) : (mu j : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u j) y - d.psiExtension y)) := (hMuAt j).1
  have hFlux (j : ℕ) : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d (u j) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u j) y)) := by
    have hg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_gradient_map_identity d maps.G sections.gradient_sections.holds (u j)
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d (u j)] with y hy
    exact hy.trans (congrArg (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y)
      (congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => f y) hg.symm))
  obtain ⟨residual, hResidual, _hDual⟩ := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_residual_parent d).exists_source_residual
  have hSource11 (j : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon j) (u j) (du j) (U j) := by
    have hj := hSource j
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData at hj
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data
    exact hj
  obtain ⟨lim, ULimit, selected, _hSourcePin⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_selected_limits d epsilon he he0 u du U
      (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d (u j)) mu residual hResidual hFlux hReaction hSource11
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_regsol_of_selected d maps sections lim ULimit selected

end Wiener.Resolutivity.Obstacle
end

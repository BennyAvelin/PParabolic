/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerDualBudget
public import PParabolic.Existence.Rothe.EulerUniformOperatorGrowth
public import PParabolic.Existence.Rothe.EulerCellMonotonicity
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform dual growth bounds for the actual Euler operator and step path. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetDualHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t‖

/-- The actual time representative of the Euler operator has one dual growth
constant, uniform in the penalty level, graph value, and almost every time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (v : d.V),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorNorm d epsilon he v t ≤
          M * (1 + ‖v‖ ^ (p.val - 1)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  obtain ⟨K, hK, hflux⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_uniform_growth d
  obtain ⟨H, hH, hcoeff⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCoefficients_uniform_ae d
  let H' : ℝ := H * μ.real Set.univ ^ (1 / p.dual.val)
  have hH' : 0 ≤ H' := by
    dsimp [H']
    positivity
  obtain ⟨M, hM, hcombine⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth_from_bounds d K H' hK hH'
  refine ⟨M, hM, ?_⟩
  intro epsilon he v
  filter_upwards [hcoeff, PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_eq_operator_ae d epsilon he v]
      with t hslice ht heq
  have hcoeff' : ∀ᵐ x ∂μ, ‖d.coefficient (x,t)‖ ≤ H :=
    hslice.mono fun _ hx => hx
  have hpen : ∀ w,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht w‖ ≤ H' := by
    intro w
    simpa [H', μ] using
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht H hH hcoeff' w
  have hcommon :
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤
        M * (1 + ‖v‖ ^ (p.val - 1)) :=
    hcombine epsilon he t ht (hflux t ht) hpen v
  change ‖PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t‖ ≤ _
  rw [← heq ht]
  exact hcommon

/-- The graph-dual norm of the piecewise constant Euler operator path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u t‖

/-- The Euler step operator inherits the uniform growth estimate of each
step value. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarUniformGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t ≤
          M * (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ (p.val - 1)) := by
  obtain ⟨M, hM, hgrowth⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorGrowth d
  refine ⟨M, hM, ?_⟩
  intro epsilon he N hN u
  have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorNorm d epsilon he (u k.succ) t ≤
        M * (1 + ‖u k.succ‖ ^ (p.val - 1)) :=
    ae_all_iff.mpr fun k => hgrowth epsilon he (u k.succ)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) d.T)),
      t ∈ Set.Ioo (0 : ℝ) d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hall, htime] with t ht htime
  let tt : PParabolic.FunctionSpaces.Evolution.Time 0 d.T := ⟨t, htime⟩
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN tt
  have hb := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_cell d epsilon he N hN u k t hk
  have hv : PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t = u k.succ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k
      ⟨t, ⟨htime.1, htime.2.le⟩⟩ hk
  rw [hv]
  have hnorm : PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorNorm d epsilon he (u k.succ) t := by
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm PParabolic.Existence.Internal.Existence.Rothe.eulerOperatorNorm
    rw [hb]
  rw [hnorm]
  exact ht k

end Wiener.Existence.Rothe
end

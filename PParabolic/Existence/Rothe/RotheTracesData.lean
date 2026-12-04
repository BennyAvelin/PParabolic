/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesBase
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Bochner classes of the generic Euler step paths and their representatives. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.tracesDataGraphNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.tracesDataGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.tracesDataDualNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.tracesDataDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The Euler step interpolation in the source graph Bochner space. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
  @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) (fun k => u k.succ)

/-- The averaged Euler operator as its source step Bochner class. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega)
      (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k)

/-- A step Bochner class represents any function with the same cell values. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp_ae_of_cells {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (a : Fin N → E) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : ∀ (k : Fin N) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T),
      t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) →
        f t = a k) :
    (fun t => PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN a t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] f := by
  have hstep := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN a q).coeFn_toLp
  filter_upwards [hstep] with t ht
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t
  have hk := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hT hN t
  have hp := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hT hN a k t hk
  change PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN a t = f t
  have ht' : PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (q := q) hT hN a t =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN a t := by
    simpa only [PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp] using ht
  rw [ht', hp]
  exact (hf k t hk).symm

/-- The source step class is represented by the source step path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN u t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) := by
  intro N hN u
  apply PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp_ae_of_cells d.T_pos (show 0 < N by omega)
    (fun k => u k.succ)
  intro k t ht
  have hk : t.val ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using ht
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k
    ⟨t.val, t.property.1, t.property.2.le⟩ hk

/-- Cellwise, averaging the operator along the step path uses its fixed knot. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBCellAverage_eq_barAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) k := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage
  congr 1
  refine @integral_congr_ae ℝ (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) _ _ _ _ ?_
  filter_upwards [ae_restrict_mem (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
    (measurableSet_Ioc)] with t ht
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath_cell d epsilon he N hN u k t ht).symm

/-- The dual step class represents the averaged generic operator path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN u t) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t.val) := by
  apply PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp_ae_of_cells d.T_pos (show 0 < N by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k)
  intro k t ht
  have hk : t.val ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using ht
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_cell d N hN _ k t.val hk]
  exact (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBCellAverage_eq_barAverage d epsilon he N hN u k).symm

end Wiener.Existence.Rothe
end

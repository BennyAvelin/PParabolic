/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Obstacle.Shifted.RemovingRegularization.ParameterCompleteness
import PParabolic.Obstacle.Shifted.RemovingRegularization.FluxError
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle

local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

/-- The fixed source data with only the regularization parameter changed. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2) (δ : C24Parameter) : PParabolic.ShiftedObstacleData n p :=
  { d with delta := δ.val, delta_range := by rw [if_pos hp]; exact δ.property }

/-- The joint product gradient of the selected canonical solution. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  s.maps.G s.lim.u

/-- Fixed-carrier path family, with one ambient HPath for every parameter. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ : C24Parameter) : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) (z δ)

/-- The fixed-measure joint gradient family for the canonical solutions. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ : C24Parameter) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierGradient (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ) (z δ)

/-- The literal data update in the comparison is the same member of the fixed family. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24StageCarrier {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ σ : C24Parameter) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aNeighborhood
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aNeighborhood_open
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aExtension
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aExtension_smooth
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aNeighborhood_contains_closedCylinder
      σ.val (by simp [hp, σ.property])) := by
  have hd : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aNeighborhood
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aNeighborhood_open
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aExtension
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aExtension_smooth
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ).aNeighborhood_contains_closedCylinder
      σ.val (by simp [hp, σ.property]) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp σ := by
    rfl
  exact hd ▸ z σ

private theorem c24_memLp_congr_ae {α : Type*} {E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (q : ℝ≥0∞) (f g : α → E)
    (hfg : f =ᵐ[μ] g) (hf : MemLp f q μ) : MemLp g q μ := by
  refine ⟨hf.1.congr hfg, ?_⟩
  rw [← eLpNorm_congr_ae hfg]
  exact hf.2

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ σ : C24Parameter) :
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y) -
      PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let dδ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ
  let dσ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp σ
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ
  have hμδ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := rfl
  have hμσ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dσ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := rfl
  have hmemδ : MemLp (fun y => G y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ) :=
    MemLp.mono_measure hμδ.le (Lp.memLp G)
  have hmemσ : MemLp (fun y => G y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dσ) :=
    MemLp.mono_measure hμσ.le (Lp.memLp G)
  let gδ := hmemδ.toLp (fun y => G y)
  let gσ := hmemσ.toLp (fun y => G y)
  have hδ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp dδ gδ
  have hσ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp dσ gσ
  have haeδ : (fun y => PParabolic.Existence.Internal.shiftedFlux p dδ.delta dδ.aExtension y (gδ y)) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ] (fun y => PParabolic.Existence.Internal.shiftedFlux p dδ.delta dδ.aExtension y (G y)) := by
    filter_upwards [hmemδ.coeFn_toLp] with y hy
    exact congrArg (PParabolic.Existence.Internal.shiftedFlux p dδ.delta dδ.aExtension y) hy
  have haeσ : (fun y => PParabolic.Existence.Internal.shiftedFlux p dσ.delta dσ.aExtension y (gσ y)) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dσ] (fun y => PParabolic.Existence.Internal.shiftedFlux p dσ.delta dσ.aExtension y (G y)) := by
    filter_upwards [hmemσ.coeFn_toLp] with y hy
    exact congrArg (PParabolic.Existence.Internal.shiftedFlux p dσ.delta dσ.aExtension y) hy
  have hδraw := Wiener.Resolutivity.Obstacle.c24_memLp_congr_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ) p.dual.q _ _ haeδ hδ
  have hσraw := Wiener.Resolutivity.Obstacle.c24_memLp_congr_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dσ) p.dual.q _ _ haeσ hσ
  have hδbase : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (G y))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have ht : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (G y))
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ) := by
      simpa [dδ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt] using hδraw
    exact MemLp.mono_measure hμδ.symm.le ht
  have hσbase : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (G y))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have ht : MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (G y))
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dσ) := by
      simpa [dσ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt] using hσraw
    exact MemLp.mono_measure hμσ.symm.le ht
  exact hδbase.sub hσbase

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    (δ σ : C24Parameter) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError_memLp d hp z δ σ).toLp (fun y =>
    PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y) -
      PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y))


end Wiener.Resolutivity.Obstacle
end

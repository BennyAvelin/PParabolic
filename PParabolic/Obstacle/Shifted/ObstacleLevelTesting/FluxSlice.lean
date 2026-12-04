/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Each source obstacle-flux slice is C¹ near the closed ball with the source coordinate derivative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_flux_slice_C1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) (ht : t ∈ Ioo 0 d.T) :
    IsOpen {x : PParabolic.Space n | (x,t) ∈ d.aNeighborhood} ∧
    closure d.D ⊆ {x : PParabolic.Space n | (x,t) ∈ d.aNeighborhood} ∧
    (∀ i : Fin n, ContDiffOn ℝ 1
      (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t) i)
      {x : PParabolic.Space n | (x,t) ∈ d.aNeighborhood}) ∧
    (∀ (i : Fin n) (x : PParabolic.Space n), x ∈ d.D →
      fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) i) := by
  let U : Set (PParabolic.Space n) := {x | (x,t) ∈ d.aNeighborhood}
  have hmap : Continuous (fun x : PParabolic.Space n => (x,t)) := by fun_prop
  have hU : IsOpen U := d.aNeighborhood_open.preimage hmap
  have hDU : closure d.D ⊆ U := by
    intro x hx
    apply d.aNeighborhood_contains_closedCylinder
    change (x,t) ∈ closure (d.D ×ˢ Ioo 0 d.T)
    rw [closure_prod_eq]
    exact ⟨hx,subset_closure ht⟩
  have hF := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension_contDiffOn_one d
  have hemb : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,t)) := by fun_prop
  have hslice : ContDiffOn ℝ 1 (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t)) U :=
    hF.comp hemb.contDiffOn (fun _ hx => hx)
  have hcoords : ∀ i : Fin n, ContDiffOn ℝ 1
      (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t) i) U := by
    intro i
    exact (PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).contDiff.comp_contDiffOn hslice
  refine ⟨hU,hDU,hcoords,?_⟩
  intro i x hx
  have hxU : x ∈ U := hDU (subset_closure hx)
  have houter : DifferentiableAt ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) (x,t) :=
    (hF.differentiableOn (by norm_num)).differentiableAt (d.aNeighborhood_open.mem_nhds hxU)
  have hinner : DifferentiableAt ℝ (fun x : PParabolic.Space n => (x,t)) x := by fun_prop
  have hid : DifferentiableAt ℝ (fun x : PParabolic.Space n => x) x := by fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => t) x := by fun_prop
  have hp : fderiv ℝ (fun x : PParabolic.Space n => (x,t)) x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ) := by
    simpa using (DifferentiableAt.fderiv_prodMk hid hconst)
  have hsliceD := houter.hasFDerivAt.comp x hinner.hasFDerivAt
  have hcoordD := (PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).hasFDerivAt.comp x hsliceD
  have heq : fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t) i) x =
      (PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).comp ((fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) (x,t)).comp
        (fderiv ℝ (fun x : PParabolic.Space n => (x,t)) x)) := hcoordD.fderiv
  rw [heq,hp]
  rfl
end Wiener.Resolutivity.Obstacle
end

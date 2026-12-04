/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolComparison
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolCommonMaps
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SelectedObjects
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.OpenClosedIntegral
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_comparison_for_c23 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : 2 < p.val) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨0, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) d.T) :
    let G₀ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.G s₁.selected.base.objects.w
    let G₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₂.maps.G s₂.selected.base.objects.w
    let E := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G₁ y) - PParabolic.Existence.Internal.shiftedFlux p 0 B y (G₁ y)
    let V₂ : d.H := s₂.selected.base.objects.U ⟨t,ht⟩
    (1 / 2 : ℝ) * ‖s₁.selected.base.objects.U ⟨t,ht⟩ - V₂‖ ^ 2 +
      (∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then
        inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G₀ y) -
          PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G₁ y)) (G₀ y-G₁ y) else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then ‖E y‖ * ‖G₀ y-G₁ y‖ else 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hσ : if p.val ≤ 2 then 0 < (0 : NNReal) ∧ (0 : NNReal) ≤ 1 else (0 : NNReal) = 0 := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp
  let d₂ := ({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨0, hσ⟩
  let st : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := ⟨t,ht⟩
  let u₂ : d.X := s₂.lim.u
  let g₀ := s₁.maps.G s₁.lim.u
  let g₁ := s₁.maps.G u₂
  let G₀ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.G s₁.selected.base.objects.w
  let G₁ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₂.maps.G s₂.selected.base.objects.w
  let U₂ : ℝ → d.H := s₂.ULimit
  let oldEn := (1 / 2 : ℝ) * ‖s₁.ULimit t-U₂ t‖ ^ 2
  let V₂ : d.H := s₂.selected.base.objects.U st
  let newEn := (1 / 2 : ℝ) * ‖s₁.selected.base.objects.U st-V₂‖ ^ 2
  let oldM := fun y => inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₀ y) -
    PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+g₁ y)) (g₀ y-g₁ y)
  let newM := fun y => inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G₀ y) -
    PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G₁ y)) (G₀ y-G₁ y)
  let oldR := fun y => ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (g₁ y)-PParabolic.Existence.Internal.shiftedFlux p 0 B y (g₁ y)‖ * ‖g₀ y-g₁ y‖
  let newR := fun y => ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G₁ y)-PParabolic.Existence.Internal.shiftedFlux p 0 B y (G₁ y)‖ * ‖G₀ y-G₁ y‖
  have hg₀ : G₀ = g₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit d s₁
  have hg₁ : G₁ = g₁ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_gradient_eq_limit d₂ s₂).trans
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_selected_gradient_maps_agree d N hN B hB hC 0 hσ s₁ s₂ u₂).symm
  have hen : newEn = oldEn :=
    congrArg (fun z : d.H => (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (congrArg₂ (fun x y : d.H => x-y)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit d s₁ st) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_selected_path_eq_limit d₂ s₂ st))
  have hm : newM = oldM :=
    congrArg₂ (fun x z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      fun y => inner ℝ (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+x y) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+z y)) (x y-z y)) hg₀ hg₁
  have hr : newR = oldR :=
    congrArg₂ (fun x z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      fun y => ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (z y)-PParabolic.Existence.Internal.shiftedFlux p 0 B y (z y)‖ * ‖x y-z y‖) hg₀ hg₁
  have hIM : (∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then newM y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t then oldM y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
    (congrArg (fun f : PParabolic.Space n × ℝ → ℝ =>
      ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then f y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hm).trans
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_open_closed_integral d st oldM)
  have hIR : (∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then newR y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t then oldR y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
    (congrArg (fun f : PParabolic.Space n × ℝ → ℝ =>
      ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then f y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hr).trans
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_open_closed_integral d st oldR)
  have hpar : oldEn +
      (∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t then oldM y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) t then oldR y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison d N hN B hB hC 0 hσ s₁ s₂ st
  change newEn + (∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then newM y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    ∫ y, (if y.2 ∈ Set.Ioo (0 : ℝ) t then newR y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  exact (congrArg₂ (fun x y : ℝ => x+y) hen hIM).le.trans (hpar.trans hIR.symm.le)
end Wiener.Resolutivity.Obstacle
end

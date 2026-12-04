/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.SpliceCompetitorSections
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSplicePacket
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolCalculation
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSpliceVI
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSelectedSupport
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison_step2 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (let w₀ := s₁.base.objects.w
     let w₁ : d.X := s₂.base.objects.w
     let u₀ := s₁.lim.u
     let u₁ : d.X := s₂.lim.u
     let v₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceBefore d w₀ w₁ s
     let v₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21SpliceAfter d w₀ w₁ s
     (u₀+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s = v₀) ∧
     (u₁+PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₀-u₁) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s = v₁) ∧
     (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, v₀.1 r =
       (Set.Ioo (0 : ℝ) s.val).indicator (fun r => w₁.1 r) r +
       (Set.Ioo s.val d.T).indicator (fun r => w₀.1 r) r) ∧
     (∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, v₁.1 r =
       (Set.Ioo (0 : ℝ) s.val).indicator (fun r => w₀.1 r) r +
       (Set.Ioo s.val d.T).indicator (fun r => w₁.1 r) r) ∧
     0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d s₁.base.maps.P s₁.base.maps.G
       w₀ s₁.base.objects.derivative v₀ ∧
     0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩) s₂.base.maps.P s₂.base.maps.G
       w₁ s₂.base.objects.derivative v₁) ∧
    (let u : Fin 2 → d.X := ![s₁.lim.u, s₂.lim.u]
     let f : Fin 2 → d.XStar := ![s₁.lim.du, s₂.lim.du]
     let U : Fin 2 → ℝ → d.H := ![s₁.ULimit, s₂.ULimit]
     let P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.P
     let G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.G
     let F₀ := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y)
     let F₁ := fun y => PParabolic.Existence.Internal.shiftedFlux p sigma B y (G (u 1) y)
     let F₂ := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 1) y)
     let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
     let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
     let en := (1 / 2 : ℝ) * ‖U 0 s.val-U 1 s.val‖ ^ 2
     let total := fun y => inner ℝ (F₀ y-F₁ y) (G (u 0) y-G (u 1) y)
     let M := fun y => inner ℝ (F₀ y-F₂ y) (G (u 0) y-G (u 1) y)
     let e := fun y => inner ℝ (F₂ y-F₁ y) (G (u 0) y-G (u 1) y)
     let R := fun y => ‖F₂ y-F₁ y‖ * ‖G (u 0) y-G (u 1) y‖
     let A := fun y => inner ℝ
       (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G (u 0) y) -
         PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G (u 1) y)) (G (u 0) y-G (u 1) y)
     let T₀ := ∫ r, f 0 r (z₀.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
     let T₁ := ∫ r, f 1 r (z₁.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
     let I₀ := ∫ y, inner ℝ (F₀ y) (G z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let I₁ := ∫ y, inner ℝ (F₁ y) (G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let Q₀ := ∫ y, d.q y * P z₀ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let Q₁ := ∫ y, d.q y * P z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let IT := ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then total y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let IM := ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let IE := ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let IR := ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then R y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     let IA := ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then A y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u 0+z₀) y) ∧
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₂.maps.P (u 1+z₁) y) ∧
     0 ≤ T₀+I₀-Q₀ ∧ 0 ≤ T₁+I₁-Q₁ ∧
     T₀+T₁ = -en ∧ Q₀+Q₁ = 0 ∧
     Integrable (fun y => inner ℝ (F₀ y) (G z₀ y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => inner ℝ (F₁ y) (G z₁ y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable M (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧ Integrable e (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then R y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     I₀+I₁ = -IT ∧ IT = IM+IE ∧ -IE ≤ IR ∧
     0 ≤ (T₀+I₀-Q₀)+(T₁+I₁-Q₁) ∧ en+IT ≤ 0 ∧ en+IM ≤ IR ∧
     MemLp F₀ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     MemLp F₁ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     MemLp F₂ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun r => f 0 r (z₀.1 r)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
     Integrable (fun r => f 1 r (z₁.1 r)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
     Integrable (fun y => d.q y * P z₀ y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => d.q y * P z₁ y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     (∀ y, F₀ y-F₁ y =
       (PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G (u 0) y) -
         PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y+G (u 1) y)) + (F₂ y-F₁ y)) ∧
     Integrable A (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then A y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable total (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then total y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
     U 0 0-U 1 0 = 0 ∧
     en+IA ≤ IR) := by
  constructor
  · exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_splice_packet n p d N hN B hB hC sigma hsigma s₁ s₂ s
  · exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison_calculation n p d N hN B hB hC sigma hsigma s₁ s₂ s
end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolMapIdentity
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolVariationalCuts
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolTimeSum
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.FluxCalculation
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.FluxData
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.GradientFluxSum
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.ComparisonAlgebra
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.PairingIntegrability
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueValueCuts
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21TimeVIXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison_time_vi {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let u : Fin 2 → d.X := ![s₁.lim.u, s₂.lim.u]
    let f : Fin 2 → d.XStar := ![s₁.lim.du, s₂.lim.du]
    let U : Fin 2 → ℝ → d.H := ![s₁.ULimit, s₂.ULimit]
    let P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.P
    let G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.G
    let F₀ := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y)
    let F₁ := fun y => PParabolic.Existence.Internal.shiftedFlux p sigma B y (G (u 1) y)
    let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
    let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
    let en := (1 / 2 : ℝ) * ‖U 0 s.val-U 1 s.val‖ ^ 2
    let T₀ := ∫ r, f 0 r (z₀.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
    let T₁ := ∫ r, f 1 r (z₁.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
    let I₀ := ∫ y, inner ℝ (F₀ y) (G z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let I₁ := ∫ y, inner ℝ (F₁ y) (G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let Q₀ := ∫ y, d.q y * P z₀ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let Q₁ := ∫ y, d.q y * P z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u 0+z₀) y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₂.maps.P (u 1+z₁) y) ∧
    0 ≤ T₀+I₀-Q₀ ∧ 0 ≤ T₁+I₁-Q₁ ∧
    T₀+T₁ = -en ∧ Q₀+Q₁ = 0 := by
  let u : Fin 2 → d.X := ![s₁.lim.u, s₂.lim.u]
  let f : Fin 2 → d.XStar := ![s₁.lim.du, s₂.lim.du]
  let U : Fin 2 → ℝ → d.H := ![s₁.ULimit, s₂.ULimit]
  let P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.P
  let G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s₁.maps.G
  let F₀ := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u 0) y)
  let F₁ := fun y => PParabolic.Existence.Internal.shiftedFlux p sigma B y (G (u 1) y)
  let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 0-u 1) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  let en := (1 / 2 : ℝ) * ‖U 0 s.val-U 1 s.val‖ ^ 2
  let T₀ := ∫ r, f 0 r (z₀.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let T₁ := ∫ r, f 1 r (z₁.1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let I₀ := ∫ y, inner ℝ (F₀ y) (G z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let I₁ := ∫ y, inner ℝ (F₁ y) (G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let Q₀ := ∫ y, d.q y * P z₀ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let Q₁ := ∫ y, d.q y * P z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hv := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_variational_cuts n p d N hN B hB hC sigma hsigma s₁ s₂ s
  have hv₀ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u 0+z₀) y := hv.1
  have hv₁ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₂.maps.P (u 1+z₁) y := hv.2.1
  have hvi₀ : 0 ≤ T₀+I₀-Q₀ := hv.2.2.1
  have hvi₁ : 0 ≤ T₁+I₁-Q₁ := hv.2.2.2
  have ht : T₀+T₁ = -en := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_splice_time_sum n p d N hN B hB hC sigma hsigma s₁ s₂ s
  have hq : Q₀+Q₁ = 0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_q_sum_from_cuts d P s₁.sections.value_sections.holds (u 0) (u 1) s

  exact ⟨hv₀,hv₁,hvi₀,hvi₁,ht,hq⟩
end Wiener.Resolutivity.Obstacle
end

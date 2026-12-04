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
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolTimeVI
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolTimeData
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21Step2XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21Step2GraphGroup {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21Step2GraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison_calculation {n : ℕ} {p : PParabolic.Exponent}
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
    en+IA ≤ IR := by
  let u : Fin 2 → d.X := ![s₁.lim.u, s₂.lim.u]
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
  have htv := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_time_spliced_comparison_time_vi n p d N hN B hB hC sigma hsigma s₁ s₂ s
  have hv₀ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u 0+z₀) y := htv.1
  have hv₁ : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s₂.maps.P (u 1+z₁) y := htv.2.1
  have hvi₀ : 0 ≤ T₀+I₀-Q₀ := htv.2.2.1
  have hvi₁ : 0 ≤ T₁+I₁-Q₁ := htv.2.2.2.1
  have ht : T₀+T₁ = -en := htv.2.2.2.2.1
  have hq : Q₀+Q₁ = 0 := htv.2.2.2.2.2
  have hclasses := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_source_flux_classes n p d N hN B hB hC sigma hsigma (G (u 0)) (G (u 1))
  have hF₀ : MemLp F₀ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hclasses.1
  have hF₁ : MemLp F₁ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hclasses.2.1
  have hF₂ : MemLp F₂ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hclasses.2.2.1
  have hflux := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_gradient_flux_sum n p d G s₁.sections.gradient_sections.holds
    (u 0) (u 1) F₀ F₁ hF₀ hF₁ s
  have hiF₀ := hflux.1
  have hiF₁ := hflux.2.1
  have hfluxid : I₀+I₁ = -IT := hflux.2.2
  have hsb := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_flux_split_bound n p d F₀ F₁ F₂ hF₀ hF₁ hF₂ (G (u 0)) (G (u 1)) s
  have hiM : Integrable M (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hsb.1
  have hie : Integrable e (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hsb.2.1
  have hiR : Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hsb.2.2.1
  have hiMc : Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then M y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hsb.2.2.2.1
  have hiec : Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then e y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hsb.2.2.2.2.1
  have hiRc : Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then R y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hsb.2.2.2.2.2.1
  have hsplit : IT = IM+IE := hsb.2.2.2.2.2.2.1
  have herror : -IE ≤ IR := hsb.2.2.2.2.2.2.2
  have halg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_comparison_algebra T₀ T₁ I₀ I₁ Q₀ Q₁ en IT IM IE IR
    hvi₀ hvi₁ ht hq hfluxid hsplit herror

  have hvec := hclasses.2.2.2.1
  have hpoint := hclasses.2.2.2.2
  have hMA : M = A := by
    funext y
    exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (G (u 0) y-G (u 1) y)) (hvec y)
  have hiA : Integrable A (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hMA ▸ hiM
  have hcutMA := congrArg (fun m : PParabolic.Space n × ℝ → ℝ =>
    fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then m y else 0) hMA
  have hiAc : Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then A y else 0)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hcutMA ▸ hiMc
  have hMI : IM = IA := congrArg (fun m : PParabolic.Space n × ℝ → ℝ =>
    ∫ y, m y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hcutMA
  have hparent : en+IA ≤ IR := (congrArg (fun x : ℝ => en+x) hMI).symm.le.trans halg.2.2

  have htime₀ : Integrable (fun r => f 0 r (z₀.1 r)) (PParabolic.FunctionSpaces.timeMeasure d.T) := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_time_pairing_integrable n p d (f 0) z₀
  have htime₁ : Integrable (fun r => f 1 r (z₁.1 r)) (PParabolic.FunctionSpaces.timeMeasure d.T) := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_time_pairing_integrable n p d (f 1) z₁
  have hforcing₀ : Integrable (fun y => d.q y * P z₀ y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_forcing_pairing_integrable n p d (P z₀)
  have hforcing₁ : Integrable (fun y => d.q y * P z₁ y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_forcing_pairing_integrable n p d (P z₁)
  have hitotal : Integrable total (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (hF₀.sub hF₁) ((Lp.memLp (G (u 0))).sub (Lp.memLp (G (u 1))))
  have hitotalcut : Integrable (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then total y else 0) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have hset : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) s.val} :=
      measurableSet_preimage measurable_snd measurableSet_Ioc
    have heq : ({y : PParabolic.Space n × ℝ | y.2 ∈ Set.Ioc (0 : ℝ) s.val}.indicator total) =
        (fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then total y else 0) := by
      funext y
      simp [Set.indicator]
    exact heq ▸ hitotal.indicator hset
  have hzero : U 0 0-U 1 0 = 0 := by
    have hz := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_common_time_data d N hN B hB hC sigma hsigma s₁ s₂
    exact (congrArg₂ (fun a b : d.H => a-b) (hz.2.1 0) (hz.2.1 1)).trans (sub_self 0)
  exact ⟨hv₀, hv₁, hvi₀, hvi₁, ht, hq,
    hiF₀, hiF₁, hiM, hie, hiR, hiMc, hiec, hiRc,
    hfluxid, hsplit, herror, halg.1, halg.2.1, halg.2.2,
    hF₀, hF₁, hF₂, htime₀,
    htime₁,
    hforcing₀, hforcing₁,
    hpoint, hiA, hiAc, hitotal, hitotalcut, hzero, hparent⟩

end Wiener.Resolutivity.Obstacle
end

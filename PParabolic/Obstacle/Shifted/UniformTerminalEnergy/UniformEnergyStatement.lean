/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.EnergyEstimate
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.EnergyFromRegularizedSolution
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import Mathlib.Order.Filter.Defs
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

private theorem c20Step1TimeEstimateOfC14 (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (w : d.X) (f : d.XStar) (U : ℝ → d.H)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U)
    (c C : ℝ)
    (hcoer : ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ (a z : PParabolic.HilbertVec n),
        c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
        (2 < p.val → c * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z)) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      if p.val ≤ 2 then
        (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
            C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
      else
        (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
  let UPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U _hC14.1
  have hUPathClosed (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : UPath s = U s.val := rfl
  have hCore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 p d maps sections w f mu U _hC14
  have hEnergyPath : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖UPath s‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y))
            (maps.G w y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * maps.P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro s
    simpa only [hUPathClosed s] using hCore.2.1 s
  have hAt := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_integrated_at_time_with_constants c C hcoer d
    maps.P maps.G w UPath mu hEnergyPath ⟨hCore.2.2.1, hCore.2.2.2⟩
  intro s
  simpa only [hUPathClosed s] using hAt s

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (U : ℝ → d.H)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y))
          (maps.G w y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        (d.q y + mu y) * maps.P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_contact_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    mu y * maps.P w y = mu y * d.psiExtension y

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_reaction_sign_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * maps.P w y ≤ 0

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_barrier_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) : Prop :=
  ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |maps.P w y| ≤ y.2 * ‖d.q‖

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_pointwise_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) : Prop :=
  ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y * maps.P w y ≤ y.2 * ‖d.q‖ ^ 2

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_integral_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) : Prop :=
  ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => d.q y * maps.P w y) ≤
      s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_flux_coercivity_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (c C : ℝ) : Prop :=
  ∀ y, c * ‖maps.G w y‖ ^ p.val -
      C * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y)) (maps.G w y) ∧
    (2 < p.val → c * ‖maps.G w y‖ ^ p.val ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y)) (maps.G w y))

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (U : ℝ → d.H) (c C : ℝ) : Prop :=
  ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    if p.val ≤ 2 then
      (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
          c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
        C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
          C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
    else
      (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
          c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
        s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_assertion PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_contact_assertion
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_reaction_sign_assertion PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_barrier_assertion PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_pointwise_assertion
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_integral_assertion PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_flux_coercivity_assertion
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion

private theorem cData_C20_step1_energy_claim (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (w : d.X) (f : d.XStar) (U : ℝ → d.H)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y))
            (maps.G w y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * maps.P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 p d maps _sections w f mu U _hC14).2.1

private theorem cData_C20_step1_contact_claim (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (w : d.X) (f : d.XStar) (U : ℝ → d.H)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu y * maps.P w y = mu y * d.psiExtension y := by
  have hcontact := _hC14.2.2.2.2.2.2.2
  filter_upwards [hcontact] with y hy
  calc
    mu y * maps.P w y =
        mu y * (maps.P w y - d.psiExtension y) + mu y * d.psiExtension y := by ring
    _ = mu y * d.psiExtension y := by rw [hy]; ring

private theorem cData_C20_step1_reaction_sign_claim (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (w : d.X) (f : d.XStar) (U : ℝ → d.H)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * maps.P w y ≤ 0 := by
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 p d maps _sections w f mu U _hC14).2.2.1

private theorem cData_C20_step1_barrier_claim (p : PParabolic.Exponent) {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (w : d.X) (f : d.XStar) (U : ℝ → d.H)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |maps.P w y| ≤ y.2 * ‖d.q‖ := by
  have hCore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 p d maps sections w f mu U hC14
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_barrier_abs d maps.P w hCore.1

private theorem cData_C20_step1_forcing_pointwise_claim (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (w : d.X) (f : d.XStar)
    (U : ℝ → d.H) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.q y * maps.P w y ≤ y.2 * ‖d.q‖ ^ 2 := by
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 p d maps _sections w f mu U _hC14).2.2.2

private theorem cData_C20_step1_forcing_integral_claim (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (w : d.X) (f : d.XStar)
    (U : ℝ → d.H) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d s.val (fun y => d.q y * maps.P w y) ≤
        s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_forcing_integral_bound d maps.P w
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 p d maps _sections w f mu U _hC14).2.2.2

private theorem cData_C20_step1_flux_coercivity_claim (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (c C : ℝ)
    (hcoer : ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ (a z : PParabolic.HilbertVec n),
        c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
        (2 < p.val → c * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z)) :
    ∀ y, c * ‖maps.G w y‖ ^ p.val -
        C * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y))
            (maps.G w y) ∧
      (2 < p.val → c * ‖maps.G w y‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y))
            (maps.G w y)) := by
  have hdelta : 2 < p.val → d.delta = 0 := by
    intro hp
    have hr := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hr
    exact hr
  intro y
  have h := hcoer d.dimension_pos d.delta hdelta (d.aExtension y) (maps.G w y)
  simpa [PParabolic.Existence.Internal.shiftedFlux] using h

private theorem cData_C20_step1_time_estimate_claim (p : PParabolic.Exponent) {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (w : d.X) (f : d.XStar)
    (U : ℝ → d.H) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U)
    (c C : ℝ)
    (hcoer : ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ (a z : PParabolic.HilbertVec n),
        c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
        (2 < p.val → c * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z)) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      if p.val ≤ 2 then
        (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
            C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
      else
        (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
  exact c20Step1TimeEstimateOfC14 p d maps sections w f U mu hC14 c C hcoer

private theorem cData_C20_step1_flux_constants (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ a z : PParabolic.HilbertVec n,
        c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
        (2 < p.val → c * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) := by
  exact @PParabolic.Existence.Internal.shiftedFlux_coercivity p

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_assertions {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X)
    (U : ℝ → d.H) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (c C : ℝ) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_assertion d maps w U mu ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_contact_assertion d maps w mu ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_reaction_sign_assertion d maps w mu ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_barrier_assertion d maps w ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_pointwise_assertion d maps w ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_integral_assertion d maps w ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_flux_coercivity_assertion d maps w c C ∧
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_assertions

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete_statement (p : PParabolic.Exponent) : Prop :=
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar)
        (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
        (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_assertions d maps w U mu c C

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete_statement

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete (p : PParabolic.Exponent) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete_statement p := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete_statement
  have hConstants := Wiener.Resolutivity.Obstacle.cData_C20_step1_flux_constants p
  let c : ℝ := Classical.choose hConstants
  have hAfterC : ∃ C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
        (2 < p.val → δ = 0) → ∀ a z : PParabolic.HilbertVec n,
          c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
          (2 < p.val → c * ‖z‖ ^ p.val ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) :=
    Classical.choose_spec hConstants
  let C : ℝ := Classical.choose hAfterC
  have hAfterConstants : 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
        (2 < p.val → δ = 0) → ∀ a z : PParabolic.HilbertVec n,
          c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
          (2 < p.val → c * ‖z‖ ^ p.val ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) :=
    Classical.choose_spec hAfterC
  have hc : 0 < c := hAfterConstants.1
  have hC : 0 < C := hAfterConstants.2.1
  have hcoer : ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ (a z : PParabolic.HilbertVec n),
        c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
        (2 < p.val → c * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) := hAfterConstants.2.2
  refine ⟨c, C, hc, hC, ?_⟩
  intro n d maps _sections w f U mu _hC14
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_assertions
  have hEnergy := @Wiener.Resolutivity.Obstacle.cData_C20_step1_energy_claim p n d maps _sections w f U mu _hC14
  have hContact := @Wiener.Resolutivity.Obstacle.cData_C20_step1_contact_claim p n d maps _sections w f U mu _hC14
  have hReaction := @Wiener.Resolutivity.Obstacle.cData_C20_step1_reaction_sign_claim p n d maps _sections w f U mu _hC14
  have hBarrier := @Wiener.Resolutivity.Obstacle.cData_C20_step1_barrier_claim p n d maps _sections w f U mu _hC14
  have hForcingPointwise :=
    @Wiener.Resolutivity.Obstacle.cData_C20_step1_forcing_pointwise_claim p n d maps _sections w f U mu _hC14
  have hForcingIntegral :=
    @Wiener.Resolutivity.Obstacle.cData_C20_step1_forcing_integral_claim p n d maps _sections w f U mu _hC14
  have hFlux := @Wiener.Resolutivity.Obstacle.cData_C20_step1_flux_coercivity_claim p n d maps w c C hcoer
  have hTime :=
    @Wiener.Resolutivity.Obstacle.cData_C20_step1_time_estimate_claim p n d maps _sections w f U mu _hC14 c C hcoer
  have hEnergyResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_assertion d maps w U mu := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_assertion] using hEnergy
  have hContactResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_contact_assertion d maps w mu := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_contact_assertion] using hContact
  have hReactionResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_reaction_sign_assertion d maps w mu := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_reaction_sign_assertion] using hReaction
  have hBarrierResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_barrier_assertion d maps w := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_barrier_assertion] using hBarrier
  have hForcingPointwiseResult :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_pointwise_assertion d maps w := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_pointwise_assertion] using hForcingPointwise
  have hForcingIntegralResult :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_integral_assertion d maps w := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_forcing_integral_assertion] using hForcingIntegral
  have hFluxResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_flux_coercivity_assertion d maps w c C := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_flux_coercivity_assertion] using hFlux
  have hTimeResult : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion] using hTime
  exact ⟨hEnergyResult, hContactResult, hReactionResult, hBarrierResult,
    hForcingPointwiseResult, hForcingIntegralResult, hFluxResult, hTimeResult⟩

end Wiener.Resolutivity.Obstacle
end

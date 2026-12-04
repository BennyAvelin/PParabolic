/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.PointwiseTimeEstimate
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.SupremumFromTimeEstimate
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedSolutionBarrier
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergySupport
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.EnergyEstimate
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X)
    (UPath : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (Cₚ : ℝ) : Prop :=
  ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d UPath t +
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) t.val ≤
      Cₚ * (if p.val ≤ 2 then
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val +
          (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val +
          t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val
      else
        t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val)

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2_statement (p : PParabolic.Exponent) : Prop :=
    ∃ c C Cₚ : ℝ, 0 < c ∧ 0 < C ∧ 0 < Cₚ ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar)
        (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) →
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1) Cₚ)

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2_statement

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2 (p : PParabolic.Exponent) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2_statement p := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2_statement
  have hprovider := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_from_complete p
  let c : ℝ := Classical.choose hprovider
  have hAfterC : ∃ C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar) (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C :=
    Classical.choose_spec hprovider
  let C : ℝ := Classical.choose hAfterC
  have hAfterConstants : 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar) (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C :=
    Classical.choose_spec hAfterC
  have hc : 0 < c := hAfterConstants.1
  have hC : 0 < C := hAfterConstants.2.1
  have htimeProvider : ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
      (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
      (w : d.X) (f : d.XStar) (U : ℝ → d.H)
      (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C := hAfterConstants.2.2
  let Cₚ : ℝ := (2 + 1 / c) * max C 1
  have hCp : 0 < Cₚ := by
    dsimp [Cₚ]
    positivity
  refine ⟨c, C, Cₚ, hc, hC, hCp, ?_⟩
  intro n d maps _sections w f U mu hC14
  let UPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1
  have htimeRaw : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C :=
    htimeProvider d maps _sections w f U mu hC14
  have htimePath : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      if p.val ≤ 2 then
        (1 / 2 : ℝ) * ‖UPath s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
            C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
      else
        (1 / 2 : ℝ) * ‖UPath s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val := by
    have hpath (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : UPath s = U s.val := rfl
    intro s
    have hs := htimeRaw s
    simpa only [hpath s] using hs
  have hfinal : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w UPath Cₚ := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion
    intro t
    simpa only [Cₚ] using
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_from_time d maps w UPath c C hc hC htimePath t
  exact ⟨htimeRaw, hfinal⟩

end Wiener.Resolutivity.Obstacle
end

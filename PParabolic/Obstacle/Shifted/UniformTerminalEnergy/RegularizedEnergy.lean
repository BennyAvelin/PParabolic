/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergySupremum
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_statement (p : PParabolic.Exponent) : Prop :=
  ∃ Cₚ : ℝ, 0 < Cₚ ∧
    ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
      (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
      (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
      (w : d.X) (f : d.XStar) (U : ℝ → d.H)
      (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1) Cₚ

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_statement

/-- The time energy estimate for the same solution and reaction, with its
constant chosen from the exponent before any data are fixed. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy (p : PParabolic.Exponent) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_statement p := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_statement
  have hstep2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2 p
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_step2_statement at hstep2
  let c : ℝ := Classical.choose hstep2
  have hAfterC : ∃ C : ℝ, ∃ Cₚ : ℝ, 0 < c ∧ 0 < C ∧ 0 < Cₚ ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar) (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) →
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1) Cₚ) :=
    Classical.choose_spec hstep2
  let C : ℝ := Classical.choose hAfterC
  have hAfterC' : ∃ Cₚ : ℝ, 0 < c ∧ 0 < C ∧ 0 < Cₚ ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar) (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) →
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1) Cₚ) :=
    Classical.choose_spec hAfterC
  let Cₚ : ℝ := Classical.choose hAfterC'
  have hBody : 0 < c ∧ 0 < C ∧ 0 < Cₚ ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar) (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) →
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1) Cₚ) :=
    Classical.choose_spec hAfterC'
  refine ⟨Cₚ, hBody.2.2.1, ?_⟩
  intro n d maps sections w f U mu hC14
  have hcomplete := hBody.2.2.2 d maps sections w f U mu hC14
  exact hcomplete.2

end Wiener.Resolutivity.Obstacle
end

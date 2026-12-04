/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.UniformEnergyStatement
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_from_complete (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
        (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
        (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
        (w : d.X) (f : d.XStar) (U : ℝ → d.H)
        (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U →
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_time_estimate_assertion d maps w U c C := by
  have hstatement : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete_statement p :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete p
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_complete_statement at hstatement
  obtain ⟨c, C, hc, hC, hcomplete⟩ := hstatement
  refine ⟨c, C, hc, hC, ?_⟩
  intro n d maps _sections w f U mu hC14
  have hpack := hcomplete d maps _sections w f U mu hC14
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_assertions at hpack
  exact hpack.2.2.2.2.2.2.2

end Wiener.Resolutivity.Obstacle
end

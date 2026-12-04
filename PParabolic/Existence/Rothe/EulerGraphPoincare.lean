/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergyCore
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The positive-constant eLpNorm Poincare endpoint for an evolution graph. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The value projection of the source graph is controlled by its gradient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_graph_poincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : d.V,
      (eLpNorm (fun x => v.val.fst.val.fst x) p.q (volume.restrict d.D)).toReal ≤
        R * (eLpNorm (fun x => v.val.fst.val.snd x) p.q (volume.restrict d.D)).toReal := by
  obtain ⟨C, hC, hP⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPoincare d
  refine ⟨C + 1, by linarith, ?_⟩
  intro v
  have hvalue :
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ =
        (eLpNorm (fun x => v.val.fst.val.fst x) p.q
          (volume.restrict d.D)).toReal := by
    change ‖v.val.fst.val.fst‖ = _
    rw [Lp.norm_def]
  have hgradient :
      ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ =
        (eLpNorm (fun x => v.val.fst.val.snd x) p.q
          (volume.restrict d.D)).toReal := by
    change ‖v.val.fst.val.snd‖ = _
    rw [Lp.norm_def]
  calc
    _ = ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ :=
      hvalue.symm
    _ ≤ C * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ := hP v
    _ ≤ (C + 1) * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = (C + 1) *
        (eLpNorm (fun x => v.val.fst.val.snd x) p.q
          (volume.restrict d.D)).toReal := by rw [hgradient]

end Wiener.Existence.Rothe

end

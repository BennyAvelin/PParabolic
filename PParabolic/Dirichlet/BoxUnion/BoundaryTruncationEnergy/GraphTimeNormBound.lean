/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.GraphNormBound
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointTimeNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The Bochner mixed-graph norm is bounded by the three component
Bochner norms of the same graph-valued time path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_time_norm_components {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → PParabolic.MixedGraph p hD) (hw : AEStronglyMeasurable w μ)
    (hv : AEStronglyMeasurable (fun t => (w t).val.fst.val.fst) μ)
    (hg : AEStronglyMeasurable (fun t => (w t).val.fst.val.snd) μ)
    (h2 : AEStronglyMeasurable (fun t => (w t).val.snd) μ) :
    eLpNorm w p.q μ ≤ eLpNorm (fun t => (w t).val.fst.val.fst) p.q μ +
      eLpNorm (fun t => (w t).val.fst.val.snd) p.q μ +
      eLpNorm (fun t => (w t).val.snd) p.q μ := by
  let f := fun t => ‖(w t).val.fst.val.fst‖
  let g := fun t => ‖(w t).val.fst.val.snd‖
  let h := fun t => ‖(w t).val.snd‖
  have hr : 1 ≤ p.q := (inferInstance : Fact (1 ≤ p.q)).out
  have hs : eLpNorm (f+g+h) p.q μ ≤ eLpNorm f p.q μ + eLpNorm g p.q μ + eLpNorm h p.q μ :=
    (eLpNorm_add_le hr).trans (add_le_add (eLpNorm_add_le hr) le_rfl)
  calc
    eLpNorm w p.q μ ≤ eLpNorm (f+g+h) p.q μ := by
      apply eLpNorm_mono hw
      intro t
      change ‖w t‖ ≤ ‖f t + g t + h t‖
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f,g,h]; positivity)]
      exact PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.dd36_source_graph_norm_components p hD (w t)
    _ ≤ _ := by simpa only [f, g, h, eLpNorm_norm _ hv, eLpNorm_norm _ hg, eLpNorm_norm _ h2] using hs
end Wiener.Resolutivity.Dirichlet
end

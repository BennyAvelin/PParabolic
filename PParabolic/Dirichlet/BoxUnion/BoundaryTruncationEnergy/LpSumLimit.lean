/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceJointFieldLimits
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

/-- The sum of two strongly converging Lp fields converges strongly; the
measurability requirements apply only eventually along the original filter. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_eLpNorm_sum_limit {α X ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {l : Filter ι} (f g : ι → α → X) (F G : α → X)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x => f i x - F x) μ ∧
      AEStronglyMeasurable (fun x => g i x - G x) μ)
    (hf : Tendsto (fun i => eLpNorm (fun x => f i x - F x) r μ) l (𝓝 0))
    (hg : Tendsto (fun i => eLpNorm (fun x => g i x - G x) r μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => (f i x + g i x) - (F x + G x)) r μ) l (𝓝 0) := by
  have hsum : Tendsto (fun i => eLpNorm (fun x => f i x - F x) r μ +
      eLpNorm (fun x => g i x - G x) r μ) l (𝓝 0) := by simpa using hf.add hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [hm] with i hi
    have h := eLpNorm_add_le hi.1 hi.2 hr
    have heq : (fun x => (f i x + g i x) - (F x + G x)) =
        (fun x => f i x - F x) + (fun x => g i x - G x) := by
      funext x
      simp only [Pi.add_apply]
      abel
    rw [heq]
    exact h
end Wiener.Resolutivity.Dirichlet
end

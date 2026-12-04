/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphComponentsMeasurable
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

/-- Strong convergence of the three exact time-component fields entails
strong convergence in the mixed graph time norm. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_convergence_of_components {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) {l : Filter ι} (w : ι → α → PParabolic.MixedGraph p hD)
    (z : α → PParabolic.MixedGraph p hD) (hz : MemLp z p.q μ)
    (hw : ∀ᶠ i in l, MemLp (w i) p.q μ)
    (hv : Tendsto (fun i => eLpNorm (fun t => (w i t - z t).val.fst.val.fst) p.q μ) l (𝓝 0))
    (hg : Tendsto (fun i => eLpNorm (fun t => (w i t - z t).val.fst.val.snd) p.q μ) l (𝓝 0))
    (h2 : Tendsto (fun i => eLpNorm (fun t => (w i t - z t).val.snd) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun t => w i t - z t) p.q μ) l (𝓝 0) := by
  have hsum : Tendsto (fun i => eLpNorm (fun t => (w i t - z t).val.fst.val.fst) p.q μ +
      eLpNorm (fun t => (w i t - z t).val.fst.val.snd) p.q μ +
      eLpNorm (fun t => (w i t - z t).val.snd) p.q μ) l (𝓝 0) := by
    simpa using (hv.add hg).add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [hw] with i hi
    exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_components_memLp p hD μ (fun t => w i t - z t) (hi.sub hz)).2.2.2
end Wiener.Resolutivity.Dirichlet
end

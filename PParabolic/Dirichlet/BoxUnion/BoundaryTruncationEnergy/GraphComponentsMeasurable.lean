/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphTimeNormBound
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

/-- Every Lp-in-time source graph path has Lp-in-time value, gradient,
and L2 value components, so the graph time-norm bound applies. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_components_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → PParabolic.MixedGraph p hD) (hw : MemLp w p.q μ) :
    MemLp (fun t => (w t).val.fst.val.fst) p.q μ ∧
    MemLp (fun t => (w t).val.fst.val.snd) p.q μ ∧
    MemLp (fun t => (w t).val.snd) p.q μ ∧
    eLpNorm w p.q μ ≤ eLpNorm (fun t => (w t).val.fst.val.fst) p.q μ +
      eLpNorm (fun t => (w t).val.fst.val.snd) p.q μ + eLpNorm (fun t => (w t).val.snd) p.q μ := by
  let Z : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    (WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp (PParabolic.MixedGraph p hD).subtypeL
  let P : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p D := (PParabolic.FunctionSpaces.ZeroTraceClass p hD).subtypeL.comp Z
  let V : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.fstL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).comp P
  let G : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).comp P
  have hv : MemLp (fun t => (w t).val.fst.val.fst) p.q μ := V.comp_memLp' hw
  have hg : MemLp (fun t => (w t).val.fst.val.snd) p.q μ := G.comp_memLp' hw
  have h2 : MemLp (fun t => (w t).val.snd) p.q μ := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).comp_memLp' hw
  exact ⟨hv,hg,h2,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_time_norm_components p hD μ w
    hw.aestronglyMeasurable hv.aestronglyMeasurable hg.aestronglyMeasurable h2.aestronglyMeasurable⟩
end Wiener.Resolutivity.Dirichlet
end

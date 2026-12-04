/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The exact closure-of-supported-smooth characterization of zero-trace classes. -/
module

public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
namespace Wiener
end Wiener


/-! Approximation-defined W10 witnesses are exactly the source closure in the Sobolev norm. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- A genuine W10 witness supplies an actual supported-smooth class sequence
 converging in the manuscript's Euclidean p-Sobolev norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {z : PParabolic.FunctionSpaces.SobolevLpPair p D} (hz : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D z) :
    z ∈ closure (PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) := by
  obtain ⟨w, hwv, hwg⟩ := hz
  let zs : ℕ → PParabolic.FunctionSpaces.SobolevLpPair p D := fun k => PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (w.approx k)
    (w.approx_smooth k) (w.approx_hasCompactSupport k)
  have hmem (k : ℕ) : zs k ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D :=
    ⟨w.approx k, w.approx_smooth k, w.approx_hasCompactSupport k,
      w.approx_support_subset k, rfl⟩
  have hF (k : ℕ) : MemLp (w.approx k) p.q (volume.restrict D) :=
    ((w.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (w.approx_hasCompactSupport k)).restrict D
  have hG (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (w.approx k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (w.approx_smooth k) (w.approx_hasCompactSupport k)
  have hvalraw : Tendsto (fun k => eLpNorm
      (fun x => w.approx k x - z.fst x) p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply w.tendsto_approx.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hwv.symm)
  have hcoord (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (w.approx k) x i - z.snd x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply (w.tendsto_approx_grad i).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [hwg] with x hx
    rw [hx]
    rfl
  have hgradraw : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (w.approx k) x - z.snd x)
      p.q (volume.restrict D)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((hG k).sub (Lp.memLp z.snd)).aestronglyMeasurable) hcoord
  have hval : Tendsto (fun k => (zs k).fst) atTop (𝓝 z.fst) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => w.approx k) hF
      (z.fst : PParabolic.Space n → ℝ) (Lp.memLp z.fst)).2 hvalraw
    simpa only [zs, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst, Lp.toLp_coeFn] using! ht
  have hgrad : Tendsto (fun k => (zs k).snd) atTop (𝓝 z.snd) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (w.approx k)) hG
      (z.snd : PParabolic.Space n → PParabolic.HilbertVec n) (Lp.memLp z.snd)).2 hgradraw
    simpa only [zs, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd, Lp.toLp_coeFn] using! ht
  have htprod := hval.prodMk_nhds hgrad
  have ht := (WithLp.prod_continuous_toLp p.q _ _).tendsto (z.fst, z.snd) |>.comp htprod
  have hfull : Tendsto zs atTop (𝓝 z) := by
    simpa only [Function.comp_def] using! ht
  exact (mem_closure_iff_seq_limit).2 ⟨zs, hmem, hfull⟩

/-- The actual zero-trace subspace is exactly the closure of C_c^∞ in the
 source norm, without a bounded-domain or trace-operator premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.zeroTraceGraph_eq_closure_supportedSmoothPairs {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    (PParabolic.FunctionSpaces.zeroTraceGraph p hD : Set (PParabolic.FunctionSpaces.SobolevLpPair p D)) = closure (PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) := by
  apply Set.Subset.antisymm
  · intro z hz
    exact PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs p hz
  · exact closure_minimal (PParabolic.FunctionSpaces.Internal.supportedSmoothPairs_subset_zeroTraceGraph p hD)
      (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p hD)

/-- The literal source closure characterization for each actual AE-class pair. -/
private theorem isZeroTracePair_iff_mem_closure_supportedSmoothPairs {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.FunctionSpaces.SobolevLpPair p D) :
    PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D z ↔ z ∈ closure (PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) := by
  change z ∈ (PParabolic.FunctionSpaces.zeroTraceGraph p hD : Set (PParabolic.FunctionSpaces.SobolevLpPair p D)) ↔ _
  rw [PParabolic.FunctionSpaces.Internal.zeroTraceGraph_eq_closure_supportedSmoothPairs p hD]

/-- The zero-trace subspace is exactly the C_c^∞ closure inside full W1p,
 with its inherited source norm rather than an independently postulated topology. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD : Set (PParabolic.Sobolev p hD)) =
      closure {u : PParabolic.Sobolev p hD | u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} := by
  have himage : Subtype.val '' {u : PParabolic.Sobolev p hD | u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} =
      PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact hu
    · intro z hz
      refine ⟨⟨z, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD
        (PParabolic.FunctionSpaces.Internal.supportedSmoothPairs_subset_zeroTraceGraph p hD hz)⟩, hz, rfl⟩
  have hc := IsEmbedding.subtypeVal.closure_eq_preimage_closure_image
    {u : PParabolic.Sobolev p hD | u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D}
  rw [himage, ← PParabolic.FunctionSpaces.Internal.zeroTraceGraph_eq_closure_supportedSmoothPairs p hD] at hc
  exact hc.symm

end Wiener
end

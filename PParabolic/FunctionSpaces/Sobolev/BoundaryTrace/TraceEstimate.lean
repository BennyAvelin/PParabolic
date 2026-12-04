/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceEstimate.Localization
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.GraphEstimate
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Uniform global boundary trace control assembled from original Lipschitz geometry. -/
public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Wiener.BoundaryTrace

theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_trace_estimate {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
      MemLp (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
      (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤ C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ := by
  have hbounded : Bornology.IsBounded D :=
    hDopen.interior_eq ▸ hDbdd.subset interior_subset
  apply PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_trace_estimate_of_local_patch_estimates p hbounded
  intro x hx
  obtain ⟨r, hr, e, he, K, g, hg, hg0, hchart⟩ := hDlip x hx
  let U : Set (PParabolic.Space n) := {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r}
  have ho : IsOpen U := isOpen_lt
    (((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm)
    continuous_const
  have hb : Bornology.IsBounded U := by
    have hs : U ⊆ (fun z : PParabolic.HilbertVec n => x + z.toVec) '' Metric.closedBall 0 r := by
      intro y hy
      refine ⟨PParabolic.HilbertVec.ofVec (y - x), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hy.le
      · change x + (PParabolic.HilbertVec.ofVec (y - x)).toVec = y
        rw [PParabolic.HilbertVec.toVec_ofVec]
        abel
    exact ((isCompact_closedBall (0 : PParabolic.HilbertVec n) r).image
      (continuous_const.add (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous)).isBounded.subset hs
  have hxin : x ∈ U := by
    change ‖(PParabolic.HilbertVec.ofVecL n) (x - x)‖ < r
    simpa only [sub_self, map_zero, norm_zero] using hr
  refine ⟨U, ho, hb, hxin, ?_⟩
  exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphPatch_trace_estimate hn p hr he hg hg0 hchart
end Wiener.BoundaryTrace

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.PatchGeometry
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Assembly
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Genuine up-to-boundary density for the full original Sobolev class. -/

public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.BoundaryTrace

/-- Up-to-boundary density in the original full Euclidean p-sum Sobolev norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_globalSmoothClass_approx {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (z : PParabolic.Sobolev p hD) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc - z‖ < ε ∧
      (((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc).val.fst : PParabolic.Space n → ℝ)
        =ᵐ[volume.restrict D] φ) ∧
      (((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
        =ᵐ[volume.restrict D] PParabolic.FunctionSpaces.smoothSpatialGradient φ) := by
  have _dimension := hn
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := z.val.fst
      grad := fun x i => z.val.snd x i
      memLp := Lp.memLp z.val.fst
      gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
      hasWeakGradient := z.property }
  obtain ⟨J, χ, hχ, hcχ, hsum, s, hs, r, hr, hguard⟩ :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_finite_mollification_partition hD hb hl
  obtain ⟨φ, hφ, hc, hv, hg⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_smooth_sequence_of_mollification_partition
    p hD hb u χ hχ hcχ hsum s hs r hr hguard
  have ht := PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_globalSmoothClass_of_raw p hD z φ hφ hc hv hg
  have herr : Tendsto (fun k => ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hc k)-z‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (ht.sub (tendsto_const_nhds (x := z))).norm
  obtain ⟨k, hk⟩ := (herr.eventually (gt_mem_nhds hε)).exists
  exact ⟨φ k, hφ k, hc k, hk, PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD (φ k) (hφ k) (hc k)⟩

end Wiener.BoundaryTrace
end

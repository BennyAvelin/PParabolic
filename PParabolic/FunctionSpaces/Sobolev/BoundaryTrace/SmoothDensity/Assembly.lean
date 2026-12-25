/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Convergence
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Mollifier
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Concrete finite-patch approximation and recombination of the original physical gradients. -/
public section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution BigOperators
noncomputable section
namespace Wiener.BoundaryTrace

/-- Internal finite-patch assembly. The final source theorem produces every partition,
shift, radius, and geometric guard from its original domain data. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_smooth_sequence_of_mollification_partition {n : ℕ} {ι : Type*} [Fintype ι]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (χ : ι → PParabolic.Space n → ℝ)
    (hχ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j)) (hcχ : ∀ j, HasCompactSupport (χ j))
    (hsum : ∀ x ∈ D, ∑ j, χ j x = 1)
    (s : ι → ℕ → PParabolic.Space n) (hs : ∀ j, Tendsto (s j) atTop (𝓝 0))
    (r : ι → ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (hr : ∀ j, Tendsto (fun k => (r j k).val) atTop (𝓝 0))
    (hguard : ∀ j k, ∀ x ∈ D, ∀ y ∈ tsupport (χ j),
      ‖x+s j k-y‖ ≤ (r j k).val → y ∈ D) :
    ∃ φ : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧ (∀ k, HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x-u.toFun x) p.q (volume.restrict D))
        atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) p.q (volume.restrict D))
        atTop (𝓝 0) := by
  classical
  let F : ι → PParabolic.Space n → ℝ := fun j => D.indicator (fun x => χ j x*u.toFun x)
  let G : ι → Fin n → PParabolic.Space n → ℝ := fun j i => D.indicator
    (fun x => χ j x*u.grad x i+u.toFun x*fderiv ℝ (χ j) x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hF (j : ι) : MemLp (F j) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p u.memLp (hχ j) (hcχ j))
  have hG (j : ι) (i : Fin n) : MemLp (G j i) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2
      ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul p hD u (χ j) (hχ j) (hcχ j)).gradMemLp i)
  have hFc (j : ι) : HasCompactSupport (F j) := by
    apply HasCompactSupport.of_support_subset_isCompact (hcχ j).isCompact
    intro x hx
    by_contra hxx
    apply hx
    have hzero := image_eq_zero_of_notMem_tsupport hxx
    by_cases hxD : x ∈ D
    · simp only [F, indicator_of_mem hxD, hzero, zero_mul]
    · simp only [F, indicator_of_notMem hxD]
  let a : ι → ℕ → PParabolic.Space n → ℝ := fun j k x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j k) (F j) (x+s j k)
  have hac (j : ι) (k : ℕ) : HasCompactSupport (a j k) :=
    ((PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r j k)).convolution
      (lsmul ℝ ℝ) (hFc j)).comp_homeomorph (Homeomorph.addRight (s j k))
  have ha (j : ι) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a j k) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p (hF j) (r j k)).comp (contDiff_id.add contDiff_const)
  have hda (j : ι) (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ D) (i : Fin n) :
      fderiv ℝ (a j k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j k) (G j i) (x+s j k) := by
    have hinner : HasFDerivAt (fun y : PParabolic.Space n => y+s j k)
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := (hasFDerivAt_id x).add_const (s j k)
    have houter := ((PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p (hF j) (r j k)).differentiable
      (by norm_num)).differentiableAt.hasFDerivAt (x := x+s j k)
    have htrans : HasFDerivAt (a j k)
        (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j k) (F j)) (x+s j k)) x := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using houter.comp x hinner
    rw [htrans.fderiv]
    exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.fderiv_smooth_localized p hD hb u (hχ j) (hcχ j) (r j k) (x+s j k)
      (fun y hy hyerr => hguard j k x hx y hy hyerr) i
  have hrestrict {f fD : PParabolic.Space n → ℝ} (heq : f =ᵐ[volume.restrict D] fD)
      {b : ℕ → PParabolic.Space n → ℝ}
      (ht : Tendsto (fun k => eLpNorm (fun x => b k x-f x) p.q volume) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (fun x => b k x-fD x) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have htD : Tendsto (fun k => eLpNorm (fun x => b k x-f x) p.q (volume.restrict D))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
        (fun k => eLpNorm_mono_measure _ Measure.restrict_le_self)
    apply htD.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub heq)
  have hva (j : ι) : Tendsto (fun k => eLpNorm
      (fun x => a j k x-χ j x*u.toFun x) p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply hrestrict (f := F j) ?_
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_eLpNorm_shifted_smooth_sub p (hF j) (s j) (hs j) (r j) (hr j))
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact indicator_of_mem hx _
  have hga (j : ι) (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j k) (G j i) (x+s j k)-
        (χ j x*u.grad x i+u.toFun x*fderiv ℝ (χ j) x (PParabolic.FunctionSpaces.Internal.basisVec i)))
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply hrestrict (f := G j i) ?_
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_eLpNorm_shifted_smooth_sub p (hG j i) (s j) (hs j) (r j) (hr j))
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact indicator_of_mem hx _
  let φ : ℕ → PParabolic.Space n → ℝ := fun k x => ∑ j, a j k x
  have hφ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ k) := ContDiff.sum (fun j _ => ha j k)
  have hcφ (k : ℕ) : HasCompactSupport (φ k) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun j => (hac j k).isCompact))
    intro x hx
    by_contra hxK
    apply hx
    change ∑ j, a j k x = 0
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hh => hxK (mem_iUnion.mpr ⟨j, hh⟩))
  have hdφ (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ D) (i : Fin n) :
      fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        ∑ j, PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j k) (G j i) (x+s j k) := by
    rw [show φ k = (fun y => ∑ j, a j k y) from rfl,
      fderiv_fun_sum (fun j _ => ((ha j k).differentiable (by norm_num)).differentiableAt)]
    change (ContinuousLinearMap.apply ℝ ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) (∑ j, fderiv ℝ (a j k) x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hda j k x hx i)
  have hsumD (x : PParabolic.Space n) (hx : x ∈ D) (i : Fin n) :
      ∑ j, fderiv ℝ (χ j) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    have hev : (fun y => ∑ j, χ j y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      Filter.mem_of_superset (hD.mem_nhds hx) (fun y hy => hsum y hy)
    have hd : fderiv ℝ (fun y => ∑ j, χ j y) x = 0 :=
      hev.fderiv_eq.trans (fderiv_const_apply _)
    rw [fderiv_fun_sum (fun j _ => ((hχ j).differentiable (by norm_num)).differentiableAt)] at hd
    have hh := congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hd
    change (ContinuousLinearMap.apply ℝ ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) (∑ j, fderiv ℝ (χ j) x) = 0 at hh
    rw [map_sum] at hh
    exact hh
  have hsumG (x : PParabolic.Space n) (hx : x ∈ D) (i : Fin n) :
      ∑ j, (χ j x*u.grad x i+u.toFun x*fderiv ℝ (χ j) x (PParabolic.FunctionSpaces.Internal.basisVec i)) = u.grad x i := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum x hx, hsumD x hx i]
    ring
  refine ⟨φ, hφ, hcφ, ?_, ?_⟩
  · have hvsum := PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_eLpNorm_finite_sum p
      (fun j k x => a j k x-χ j x*u.toFun x)
      (fun j k => (((ha j k).continuous.memLp_of_hasCompactSupport (hac j k)).restrict D).sub
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p u.memLp (hχ j) (hcχ j)) |>.aestronglyMeasurable) hva
    apply hvsum.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum x hx, one_mul]
  · intro i
    have hgsum := PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_eLpNorm_finite_sum p
      (fun j k x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j k) (G j i) (x+s j k)-
        (χ j x*u.grad x i+u.toFun x*fderiv ℝ (χ j) x (PParabolic.FunctionSpaces.Internal.basisVec i)))
      (fun j k => (((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p (hG j i) (r j k)).comp_measurePreserving
        (measurePreserving_add_right volume (s j k))).restrict D).sub
        ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul p hD u (χ j) (hχ j) (hcχ j)).gradMemLp i) |>.aestronglyMeasurable)
      (fun j => hga j i)
    apply hgsum.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [Finset.sum_sub_distrib, hsumG x hx i, hdφ k x hx i]

end Wiener.BoundaryTrace
end

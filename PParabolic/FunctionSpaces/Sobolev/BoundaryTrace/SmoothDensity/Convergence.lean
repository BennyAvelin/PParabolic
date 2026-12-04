/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Joint translation and smoothing convergence in the original p-product norm. -/
public section
open MeasureTheory Filter
open scoped ENNReal Topology Convolution
noncomputable section
namespace Wiener.BoundaryTrace

theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_eLpNorm_shifted_smooth_sub {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {f : PParabolic.Space n → X} (hf : MemLp f p.q volume)
    (s : ℕ → PParabolic.Space n) (hs : Tendsto s atTop (𝓝 0))
    (r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (hr : Tendsto (fun k => (r k).val) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f (x+s k)-f x)
      p.q volume) atTop (𝓝 0) := by
  let : Fact (p.q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have hc := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_convolution_toLp p hf
    (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous)
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r k))
    (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (r k)) hr
    (fun k _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hx)
  have hs' : Tendsto (fun k => (DomAddAct.mk (s k) : (PParabolic.Space n)ᵈᵃᵃ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using! (DomAddAct.continuous_mk.tendsto (0 : PParabolic.Space n)).comp hs
  have ht := hs'.vadd hc
  have hF (k : ℕ) : MemLp (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f (x+s k)) p.q volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hf (r k)).comp_measurePreserving
      (measurePreserving_add_right volume (s k))
  have ht' : Tendsto (fun k => (hF k).toLp
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) f (x+s k))) atTop (𝓝 (hf.toLp f)) := by
    simpa only [zero_vadd, DomAddAct.mk_vadd_toLp, PParabolic.Analysis.Internal.SpatialLpMollification.smooth,
      vadd_eq_add, add_comm] using! ht
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hF f hf).1 ht'


/-- Finite sums retain strong scalar Lp convergence. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_eLpNorm_finite_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (f : ι → ℕ → PParabolic.Space n → ℝ)
    (hm : ∀ j k, AEStronglyMeasurable (f j k) (volume.restrict D))
    (ht : ∀ j, Tendsto (fun k => eLpNorm (f j k) p.q (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => ∑ j, f j k x) p.q (volume.restrict D))
      atTop (𝓝 0) := by
  classical
  have hsum : Tendsto (fun k => ∑ j, eLpNorm (f j k) p.q (volume.restrict D)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ht j)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) (fun k => ?_)
  have heq : (fun x => ∑ j, f j k x) = ∑ j, f j k := by funext x; rw [Finset.sum_apply]
  rw [heq]
  exact eLpNorm_sum_le (fun j _ => hm j k) (Fact.out : 1 ≤ p.q)

/-- Both raw components converge to the same prescribed original Sobolev element. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.tendsto_globalSmoothClass_of_raw {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.Sobolev p hD)
    (φ : ℕ → PParabolic.Space n → ℝ) (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (hc : ∀ k, HasCompactSupport (φ k))
    (hv : Tendsto (fun k => eLpNorm (fun x => φ k x-z.val.fst x)
      p.q (volume.restrict D)) atTop (𝓝 0))
    (hg : ∀ i : Fin n, Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (φ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-z.val.snd x i)
      p.q (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun k => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (φ k) (hφ k) (hc k)) atTop (𝓝 z) := by
  let zs : ℕ → PParabolic.FunctionSpaces.SobolevLpPair p D := fun k => PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (φ k) (hφ k) (hc k)
  have hF (k : ℕ) : MemLp (φ k) p.q (volume.restrict D) :=
    ((hφ k).continuous.memLp_of_hasCompactSupport (hc k)).restrict D
  have hG (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (φ k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hφ k) (hc k)
  have hgradraw : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ k) x-z.val.snd x)
      p.q (volume.restrict D)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((hG k).sub (Lp.memLp z.val.snd)).aestronglyMeasurable) hg
  have hval : Tendsto (fun k => (zs k).fst) atTop (𝓝 z.val.fst) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φ hF
      (z.val.fst : PParabolic.Space n → ℝ) (Lp.memLp z.val.fst)).2 hv
    simpa only [zs, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst, Lp.toLp_coeFn] using! ht
  have hgrad : Tendsto (fun k => (zs k).snd) atTop (𝓝 z.val.snd) := by
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (φ k)) hG
      (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) (Lp.memLp z.val.snd)).2 hgradraw
    simpa only [zs, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd, Lp.toLp_coeFn] using! ht
  apply tendsto_subtype_rng.2
  have ht := (WithLp.prod_continuous_toLp p.q _ _).tendsto
    (z.val.fst,z.val.snd) |>.comp (hval.prodMk_nhds hgrad)
  simpa only [PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass, zs, Function.comp_def] using! ht

end Wiener.BoundaryTrace
end

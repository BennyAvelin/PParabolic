/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.Truncation.Localization
public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Spatial
end Wiener.LocalEnergy.Spatial


/-! Multiplication of full Sobolev functions by compactly supported C1 weights. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Spatial

set_option maxHeartbeats 800000

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.bounded_multiplier_tendsto {n : ℕ} (p : PParabolic.Exponent)
    {fs : ℕ → PParabolic.Space n → ℝ} {a : PParabolic.Space n → ℝ}
    (ha : Continuous a) (hac : HasCompactSupport a)
    (h : Tendsto (fun k => eLpNorm (fs k) p.q volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => a x * fs k x) p.q volume) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ha.norm.bddAbove_range_of_hasCompactSupport hac.norm
  have hsmall : ∀ᶠ k in atTop, eLpNorm (fs k) p.q volume < 1 :=
    h.eventually_lt_const (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hsmall] with k hk
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ha.aestronglyMeasurable.mul (aestronglyMeasurable_of_eLpNorm_lt_top (hk.trans ENNReal.one_lt_top)))
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC (mem_range_self x)) (norm_nonneg _)

private theorem global_mul_memLp {n : ℕ} (p : PParabolic.Exponent)
    {f a : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume)
    (ha : Continuous a) (hac : HasCompactSupport a) :
    MemLp (fun x => a x * f x) p.q volume := by
  simpa only [Measure.restrict_univ] using
    PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p (hf.restrict univ) ha hac

/-- The C1 product rule is proved from actual spatial mollifications of the
original full Sobolev function, with strong closure of weak derivatives. -/
private theorem global_weakGradient_mul_C1 {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hu : MemLp u p.q volume) (hg : ∀ i, MemLp (fun x => g x i) p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn univ u g)
    {q : PParabolic.Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn univ (fun x => q x * u x)
      (fun x i => q x * g x i + u x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  let w : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) u
  let dg : ℕ → PParabolic.Space n → PParabolic.Space n := fun k x i =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => g y i) x
  have hwm (k : ℕ) : MemLp (w k) p.q volume :=
    PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hu _
  have hdgm (k : ℕ) (i : Fin n) : MemLp (fun x => dg k x i) p.q volume :=
    PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p (hg i) _
  have hwc (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hu _
  have hdqc (i : Fin n) : Continuous (fun x => fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdqk (i : Fin n) : HasCompactSupport (fun x => fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hcq.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hv : Tendsto (fun k => eLpNorm (fun x => q x * w k x - q x * u x)
      p.q volume) atTop (𝓝 0) := by
    simp_rw [← mul_sub]
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.bounded_multiplier_tendsto p hq.continuous hcq
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hu)
  have hd (i : Fin n) : Tendsto (fun k => eLpNorm (fun x =>
      (q x * dg k x i + w k x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) -
      (q x * g x i + u x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q volume) atTop (𝓝 0) := by
    have ht₁ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.bounded_multiplier_tendsto p hq.continuous hcq
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p (hg i))
    have ht₂ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.bounded_multiplier_tendsto p (hdqc i) (hdqk i)
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hu)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using ht₁.add ht₂) (fun _ => zero_le)
    intro k
    dsimp only
    have heq : (fun x =>
        (q x * dg k x i + w k x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) -
        (q x * g x i + u x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i))) = fun x =>
        q x * (dg k x i - g x i) + fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) * (w k x - u x) := by
      funext x; ring
    rw [heq]
    exact eLpNorm_add_le Fact.out
  have hweak (k : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn univ (fun x => q x * w k x)
      (fun x i => q x * dg k x i + w k x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro i
    have hc : ContDiff ℝ 1 (fun x => q x * w k x) :=
      hq.mul ((hwc k).of_le (by norm_num))
    have heq : (fun x => fderiv ℝ (fun y => q y * w k y) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        fun x => q x * dg k x i + w k x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      funext x
      change fderiv ℝ (q * w k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [fderiv_mul (hq.differentiable (by norm_num)).differentiableAt
        ((hwc k).differentiable (by norm_num)).differentiableAt]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hu (hw i)]
    simpa only [heq] using PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hc
  exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p
    (by simpa only [Measure.restrict_univ] using global_mul_memLp p hu hq.continuous hcq)
    (fun i => by
      simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ, Pi.add_apply, mul_comm] using!
        (global_mul_memLp p (hg i) hq.continuous hcq).add
          (global_mul_memLp p hu (hdqc i) (hdqk i)))
    (fun k => by simpa only [Measure.restrict_univ] using
      global_mul_memLp p (hwm k) hq.continuous hcq)
    (fun k i => by
      simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ, Pi.add_apply, mul_comm] using!
        (global_mul_memLp p (hdgm k i) hq.continuous hcq).add
          (global_mul_memLp p (hwm k) (hdqc i) (hdqk i))) hweak
    (by simpa only [Measure.restrict_univ] using hv)
    (fun i => by simpa only [Measure.restrict_univ] using hd i)

/-- Local C1 multiplication needs no boundary data on the original function.
The auxiliary global extension is constructed inside the proof. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.local_weakGradient_mul_C1 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    {q : PParabolic.Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => q x * u.toFun x)
      (fun x i => q x * u.grad x i + u.toFun x * fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  obtain ⟨η, hη, hcη, hsη, _, hη1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcq.isCompact ho hsq
  let v := PParabolic.FunctionSpaces.Internal.Replacement.Order.cutoffW1p p ho u hη hcη hsη
  have hvm : MemLp v.toFun p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.memLp
  have hvg (i : Fin n) : MemLp (fun x => v.grad x i) p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.gradMemLp i
  have hw := PParabolic.FunctionSpaces.Internal.Replacement.Order.weakGradient_restrict_univ (D := D)
    (Wiener.LocalEnergy.Spatial.global_weakGradient_mul_C1 p hvm hvg v.hasWeakGradient hq hcq)
  have hvK (x : PParabolic.Space n) (hx : x ∈ tsupport q) : v.toFun x = u.toFun x := by
    change η x * D.indicator u.toFun x = _
    rw [indicator_of_mem (hsq hx), subset_of_mem_nhdsSet hη1 hx, one_mul]
  have hgK (x : PParabolic.Space n) (hx : x ∈ tsupport q) (i : Fin n) : v.grad x i = u.grad x i := by
    have he : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hη1 x hx
    have hdη : fderiv ℝ η x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
    change fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
      η x * D.indicator (fun y => u.grad y i) x = _
    rw [hdη, zero_apply, zero_mul, zero_add,
      subset_of_mem_nhdsSet hη1 hx, one_mul, indicator_of_mem (hsq hx)]
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw))
  · filter_upwards with x
    by_cases hx : x ∈ tsupport q
    · rw [hvK x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  · intro i
    filter_upwards with x
    by_cases hx : x ∈ tsupport q
    · rw [hvK x hx, hgK x hx i]
    · have hd : fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ q y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun h => hx (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) h))
      rw [image_eq_zero_of_notMem_tsupport hx, hd, zero_mul, zero_mul,
        mul_zero, mul_zero]

/-- Continuity of the physical Euclidean C1 gradient. Its entries are the
actual coordinate partials on the sup-norm spatial carrier. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient {n : ℕ} {q : PParabolic.Space n → ℝ}
    (hq : ContDiff ℝ 1 q) : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient q) := by
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_pi (fun i =>
      (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const))

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient {n : ℕ} {q : PParabolic.Space n → ℝ}
    (hcq : HasCompactSupport q) : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient q) := by
  apply HasCompactSupport.intro hcq.isCompact
  intro x hx
  apply PiLp.ext
  intro i
  change fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ q y (PParabolic.FunctionSpaces.Internal.basisVec i))
    (fun h => hx (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) h))

end Wiener.LocalEnergy.Spatial

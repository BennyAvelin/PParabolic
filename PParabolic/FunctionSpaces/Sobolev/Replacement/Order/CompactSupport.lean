/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Order
end Wiener.Replacement.Order


/-! Compactly supported global Sobolev functions have genuine supported smooth
approximations on any open neighborhood of their support. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order

/-- Restriction of an ambient weak gradient uses the same physical gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.weakGradient_restrict_univ {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn univ u g) : PParabolic.FunctionSpaces.HasWeakGradientOn D u g := by
  intro i φ hφ hc hs
  have hds : tsupport (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hs
  have hl : ∀ x, x ∉ D → u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hds hy)), mul_zero]
  have hr : ∀ x, x ∉ D → g x i * φ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  simpa only [Measure.restrict_univ] using hw i φ hφ hc (subset_univ _)

/-- The physical global weak gradient vanishes off any closed support set. -/
private theorem weakGradient_zero_off_support {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hg : ∀ i, MemLp (fun x => g x i) p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn univ u g)
    {K : Set (PParabolic.Space n)} (hK : IsClosed K) (hs : support u ⊆ K) :
    ∀ i, ∀ᵐ x ∂volume, x ∉ K → g x i = 0 := by
  have hv : u =ᵐ[volume.restrict Kᶜ] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem hK.isOpen_compl.measurableSet] with x hx
    exact notMem_support.mp (fun hy => hx (hs hy))
  have hw' : PParabolic.FunctionSpaces.HasWeakGradientOn Kᶜ (fun _ => (0 : ℝ)) g :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.Replacement.Order.weakGradient_restrict_univ hw)) hv (fun _ => EventuallyEq.rfl))
  have hzero : PParabolic.FunctionSpaces.HasWeakGradientOn Kᶜ (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
    simpa only [zero_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (0 : ℝ) hw'
  intro i
  have hi := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hK.isOpen_compl
    (fun j => (hg j).restrict Kᶜ) (fun _ => MemLp.zero) hw' hzero i
  exact (ae_restrict_iff' hK.isOpen_compl.measurableSet).1 hi

theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) {f a : PParabolic.Space n → ℝ} (hf : MemLp f p.q (volume.restrict D))
    (ha : Continuous a) (hac : HasCompactSupport a) :
    MemLp (fun x => a x * f x) p.q (volume.restrict D) := by
  obtain ⟨C, hC⟩ := ha.norm.bddAbove_range_of_hasCompactSupport hac.norm
  apply hf.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC (mem_range_self x)) (norm_nonneg _)

private theorem bounded_multiplier_tendsto {n : ℕ} (p : PParabolic.Exponent)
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

/-- A compactly supported global W1p function has actual zero trace on every
open neighborhood of its support. The approximation is built by smoothing and
an internally chosen supported cutoff; no approximation is supplied as a premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_global_compactSupport {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hu : MemLp u p.q volume) (hg : ∀ i, MemLp (fun x => g x i) p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn univ u g) (hs : support u ⊆ K) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q, w.toFun = u ∧ w.grad = g := by
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK ho hKD
  have hχone (x : PParabolic.Space n) (hx : x ∈ K) : χ x = 1 :=
    (subset_of_mem_nhdsSet hχ1) hx
  have hχderiv (x : PParabolic.Space n) (hx : x ∈ K) : fderiv ℝ χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχ1 x hx
    rw [he.fderiv_eq]
    exact fderiv_const_apply _
  have hχu (x : PParabolic.Space n) : χ x * u x = u x := by
    by_cases hx : x ∈ K
    · rw [hχone x hx, one_mul]
    · rw [notMem_support.mp (fun hy => hx (hs hy)), mul_zero]
  have hdχu (x : PParabolic.Space n) (i : Fin n) : fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * u x = 0 := by
    by_cases hx : x ∈ K
    · rw [hχderiv x hx, zero_apply, zero_mul]
    · rw [notMem_support.mp (fun hy => hx (hs hy)), mul_zero]
  have hgzero := Wiener.Replacement.Order.weakGradient_zero_off_support p hg hw hK.isClosed hs
  have hχg (i : Fin n) : (fun x => χ x * g x i) =ᵐ[volume] (fun x => g x i) := by
    filter_upwards [hgzero i] with x hx
    by_cases hxK : x ∈ K
    · rw [hχone x hxK, one_mul]
    · rw [hx hxK, mul_zero]
  let sm : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) u
  let smg : ℕ → PParabolic.Space n → PParabolic.Space n := fun k x i =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => g y i) x
  have hsm (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sm k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hu _
  have hsmD (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (sm k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = smg k x i :=
    PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hu (hw i) _ _
  let a : ℕ → PParabolic.Space n → ℝ := fun k x => χ x * sm k x
  have ha (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) := hχ.mul (hsm k)
  have haD (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * sm k x + χ x * smg k x i := by
    change fderiv ℝ (χ * sm k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [fderiv_mul ((hχ.differentiable (by norm_num)).differentiableAt)
      (((hsm k).differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply,
      smul_eq_mul, hsmD]
    ring
  have hval : Tendsto (fun k => eLpNorm (fun x => a k x - u x) p.q volume)
      atTop (𝓝 0) := by
    have h := Wiener.Replacement.Order.bounded_multiplier_tendsto p hχ.continuous hcχ
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hu)
    apply h.congr
    intro k
    congr 1
    funext x
    dsimp only [a]
    rw [mul_sub, hχu]
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) p.q volume) atTop (𝓝 0) := by
    let dχ : PParabolic.Space n → ℝ := fun x => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hdχ : Continuous dχ := (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdcχ : HasCompactSupport dχ := hcχ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
    have h₁ := Wiener.Replacement.Order.bounded_multiplier_tendsto p hdχ hdcχ
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hu)
    have h₂ := Wiener.Replacement.Order.bounded_multiplier_tendsto p hχ.continuous hcχ
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p (hg i))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using h₁.add h₂) (fun _ => zero_le)
    intro k
    have he : (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) =ᵐ[volume]
        (fun x => dχ x * (sm k x - u x) + χ x * (smg k x i - g x i)) := by
      filter_upwards [hχg i] with x hx
      dsimp only [dχ]
      rw [haD, mul_sub, mul_sub, hdχu, hx, sub_zero]
      ring
    change eLpNorm (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) p.q volume ≤ _
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_add_le Fact.out
  let target : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := u
      grad := g
      memLp := hu.restrict D
      gradMemLp := fun i => (hg i).restrict D
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.Replacement.Order.weakGradient_restrict_univ hw }
  refine ⟨{
      toW1pFunction := target
      approx := a
      approx_smooth := ha
      approx_hasCompactSupport := fun k => hcχ.mul_right
      approx_support_subset := fun k => (tsupport_mul_subset_left (f := χ) (g := sm k)).trans hsχ
      tendsto_approx := ?_
      tendsto_approx_grad := ?_ }, rfl, rfl⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
  · intro i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgrad i)
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)

end Wiener.Replacement.Order

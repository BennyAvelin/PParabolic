/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Bochner
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Nonlinear.Spatial


/-- The derivative of a C² function with bounded second derivative satisfies this affine bound, without normalization at zero. -/
private theorem deriv_affine_bound_of_second_deriv_bound (j : ℝ → ℝ)
    (hj : ContDiff ℝ 2 j) {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (s : ℝ) : |deriv j s| ≤ |deriv j 0| + M * |s| := by
  have hd := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hj.deriv' hM).dist_le_mul s 0
  simp only [Real.dist_eq, sub_zero, Real.coe_toNNReal _ (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hM)] at hd
  calc
    |deriv j s| = |deriv j s - deriv j 0 + deriv j 0| := by rw [sub_add_cancel]
    _ ≤ |deriv j s - deriv j 0| + |deriv j 0| := abs_add_le _ _
    _ ≤ M * |s| + |deriv j 0| := add_le_add hd le_rfl
    _ = |deriv j 0| + M * |s| := add_comm _ _

/-- Original full Sobolev data produce the derivative composition before
multiplication by the W1,infinity cutoff. -/
private theorem exists_derivative_composition {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) {M : ℝ}
    (hM : ∀ s, |deriv (deriv j) s| ≤ M) (z : PParabolic.Sobolev p ho) :
    ∃ v : PParabolic.Sobolev p ho,
      (v.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => deriv j (z.val.fst x)) ∧
      (v.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        deriv (deriv j) (z.val.fst x) • z.val.snd x) :=
  ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb (deriv j) hj.deriv' hM z,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb (deriv j) hj.deriv' hM z,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb (deriv j) hj.deriv' hM z⟩


theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] {f : α → E} (hf : MemLp f ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  refine ⟨(eLpNorm f ∞ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have ht : eLpNormEssSup f μ ≠ ⊤ := by simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_ne_top
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable, toReal_enorm] using ENNReal.toReal_mono ht hx

private theorem memLp_mul_of_ae_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {a f : α → ℝ}
    (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C)
    (hf : MemLp f p μ) : MemLp (fun x => a x * f x) p μ := by
  apply hf.of_le_mul (c := C) (ha.mul hf.aestronglyMeasurable)
  filter_upwards [hC] with x hx
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem tendsto_mul_of_ae_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {a : α → ℝ} {f : ℕ → α → ℝ}
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C)
    (hm : ∀ k, AEStronglyMeasurable (fun x => a x * f k x) μ)
    (hf : Tendsto (fun k => eLpNorm (f k) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => a x * f k x) p μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hf (Or.inr ENNReal.ofReal_ne_top))
    (fun _ => zero_le)
  intro k
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm k)
  filter_upwards [hC] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem weakGradient_mul_smooth_of_bounded {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    {a : PParabolic.Space n → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (ham : MemLp a p.q (volume.restrict D))
    (hdam : ∀ i, MemLp (fun x => fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q (volume.restrict D)) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => q x * a x)
      (fun x i => q x * fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i) + a x * q.grad x i) := by
  obtain ⟨C, _, hC⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top q.memLp
  have hv := memLp_mul_of_ae_bound q.memLp.aestronglyMeasurable hC ham
  intro i φ hφ hc hs
  obtain ⟨E, _, hE⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top (q.gradMemLp i)
  have hg₁ := memLp_mul_of_ae_bound q.memLp.aestronglyMeasurable hC (hdam i)
  have hg₂ : MemLp (fun x => a x * q.grad x i) p.q (volume.restrict D) := by
    simpa only [mul_comm] using memLp_mul_of_ae_bound (q.gradMemLp i).aestronglyMeasurable hE ham
  have hdφ : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi₁ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp ho p hv hdφ
    (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have hi₂ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp ho p hg₁ hφ.continuous hc hs
  have hi₃ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp ho p hg₂ hφ.continuous hc hs
  have ht := q.hasWeakGradient i (a * φ) (ha.mul hφ) hc.mul_left
    (tsupport_mul_subset_right.trans hs)
  have hd (x : PParabolic.Space n) : fderiv ℝ (a * φ) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x + a x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [fderiv_mul ((ha.differentiable (by norm_num)).differentiableAt)
      ((hφ.differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have he₁ : (fun x => q.toFun x * fderiv ℝ (a * φ) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      fun x => (q.toFun x * fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)) * φ x +
        (q.toFun x * a x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    funext x
    rw [hd]
    ring
  have he₂ : (fun x => q.grad x i * (a * φ) x) =
      fun x => (a x * q.grad x i) * φ x := by funext x; simp only [Pi.mul_apply]; ring
  rw [he₁, he₂, integral_add hi₂ hi₁] at ht
  simp_rw [add_mul]
  rw [integral_add hi₂ hi₃]
  linarith only [ht]

private theorem weakGradient_mul_global_sobolev {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (u : PParabolic.FunctionSpaces.W1pFunction (univ : Set (PParabolic.Space n)) p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => q x * u x)
      (fun x i => q x * u.grad x i + u x * q.grad x i) := by
  have hum : MemLp u.toFun p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.memLp
  have hug (i : Fin n) : MemLp (fun x => u.grad x i) p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using u.gradMemLp i
  let a : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) u.toFun
  let d : ℕ → PParabolic.Space n → PParabolic.Space n := fun k x i =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) (fun y => u.grad y i) x
  have ham (k : ℕ) : MemLp (a k) p.q (volume.restrict D) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hum _).restrict D
  have hdm (k : ℕ) (i : Fin n) : MemLp (fun x => d k x i) p.q (volume.restrict D) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p (hug i) _).restrict D
  have ha (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hum _
  have hd (k : ℕ) (i : Fin n) :
      (fun x => fderiv ℝ (a k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) = (fun x => d k x i) := by
    funext x
    exact PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hum (u.hasWeakGradient i) _ x
  obtain ⟨C, _, hC⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top q.memLp
  have hQ (f : PParabolic.Space n → ℝ) (hf : MemLp f p.q (volume.restrict D)) :=
    memLp_mul_of_ae_bound q.memLp.aestronglyMeasurable hC hf
  have hR (i : Fin n) (f : PParabolic.Space n → ℝ) (hf : MemLp f p.q (volume.restrict D)) :
      MemLp (fun x => f x * q.grad x i) p.q (volume.restrict D) := by
    obtain ⟨E, _, hE⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top (q.gradMemLp i)
    simpa only [mul_comm] using memLp_mul_of_ae_bound (q.gradMemLp i).aestronglyMeasurable hE hf
  have ht {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume) :
      Tendsto (fun k => eLpNorm (fun x =>
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f x - f x)
        p.q (volume.restrict D)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hf)
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
  have hvlim : Tendsto (fun k => eLpNorm (fun x => q x * a k x - q x * u x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    simp_rw [← mul_sub]
    exact tendsto_mul_of_ae_bound hC
      (fun k => (hQ _ ((ham k).sub (hum.restrict D))).aestronglyMeasurable) (ht hum)
  have hglim (i : Fin n) : Tendsto (fun k => eLpNorm (fun x =>
      (q x * d k x i + a k x * q.grad x i) -
        (q x * u.grad x i + u x * q.grad x i)) p.q (volume.restrict D)) atTop (𝓝 0) := by
    obtain ⟨E, _, hE⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top (q.gradMemLp i)
    have h₁ := tendsto_mul_of_ae_bound hC
      (fun k => (hQ _ ((hdm k i).sub ((hug i).restrict D))).aestronglyMeasurable) (ht (hug i))
    have h₂ := tendsto_mul_of_ae_bound hE
      (fun k => (memLp_mul_of_ae_bound (q.gradMemLp i).aestronglyMeasurable hE
        ((ham k).sub (hum.restrict D))).aestronglyMeasurable) (ht hum)
    have he (k : ℕ) : (fun x => (q x * d k x i + a k x * q.grad x i) -
        (q x * u.grad x i + u x * q.grad x i)) =
        fun x => q x * (d k x i - u.grad x i) + q.grad x i * (a k x - u x) := by
      funext x; ring
    simp_rw [he]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using h₁.add h₂) (fun _ => zero_le)
    intro k
    exact eLpNorm_add_le Fact.out
  apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p
    (hQ _ (hum.restrict D))
    (fun i => (hQ _ ((hug i).restrict D)).add (hR i _ (hum.restrict D)))
    (fun k => hQ _ (ham k))
    (fun k i => (hQ _ (hdm k i)).add (hR i _ (ham k))) _ hvlim hglim
  intro k
  have hweak := weakGradient_mul_smooth_of_bounded p ho q (ha k) (ham k)
    (fun i => (hd k i).symm ▸ hdm k i)
  have hd' (i : Fin n) (x : PParabolic.Space n) := congrFun (hd k i) x
  simp_rw [hd'] at hweak
  exact hweak

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.weakGradient_mul_w1infty {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => q x * u x)
      (fun x i => q x * u.grad x i + u x * q.grad x i) := by
  intro i φ hφ hc hs
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hc.isCompact ho hs
  let v := PParabolic.FunctionSpaces.Internal.Replacement.Order.cutoffW1p p ho u hχ hcχ hsχ
  have hv (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : v x = u x := by
    change χ x * D.indicator u.toFun x = u x
    rw [indicator_of_mem (hs hx), subset_of_mem_nhdsSet hχone hx, one_mul]
  have hg (x : PParabolic.Space n) (hx : x ∈ tsupport φ) : v.grad x i = u.grad x i := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχone x hx
    have hdχ : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
      χ x * D.indicator (fun y => u.grad y i) x = _
    rw [hdχ, zero_apply, zero_mul, zero_add,
      subset_of_mem_nhdsSet hχone hx, one_mul, indicator_of_mem (hs hx)]
  have ht := Wiener.LocalEnergy.Nonlinear.Spatial.weakGradient_mul_global_sobolev p ho q v i φ hφ hc hs
  have hl : (∫ x in D, q x * v x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ x in D, q x * u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [hv x hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (tsupport_fderiv_apply_subset ℝ _ hy)),
        mul_zero, mul_zero]
  have hr : (∫ x in D, (q x * v.grad x i + v x * q.grad x i) * φ x) =
      ∫ x in D, (q x * u.grad x i + u x * q.grad x i) * φ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [hv x hx, hg x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [hl, hr] at ht
  exact ht

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_bounded_w1infty_product {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (q : PParabolic.FunctionSpaces.W1pFunction D ∞) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : PParabolic.Sobolev p ho,
      ∃ v : PParabolic.Sobolev p ho,
        (v.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * z.val.fst x) ∧
        (v.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          q x • z.val.snd x + z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x)) ∧
        ‖v.val.fst‖ + ‖v.val.snd‖ ≤ B * (‖z.val.fst‖ + ‖z.val.snd‖) := by
  have hqm : MemLp (fun x => PParabolic.HilbertVec.ofVec (q.grad x)) ∞ (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_eval_piLp q.gradMemLp
  obtain ⟨C, hC0, hC⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top q.memLp
  obtain ⟨E, hE0, hE⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top hqm
  refine ⟨2 * C + E, by positivity, ?_⟩
  intro z
  have hv := Wiener.LocalEnergy.Nonlinear.Spatial.memLp_mul_of_ae_bound q.memLp.aestronglyMeasurable hC (Lp.memLp z.val.fst)
  have h₁ : MemLp (fun x => q x • z.val.snd x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (Lp.memLp z.val.snd).of_le_mul (c := C) (q.memLp.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z.val.snd))
    filter_upwards [hC] with x hx
    change ‖q x • z.val.snd x‖ ≤ C * ‖z.val.snd x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h₂ : MemLp (fun x => z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (Lp.memLp z.val.fst).of_le_mul (c := E) ((Lp.aestronglyMeasurable z.val.fst).smul hqm.aestronglyMeasurable)
    filter_upwards [hE] with x hx
    change ‖z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x)‖ ≤ E * ‖z.val.fst x‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let V := hv.toLp (fun x => q x * z.val.fst x)
  let G₁ := h₁.toLp (fun x => q x • z.val.snd x)
  let G₂ := h₂.toLp (fun x => z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x))
  have hV : V =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * z.val.fst x := hv.coeFn_toLp
  have hG : (G₁ + G₂) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      q x • z.val.snd x + z.val.fst x • PParabolic.HilbertVec.ofVec (q.grad x) := by
    filter_upwards [Lp.coeFn_add G₁ G₂, h₁.coeFn_toLp, h₂.coeFn_toLp] with x ha hb hc
    rw [ha, Pi.add_apply, hb, hc]
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := z.val.fst
      grad := fun x i => z.val.snd x i
      memLp := Lp.memLp z.val.fst
      gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
      hasWeakGradient := z.property }
  let v : PParabolic.Sobolev p ho := ⟨WithLp.toLp p.q (V, G₁ + G₂), by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.weakGradient_mul_w1infty p ho q u)) hV.symm)
    intro i
    filter_upwards [hG] with x hx
    exact (congrArg (fun w : PParabolic.HilbertVec n => w i) hx).symm⟩
  have hnv : ‖V‖ ≤ C * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hV, hC] with x hx hcx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
  have hn₁ : ‖G₁‖ ≤ C * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h₁.coeFn_toLp, hC] with x hx hcx
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
  have hn₂ : ‖G₂‖ ≤ E * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h₂.coeFn_toLp, hE] with x hx hex
    rw [hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hex (norm_nonneg _)
  refine ⟨v, hV, hG, ?_⟩
  change ‖V‖ + ‖G₁ + G₂‖ ≤ _
  calc
    _ ≤ ‖V‖ + (‖G₁‖ + ‖G₂‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ C * ‖z.val.fst‖ + (C * ‖z.val.snd‖ + E * ‖z.val.fst‖) :=
      add_le_add hnv (add_le_add hn₁ hn₂)
    _ ≤ (2 * C + E) * (‖z.val.fst‖ + ‖z.val.snd‖) := by
      nlinarith only [mul_nonneg hC0 (norm_nonneg z.val.fst),
        mul_nonneg hC0 (norm_nonneg z.val.snd), mul_nonneg hE0 (norm_nonneg z.val.snd)]

private theorem composition_norm_sum_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) {M alpha : ℝ}
    (hM : ∀ s, |deriv G s| ≤ M) (hzero : G 0 = alpha) (z : PParabolic.Sobolev p ho) :
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hM z).val.fst‖ + ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hM z).val.snd‖ ≤
      2 * M * ‖z‖ + (eLpNorm (fun _ : PParabolic.Space n => alpha) p.q (PParabolic.FunctionSpaces.spatialMeasure D)).toReal := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let c : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := (memLp_const alpha).toLp (fun _ => alpha)
  let v := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hM z
  have hc : c =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => alpha :=
    (memLp_const alpha : MemLp (fun _ : PParabolic.Space n => alpha) p.q (PParabolic.FunctionSpaces.spatialMeasure D)).coeFn_toLp
  have hM0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hM
  have hd : ‖v.val.fst - c‖ ≤ M * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub v.val.fst c, PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb G hG hM z, hc]
      with x hsub hx hcx
    rw [hsub, Pi.sub_apply, hx, hcx, ← hzero]
    have ht := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hM).dist_le_mul (z.val.fst x) 0
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.coe_toNNReal _ hM0] using ht
  have hv : ‖v.val.fst‖ ≤ M * ‖z.val.fst‖ + ‖c‖ := by
    calc
      _ = ‖(v.val.fst - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖v.val.fst - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ M * ‖z.val.fst‖ + ‖c‖ := add_le_add hd le_rfl
  have hg : ‖v.val.snd‖ ≤ M * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb G hG hM z] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hcNorm : ‖c‖ = (eLpNorm (fun _ : PParabolic.Space n => alpha) p.q (PParabolic.FunctionSpaces.spatialMeasure D)).toReal :=
    Lp.norm_toLp _ _
  calc
    _ ≤ (M * ‖z.val.fst‖ + ‖c‖) + M * ‖z.val.snd‖ := add_le_add hv hg
    _ ≤ (M * ‖z‖ + ‖c‖) + M * ‖z‖ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ z.val) hM0) le_rfl)
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z.val) hM0)
    _ = _ := by rw [hcNorm]; ring



/-- W1,infinity is the existing witness with actual L-infinity weak derivatives.
The AE compact support permits every representative of the source Sobolev cutoff. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_localized_sobolev_test {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    (M alpha : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℝ → ℝ), ContDiff ℝ 2 j → ConvexOn ℝ univ j →
      deriv j 0 = alpha → (∀ s, |deriv (deriv j) s| ≤ M) →
    ∀ (K : Set (PParabolic.Space n)), IsCompact K → K ⊆ D →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0) →
    (∀ s, |deriv j s| ≤ |deriv j 0| + M * |s|) ∧
    ∀ z : PParabolic.Sobolev p ho,
      ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p ho,
        (w.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q.toFun x * deriv j (z.val.fst x)) ∧
        (w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          (q.toFun x * deriv (deriv j) (z.val.fst x)) • z.val.snd x +
          deriv j (z.val.fst x) • PParabolic.HilbertVec.ofVec (q.grad x)) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → w.val.fst x = 0) ∧
        ‖w.val.fst‖ + ‖w.val.snd‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨B, hB, hproduct⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_bounded_w1infty_product p ho q
  let A := (eLpNorm (fun _ : PParabolic.Space n => alpha) p.q (PParabolic.FunctionSpaces.spatialMeasure D)).toReal
  let R := 2 * max M 0 + A
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hR : 0 ≤ R := add_nonneg (mul_nonneg (by norm_num) (le_max_right M 0)) hA
  refine ⟨B * R, mul_nonneg hB hR, ?_⟩
  intro j hj hjconvex hjzero hM K hK hKD hsq
  clear hjconvex
  refine ⟨fun s => Wiener.LocalEnergy.Nonlinear.Spatial.deriv_affine_bound_of_second_deriv_bound j hj hM s, ?_⟩
  intro z
  let t := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb (deriv j) hj.deriv' hM z
  have htV := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb (deriv j) hj.deriv' hM z
  have htG := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb (deriv j) hj.deriv' hM z
  obtain ⟨v, hv, hg, hnorm⟩ := hproduct t
  have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → v.val.fst x = 0 := by
    filter_upwards [hv, hsq, hq] with x hx hqx _ hxK
    rw [hx, hqx hxK, zero_mul]
  obtain ⟨w, hw⟩ := PParabolic.Sobolev.exists_zeroTraceClass_of_compact_ae_support p ho v hK hKD hs
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hw]
    filter_upwards [hv, htV] with x hx htx
    rw [hx, htx]
  · rw [hw]
    filter_upwards [hg, htV, htG] with x hx htx htg
    rw [hx, htx, htg, smul_smul]
  · rw [hw]
    exact hs
  · rw [hw]
    have htNorm : ‖t.val.fst‖ + ‖t.val.snd‖ ≤ R * (1 + ‖z‖) := by
      calc
        _ ≤ 2 * M * ‖z‖ + A := Wiener.LocalEnergy.Nonlinear.Spatial.composition_norm_sum_le p ho hb (deriv j) hj.deriv' hM hjzero z
        _ ≤ 2 * max M 0 * ‖z‖ + A := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left M 0)
            (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _)) le_rfl
        _ ≤ R * (1 + ‖z‖) := by
          dsimp only [R]
          nlinarith only [hA, norm_nonneg z, le_max_right M 0]
    calc
      _ ≤ B * (‖t.val.fst‖ + ‖t.val.snd‖) := hnorm
      _ ≤ B * (R * (1 + ‖z‖)) := mul_le_mul_of_nonneg_left htNorm hB
      _ = (B * R) * (1 + ‖z‖) := (mul_assoc _ _ _).symm

end Wiener.LocalEnergy.Nonlinear.Spatial

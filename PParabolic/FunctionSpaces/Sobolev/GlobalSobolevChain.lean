/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
public import PParabolic.FunctionSpaces.Sobolev.WeakGradientClosure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Wiener
end Wiener
namespace Wiener.HasWeakPartialDerivOn
end Wiener.HasWeakPartialDerivOn


/-! Bounded-C1 scalar composition on the original global Sobolev carrier.
No positive-part or zero-level assertion is made here. -/

@[expose] public section

namespace Wiener

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

private theorem tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpTop : p ≠ ⊤)
    {f : ℕ → α → ℝ} {g h : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g p μ) (hh : MemLp h p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖h x‖)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (𝓝 0) := by
  let r : ℝ := p.toReal
  have hrpos : 0 < r := ENNReal.toReal_pos hp0 hpTop
  have hrne : 0 ≤ r := hrpos.le
  have hrpow : (p.toReal) = r := rfl
  let F : ℕ → α → ℝ≥0∞ := fun n x => ‖f n x - g x‖ₑ ^ r
  let B : α → ℝ≥0∞ := fun x => (‖h x‖ₑ + ‖g x‖ₑ) ^ r
  have hFmeas : ∀ n, AEMeasurable (F n) μ := by
    intro n
    exact (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (((hf n).sub hg.aestronglyMeasurable).enorm))
  have hHmeas : AEMeasurable (fun x => ‖h x‖ₑ ^ r) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hh.aestronglyMeasurable.enorm
  have hGmeas : AEMeasurable (fun x => ‖g x‖ₑ ^ r) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hg.aestronglyMeasurable.enorm
  have hBound : ∀ n, F n ≤ᵐ[μ] B := by
    intro n
    filter_upwards [hbound n] with x hx
    have hfx : ‖f n x‖ₑ ≤ ‖h x‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx
    have hsub : ‖f n x - g x‖ₑ ≤ ‖h x‖ₑ + ‖g x‖ₑ :=
      (enorm_sub_le.trans (add_le_add hfx le_rfl))
    exact ENNReal.rpow_le_rpow hsub hrne
  have hhh : ∫⁻ x, ‖h x‖ₑ ^ r ∂μ ≠ ⊤ := by
    apply ne_of_lt
    simpa [r, hrpow] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hh.eLpNorm_lt_top)
  have hgg : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ ≠ ⊤ := by
    apply ne_of_lt
    simpa [r, hrpow] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpTop hg.eLpNorm_lt_top)
  have hBpoint : ∀ x, B x ≤ (2 : ℝ≥0∞) ^ r *
      (‖h x‖ₑ ^ r + ‖g x‖ₑ ^ r) := by
    intro x
    have hsum : ‖h x‖ₑ + ‖g x‖ₑ ≤ 2 * (‖h x‖ₑ ⊔ ‖g x‖ₑ) := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      B x ≤ (2 * (‖h x‖ₑ ⊔ ‖g x‖ₑ)) ^ r := ENNReal.rpow_le_rpow hsum hrne
      _ = (2 : ℝ≥0∞) ^ r * (‖h x‖ₑ ⊔ ‖g x‖ₑ) ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hrne]
      _ ≤ (2 : ℝ≥0∞) ^ r * (‖h x‖ₑ ^ r + ‖g x‖ₑ ^ r) := by
        rw [(ENNReal.strictMono_rpow_of_pos hrpos).monotone.map_max]
        gcongr
        exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
  have hBfin : ∫⁻ x, B x ∂μ ≠ ⊤ := by
    have hconst : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hrne ENNReal.ofNat_ne_top).ne
    have hle : ∫⁻ x, B x ∂μ ≤ (2 : ℝ≥0∞) ^ r *
        (∫⁻ x, ‖h x‖ₑ ^ r ∂μ + ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) := by
      calc
        ∫⁻ x, B x ∂μ ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ r *
            (‖h x‖ₑ ^ r + ‖g x‖ₑ ^ r) ∂μ := lintegral_mono hBpoint
        _ = (2 : ℝ≥0∞) ^ r *
            (∫⁻ x, ‖h x‖ₑ ^ r ∂μ + ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) := by
          rw [lintegral_const_mul' _ _ hconst, lintegral_add_left' hHmeas]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hconst (ENNReal.add_ne_top.mpr ⟨hhh, hgg⟩)) hle
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hfg] with x hx
    have hsub : Tendsto (fun n => f n x - g x) atTop (𝓝 0) := by
      have h := hx.sub (tendsto_const_nhds (x := g x))
      simpa using h
    have hen : Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 0) := by
      have h := (continuous_enorm.tendsto (0 : ℝ)).comp hsub
      change Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 ‖(0 : ℝ)‖ₑ) at h
      simpa using h
    have hpow := (ENNReal.continuous_rpow_const (y := r)).tendsto 0 |>.comp hen
    change Tendsto (fun n => ‖f n x - g x‖ₑ ^ r) atTop (𝓝 ((0 : ℝ≥0∞) ^ r)) at hpow
    rw [ENNReal.zero_rpow_of_pos hrpos] at hpow
    simpa [F] using hpow
  have hlin : Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' B hFmeas hBound hBfin hFlim
  have heq : ∀ n, eLpNorm (fun x => f n x - g x) p μ =
      (∫⁻ x, F n x ∂μ) ^ (1 / r) := by
    intro n
    have hm : AEStronglyMeasurable (fun x => f n x - g x) μ :=
      (hf n).sub hg.aestronglyMeasurable
    exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hm
  rw [show (fun n => eLpNorm (fun x => f n x - g x) p μ) =
      fun n => (∫⁻ x, F n x ∂μ) ^ (1 / r) from by funext n; exact heq n]
  have hrootpos : 0 < 1 / r := one_div_pos.mpr hrpos
  have hroot := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0 |>.comp hlin
  change Tendsto (fun n => (∫⁻ x, F n x ∂μ) ^ (1 / r)) atTop
    (𝓝 ((0 : ℝ≥0∞) ^ (1 / r))) at hroot
  rw [ENNReal.zero_rpow_of_pos hrootpos] at hroot
  exact hroot


/-- C1 functions satisfy the full original compact-test identity on all space. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ {n : ℕ} {i : Fin n}
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ 1 f) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i f (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro φ hφ hcφ _
  simp only [Measure.restrict_univ]
  have hDf : Continuous (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDφ : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDf.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hf.continuous.mul hDφ).integrable_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
    (fun _ _ => (hf.differentiable (by norm_num)).differentiableAt)
    (fun _ _ => (hφ.differentiable (by norm_num)).differentiableAt)

/-- The original global bound itself implies nonnegativity of its real constant. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg {G : ℝ → ℝ} {A : ℝ}
    (hA : ∀ t, |deriv G t| ≤ A) : 0 ≤ A := (abs_nonneg (deriv G 0)).trans (hA 0)

/-- Global Lipschitz control from the actual all-scalar derivative bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ t, |deriv G t| ≤ A) : LipschitzWith A.toNNReal G :=
  lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by norm_num))
    (fun t => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)]
      exact hA t)

/-- Value composition stays globally in Lp, using exactly G(0)=0. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {u : α → ℝ} (hu : MemLp u p μ)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    {A : ℝ} (hA : ∀ t, |deriv G t| ≤ A) : MemLp (fun x => G (u x)) p μ :=
  (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA).comp_memLp hG0 hu

/-- The value Lp estimate has the same derivative-bound constant. -/
private theorem eLpNorm_comp_le_of_global_deriv_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (u : α → ℝ) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0) {A : ℝ}
    (hA : ∀ t, |deriv G t| ≤ A) :
    eLpNorm (fun x => G (u x)) p μ ≤ ENNReal.ofReal A * eLpNorm u p μ := by
  have hA0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have hGlip := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA
  by_cases hu : AEStronglyMeasurable u μ
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hG.continuous.comp_aestronglyMeasurable hu) ?_ p
    filter_upwards with x
    simpa only [hG0, dist_zero_right, Real.coe_toNNReal _ hA0] using
      hGlip.dist_le_mul (u x) 0
  rcases hA0.eq_or_lt with hAz | hApos
  · have hGz : (fun x => G (u x)) = 0 := by
      funext x
      have hb := hGlip.dist_le_mul (u x) 0
      simpa [hG0, ← hAz] using hb
    simp [hGz, ← hAz]
  rw [eLpNorm_of_not_aestronglyMeasurable hu,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hApos).ne']
  exact le_top

/-- Physical Banach-valued gradients retain their actual target norm under
multiplication by the bounded derivative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {p : ℝ≥0∞}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) {g : α → X} (hg : MemLp g p μ)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {A : ℝ} (hA : ∀ t, |deriv G t| ≤ A) :
    MemLp (fun x => deriv G (u x) • g x) p μ := by
  refine MemLp.of_le (hg.const_smul (𝕜 := ℝ) A) ?_ ?_
  · exact ((hG.continuous_deriv (by norm_num)).comp_aestronglyMeasurable hu).smul hg.aestronglyMeasurable
  · filter_upwards with x
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)]
    exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg (g x))

/-- Constant A in the actual physical-gradient Lp norm; A=1 gives contraction. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.eLpNorm_deriv_smul_le {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {p : ℝ≥0∞}
    (u : α → ℝ) (g : α → X) {G : ℝ → ℝ} {A : ℝ}
    (hA : ∀ t, |deriv G t| ≤ A)
    (hm : AEStronglyMeasurable (fun x => deriv G (u x) • g x) μ) :
    eLpNorm (fun x => deriv G (u x) • g x) p μ ≤ ENNReal.ofReal A * eLpNorm g p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm ?_ p
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)

open SpatialLpMollification in
/-- The global bounded-C1 chain rule for one original distributional partial
 derivative, for every finite real p>1. Smoothing is built internally. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.comp_of_global_deriv_bound {n : ℕ} (p : PParabolic.Exponent)
    {i : Fin n} {u gi : PParabolic.Space n → ℝ}
    (hu : MemLp u p.q volume) (hgi : MemLp gi p.q volume)
    (hw : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i u gi)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    {A : ℝ} (hA : ∀ t, |deriv G t| ≤ A) :
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i (fun x => G (u x))
      (fun x => deriv G (u x) * gi x) := by
  have hM := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have hGlip := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA
  have hGdiff : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hGc : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  let w : ℕ → PParabolic.Space n → ℝ := fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) u
  let Dw : ℕ → PParabolic.Space n → ℝ := fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) gi
  let un : ℕ → PParabolic.Space n → ℝ := fun k x => G (w k x)
  let gn : ℕ → PParabolic.Space n → ℝ := fun k x => deriv G (w k x) * Dw k x
  have hwC (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w k) := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hu _
  have hwm (k : ℕ) : MemLp (w k) p.q volume := PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hu _
  have hDm (k : ℕ) : MemLp (Dw k) p.q volume := PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgi _
  have hwderiv (k : ℕ) (x : PParabolic.Space n) :
      (fderiv ℝ (w k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = Dw k x := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hu hw _ _
  have hweakn (k : ℕ) : PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn Set.univ i (un k) (gn k) := by
    have hcomp : ContDiff ℝ 1 (un k) := hG.comp ((hwC k).of_le (by norm_num))
    have heq : (fun x => (fderiv ℝ (un k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) = gn k := by
      funext x
      have hdw : HasFDerivAt (w k) (fderiv ℝ (w k) x) x :=
        ((hwC k).differentiable (by norm_num)).differentiableAt.hasFDerivAt
      have hd : HasFDerivAt (un k) (deriv G (w k x) • fderiv ℝ (w k) x) x :=
        (hGdiff (w k x)).hasDerivAt.comp_hasFDerivAt x hdw
      rw [hd.fderiv]
      simp only [smul_apply, smul_eq_mul, hwderiv, gn]
    simpa only [heq] using PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hcomp
  have hmemv : ∀ v : PParabolic.Space n → ℝ, MemLp v p.q volume → MemLp (fun x => G (v x)) p.q volume :=
    fun _ hv => PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hv hG hG0 hA
  have hmemg : ∀ v d : PParabolic.Space n → ℝ, MemLp v p.q volume → MemLp d p.q volume →
      MemLp (fun x => deriv G (v x) * d x) p.q volume := by
    intro v d hv hd
    exact PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.aestronglyMeasurable hd hG hA
  have hwu : Tendsto (fun k => eLpNorm (fun x => w k x - u x) p.q volume)
      atTop (𝓝 0) := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hu
  have hDg : Tendsto (fun k => eLpNorm (fun x => Dw k x - gi x) p.q volume)
      atTop (𝓝 0) := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hgi
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  obtain ⟨σ, hσ, hσae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hwu).exists_seq_tendsto_ae
  have hun : Tendsto (fun k => eLpNorm (fun x => un (σ k) x - G (u x)) p.q volume)
      atTop (𝓝 0) := by
    have hb (k : ℕ) : eLpNorm (fun x => un (σ k) x - G (u x)) p.q volume ≤
        ENNReal.ofReal A * eLpNorm (fun x => w (σ k) x - u x) p.q volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ?_ p.q
      · exact (hmemv _ (hwm (σ k))).aestronglyMeasurable.sub
          (hmemv _ hu).aestronglyMeasurable
      filter_upwards with x
      simpa only [un, Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hM] using
        hGlip.dist_le_mul (w (σ k) x) (u x)
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A)
      (hwu.comp hσ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Function.comp_apply] using! ht) (fun _ => zero_le) hb
  have hgn : Tendsto (fun k => eLpNorm
      (fun x => gn (σ k) x - deriv G (u x) * gi x) p.q volume) atTop (𝓝 0) := by
    let B : ℕ → PParabolic.Space n → ℝ := fun k x =>
      (deriv G (w (σ k) x) - deriv G (u x)) * gi x
    have hBm (k : ℕ) : AEStronglyMeasurable (B k) volume :=
      ((hGc.comp_aestronglyMeasurable (hwm (σ k)).aestronglyMeasurable).sub
        (hGc.comp_aestronglyMeasurable hu.aestronglyMeasurable)).mul hgi.aestronglyMeasurable
    have hBb (k : ℕ) : ∀ᵐ x ∂volume, ‖B k x‖ ≤ ‖(2 * A) * gi x‖ := by
      filter_upwards with x
      have hb : |deriv G (w (σ k) x) - deriv G (u x)| ≤ 2 * A := by
        calc
          _ ≤ |deriv G (w (σ k) x)| + |deriv G (u x)| := abs_sub _ _
          _ ≤ A + A := add_le_add (hA _) (hA _)
          _ = 2 * A := (two_mul A).symm
      simpa only [B, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg hM] using
        mul_le_mul_of_nonneg_right hb (abs_nonneg (gi x))
    have hBae : ∀ᵐ x ∂volume, Tendsto (fun k => B k x) atTop (𝓝 0) := by
      filter_upwards [hσae] with x hx
      have ht := ((hGc.tendsto _).comp hx).sub_const (deriv G (u x))
      simpa only [B, sub_self, zero_mul, Function.comp_apply] using! ht.mul_const (gi x)
    have hBt := Wiener.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated hp0
      ENNReal.ofReal_ne_top hBm MemLp.zero (hgi.const_mul (2 * A)) hBb
      (by simpa only [Pi.zero_apply] using hBae)
    have hBt' : Tendsto (fun k => eLpNorm (B k) p.q volume) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using! hBt
    have hAb (k : ℕ) : eLpNorm
        (fun x => deriv G (w (σ k) x) * (Dw (σ k) x - gi x)) p.q volume ≤
        ENNReal.ofReal A * eLpNorm (fun x => Dw (σ k) x - gi x) p.q volume :=
      PParabolic.FunctionSpaces.Internal.eLpNorm_deriv_smul_le (w (σ k)) (fun x => Dw (σ k) x - gi x) hA
        ((hGc.comp_aestronglyMeasurable (hwm (σ k)).aestronglyMeasurable).smul
          ((hDm (σ k)).aestronglyMeasurable.sub hgi.aestronglyMeasurable))
    have hAt : Tendsto (fun k => eLpNorm
        (fun x => deriv G (w (σ k) x) * (Dw (σ k) x - gi x)) p.q volume)
        atTop (𝓝 0) := by
      have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A)
        (hDg.comp hσ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero, Function.comp_apply] using! ht) (fun _ => zero_le) hAb
    have hsplit (k : ℕ) : eLpNorm
        (fun x => gn (σ k) x - deriv G (u x) * gi x) p.q volume ≤
        eLpNorm (fun x => deriv G (w (σ k) x) * (Dw (σ k) x - gi x)) p.q volume +
          eLpNorm (B k) p.q volume := by
      have heq : (fun x => gn (σ k) x - deriv G (u x) * gi x) =
          fun x => deriv G (w (σ k) x) * (Dw (σ k) x - gi x) + B k x := by
        funext x
        dsimp only [gn, B]
        ring
      rw [heq]
      exact eLpNorm_add_le Fact.out
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hAt.add hBt') (fun _ => zero_le) hsplit
  exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_tendsto_eLpNorm p
    (by simpa only [Measure.restrict_univ] using hmemv u hu)
    (by simpa only [Measure.restrict_univ] using hmemg u gi hu hgi)
    (fun k => by simpa only [Measure.restrict_univ] using hmemv (w (σ k)) (hwm (σ k)))
    (fun k => by
      simpa only [Measure.restrict_univ] using
        hmemg (w (σ k)) (Dw (σ k)) (hwm (σ k)) (hDm (σ k)))
    (fun k => hweakn (σ k))
    (by simpa only [Measure.restrict_univ] using hun)
    (by simpa only [Measure.restrict_univ] using hgn)

/-- Bounded-C1 chain rule with the actual physical Euclidean gradient, on the
original global spatial carrier, without any restriction on n or on the states. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.global_sobolev_chain {n : ℕ} (p : PParabolic.Exponent)
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u (fun x => (g x).toVec))
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    {A : ℝ} (hA : ∀ t, |deriv G t| ≤ A) :
    MemLp (fun x => G (u x)) p.q volume ∧
    MemLp (fun x => deriv G (u x) • g x) p.q volume ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => G (u x))
      (fun x => (deriv G (u x) • g x).toVec) := by
  refine ⟨PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hu hG hG0 hA,
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hu.aestronglyMeasurable hg hG hA, ?_⟩
  intro i
  exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.comp_of_global_deriv_bound p hu (hg.eval_piLp i) (hw i) hG hG0 hA

end
end Wiener

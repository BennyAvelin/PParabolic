/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Smooth truncations are constructed from the local one-sided scalar approximants.
The supported approximation argument uses the original Wiener carrier.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener


/-! Smooth composition and truncation on the literal approximation-defined
zero-trace carrier. All existential witnesses carry their exact gradients. -/

@[expose] public section
namespace Wiener
open MeasureTheory Filter Topology SobolevTruncation
open scoped ENNReal
noncomputable section

private theorem weakGradientOn_of_global {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ u g) : PParabolic.FunctionSpaces.HasWeakGradientOn D u g := by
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
  simpa only [Measure.restrict_univ] using hw i φ hφ hc (Set.subset_univ _)

private theorem multiplier_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) {u g : α → ℝ} {us gs : ℕ → α → ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : MemLp g p.q μ)
    (hus : ∀ k, AEStronglyMeasurable (us k) μ)
    (hgs : ∀ k, AEStronglyMeasurable (gs k) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k => us k x) atTop (𝓝 (u x)))
    (hstrong : Tendsto (fun k => eLpNorm (fun x => gs k x - g x) p.q μ) atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ t, |φ t| ≤ A) :
    Tendsto (fun k => eLpNorm (fun x => φ (us k x) * gs k x - φ (u x) * g x) p.q μ)
      atTop (𝓝 0) := by
  let B : ℕ → α → ℝ := fun k x => (φ (us k x) - φ (u x)) * g x
  have hBm (k : ℕ) : AEStronglyMeasurable (B k) μ :=
    ((hφ.comp_aestronglyMeasurable (hus k)).sub (hφ.comp_aestronglyMeasurable hu)).mul hg.aestronglyMeasurable
  have hBb (k : ℕ) : ∀ᵐ x ∂μ, ‖B k x‖ ≤ ‖(2 * A) * g x‖ := by
    filter_upwards with x
    have hx : |φ (us k x) - φ (u x)| ≤ 2 * A :=
      (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul A).symm)
    simpa only [B, norm_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hA, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using
      mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))
  have hBae : ∀ᵐ x ∂μ, Tendsto (fun k => B k x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    simpa only [B, sub_self, zero_mul] using!
      (((hφ.tendsto _).comp hx).sub_const (φ (u x))).mul_const (g x)
  have hBlim : Tendsto (fun k => eLpNorm (B k) p.q μ) atTop (𝓝 0) := by
    have h := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top hBm MemLp.zero
      (hg.const_mul (2 * A)) hBb hBae
    simpa only [Pi.zero_apply, sub_zero] using! h
  let E : ℕ → α → ℝ := fun k x => φ (us k x) * (gs k x - g x)
  have hElim : Tendsto (fun k => eLpNorm (E k) p.q μ) atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hstrong
      (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht) (fun _ => zero_le)
    intro k
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hφ.comp_aestronglyMeasurable (hus k)).mul ((hgs k).sub hg.aestronglyMeasurable))
    exact Eventually.of_forall fun x => by
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have hsplit (k : ℕ) : (fun x => φ (us k x) * gs k x - φ (u x) * g x) =
      fun x => E k x + B k x := by
    funext x
    dsimp only [E, B]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hElim.add hBlim) (fun _ => zero_le)
  intro k
  change eLpNorm (fun x => φ (us k x) * gs k x - φ (u x) * g x) p.q μ ≤ _
  rw [hsplit k]
  exact eLpNorm_add_le Fact.out

/-- Smooth globally bounded-derivative composition preserves the original
supported-smooth approximation definition, with literal value and gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG0 : G 0 = 0) {A : ℝ} (hA : ∀ t, |deriv G t| ≤ A) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toW1pFunction.toFun = (fun x => G (u.toW1pFunction.toFun x)) ∧
      w.toW1pFunction.grad = (fun x i => deriv G (u.toW1pFunction.toFun x) *
        u.toW1pFunction.grad x i) := by
  let v := u.toW1pFunction.toFun
  let g := u.toW1pFunction.grad
  let f : ℕ → PParabolic.Space n → ℝ := u.approx
  let df : ℕ → PParabolic.Space n → PParabolic.Space n := fun k x i => fderiv ℝ (f k) x (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hGc : Continuous (deriv G) := hG1.continuous_deriv (by norm_num)
  have hfm (k : ℕ) : MemLp (f k) p.q (volume.restrict D) :=
    ((u.approx_smooth k).continuous.memLp_of_hasCompactSupport (u.approx_hasCompactSupport k)).restrict D
  have hdfm (k : ℕ) (i : Fin n) : MemLp (fun x => df k x i) p.q (volume.restrict D) := by
    have hc : Continuous (fun x => df k x i) :=
      ((u.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport
      ((u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' u.tendsto_approx).exists_seq_tendsto_ae
  let ψ : ℕ → PParabolic.Space n → ℝ := fun k x => G (f (σ k) x)
  let dψ : ℕ → PParabolic.Space n → PParabolic.Space n := fun k x i => deriv G (f (σ k) x) * df (σ k) x i
  have hψs (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := hG.comp (u.approx_smooth (σ k))
  have hsupp (k : ℕ) : tsupport (ψ k) ⊆ tsupport (f (σ k)) :=
    tsupport_comp_subset hG0 _
  have hψc (k : ℕ) : HasCompactSupport (ψ k) :=
    (u.approx_hasCompactSupport (σ k)).mono' (fun x hx => hsupp k (subset_tsupport _ hx))
  have hdψ (k : ℕ) (x : PParabolic.Space n) (i : Fin n) : fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = dψ k x i := by
    have hd := ((hG1.differentiable (by norm_num)) (f (σ k) x)).hasDerivAt.comp_hasFDerivAt x
      (((u.approx_smooth (σ k)).differentiable (by norm_num)).differentiableAt.hasFDerivAt)
    change fderiv ℝ (G ∘ f (σ k)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [hd.fderiv]
    rfl
  have hv := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound u.memLp hG1 hG0 hA
  have hg (i : Fin n) : MemLp (fun x => deriv G (v x) * g x i) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound u.memLp.aestronglyMeasurable (u.gradMemLp i) hG1 hA
  have hψm (k : ℕ) := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (hfm (σ k)) hG1 hG0 hA
  have hdψm (k : ℕ) (i : Fin n) := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
    (hfm (σ k)).aestronglyMeasurable (hdfm (σ k) i) hG1 hA
  have hweak (k : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn D (ψ k) (dψ k) := by
    apply Wiener.weakGradientOn_of_global
    intro i
    simpa only [hdψ] using PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) ((hψs k).of_le (by norm_num))
  have hvalue : Tendsto (fun k => eLpNorm (fun x => ψ k x - G (v x)) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A)
      (u.tendsto_approx.comp hσ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht) (fun _ => zero_le)
    intro k
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hψm k).aestronglyMeasurable.sub hv.aestronglyMeasurable)
    filter_upwards with x
    simpa only [ψ, Pi.sub_apply, Real.dist_eq, Real.norm_eq_abs,
      Real.coe_toNNReal _ (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)] using
      (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG1 hA).dist_le_mul (f (σ k) x) (v x)
  have hgradient (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => dψ k x i - deriv G (v x) * g x i) p.q (volume.restrict D)) atTop (𝓝 0) :=
    Wiener.multiplier_tendsto p u.memLp.aestronglyMeasurable (u.gradMemLp i)
      (fun k => (hfm (σ k)).aestronglyMeasurable) (fun k => (hdfm (σ k) i).aestronglyMeasurable) hae
      ((u.tendsto_approx_grad i).comp hσ.tendsto_atTop) hGc (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA) hA
  let w : PParabolic.FunctionSpaces.W10pFunction D p.q :=
    { toW1pFunction :=
        { toFun := fun x => G (v x)
          grad := fun x i => deriv G (v x) * g x i
          memLp := hv
          gradMemLp := hg
          hasWeakGradient := PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p hv hg
            hψm hdψm hweak hvalue hgradient }
      approx := ψ
      approx_smooth := hψs
      approx_hasCompactSupport := hψc
      approx_support_subset := fun k => (hsupp k).trans (u.approx_support_subset (σ k))
      tendsto_approx := hvalue
      tendsto_approx_grad := fun i => by simpa only [hdψ] using hgradient i }
  exact ⟨w, rfl, rfl⟩

/-- Centered positive part preserves the literal source zero-trace carrier.
Both exact representative identities concern the same produced W10 witness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_centeredPositivePart {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (c : ℝ) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toW1pFunction.toFun = (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u.toW1pFunction.toFun x)) ∧
      w.toW1pFunction.grad = (fun x i => if c < u.toW1pFunction.toFun x then
        u.toW1pFunction.grad x i else 0) := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (k : ℕ) := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth p u
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty c (δ k)) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero c (δ k))
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le c (δ k))
  choose ws hv hg using hex
  have hval := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart u.memLp c
  have hgrad (i : Fin n) : MemLp
      (fun x => if c < u.toFun x then u.grad x i else 0) p.q (volume.restrict D) := by
    exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient u.memLp.aestronglyMeasurable (u.gradMemLp i) c
  apply PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p hval hgrad ws
  · have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => (PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound u.memLp
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c (δ k)) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero c (δ k))
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le c (δ k))).aestronglyMeasurable) hval u.memLp
      (fun k => Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le c (δ k) (u.toFun x))
      (Eventually.of_forall fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox c (u.toFun x))
    simpa only [hv] using! ht
  · intro i
    have ht : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ k) (u.toFun x) * u.grad x i -
          (if c < u.toFun x then u.grad x i else 0)) p.q (volume.restrict D)) atTop (𝓝 0) := by
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
        (fun k => ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c (δ k)).comp_aestronglyMeasurable u.memLp.aestronglyMeasurable).mul
          (u.gradMemLp i).aestronglyMeasurable) (hgrad i) (u.gradMemLp i)
      · intro k
        filter_upwards with x
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c (δ k) (u.toFun x))]
        exact (mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c (δ k) (u.toFun x))
          (norm_nonneg _)).trans_eq (one_mul _)
      · filter_upwards with x
        have ht := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := c) hδpos hδlim (u.toFun x)).mul_const (u.grad x i)
        by_cases hx : c < u.toFun x <;> simpa only [hx, ite_true, ite_false, one_mul, zero_mul, Pi.mul_apply] using ht
    simpa only [hg, PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox] using! ht

/-- For c≥0 the actual uncentered truncation (u-c)+ has zero trace. The
proof does not assert that u-c itself has zero trace or belongs to global Lp. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) {c : ℝ} (hc : 0 ≤ c) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toW1pFunction.toFun = (fun x => max (u.toW1pFunction.toFun x - c) 0) ∧
      w.toW1pFunction.grad = (fun x i => if c < u.toW1pFunction.toFun x then
        u.toW1pFunction.grad x i else 0) := by
  simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, max_eq_right (neg_nonpos.mpr hc), sub_zero] using
    PParabolic.FunctionSpaces.Internal.exists_w10p_centeredPositivePart p u c

end
end Wiener

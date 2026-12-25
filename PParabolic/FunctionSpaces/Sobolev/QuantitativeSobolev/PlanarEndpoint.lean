/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.PlanarEndpointSmooth
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener

/-! Passage of the planar endpoint estimate to genuine zero-trace functions. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Wiener

private theorem norm_limit {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r) {F : ℕ → α → E} {f : α → E}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ) (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f r μ ≠ ⊤)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - f x) r μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) r μ) atTop (𝓝 (eLpNorm f r μ)) := by
  have hupper : ∀ k, eLpNorm (F k) r μ ≤
      eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    refine (le_of_eq ?_).trans (eLpNorm_add_le hr)
    congr 1
    funext x
    simp only [Pi.add_apply, add_sub_cancel]
  have hneg : ∀ k, eLpNorm (fun x => f x - F k x) r μ =
      eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    rw [show (fun x => f x - F k x) = -(fun x => F k x - f x) by
      funext x; simp only [Pi.neg_apply, neg_sub], eLpNorm_neg]
  have hlower : ∀ k, eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ ≤
      eLpNorm (F k) r μ := by
    intro k
    rw [tsub_le_iff_right]
    calc
      eLpNorm f r μ = eLpNorm (fun x => F k x + (f x - F k x)) r μ := by
        congr 1; funext x; abel
      _ ≤ eLpNorm (F k) r μ + eLpNorm (fun x => f x - F k x) r μ :=
        eLpNorm_add_le hr
      _ = _ := by rw [hneg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k => eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ)
    (h := fun k => eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ)
    ?_ ?_ hlower hupper
  · simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl hfin)
  · simpa only [add_zero] using Tendsto.const_add (eLpNorm f r μ) h

private theorem norm_four {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ENorm E]
    (μ : Measure α) (f : α → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ^ (4:ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (4:ℝ) ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := (4:ℝ≥0)) (by norm_num) hf

private theorem norm_two {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ENorm E]
    (μ : Measure α) (f : α → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2:ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := (2:ℝ≥0)) (by norm_num) hf

private theorem gradient_support_subset {D : Set (PParabolic.Space 2)}
    {φ : PParabolic.Space 2 → ℝ} (hs : tsupport φ ⊆ D) :
    Function.support (fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) ⊆ D := by
  intro x hx
  by_contra hxD
  have hxs : x ∉ tsupport φ := fun h => hxD (hs h)
  have hz : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd : fderiv ℝ φ x = 0 := by simpa using hz.fderiv_eq
  apply hx
  change PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0
  rw [hd]
  rfl

/-- The planar endpoint holds on the actual smooth-approximation-defined
zero-trace carrier. There is no sign, boundedness, or extra regularity premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.spatial_ladyzhenskaya_zeroTrace {D : Set (PParabolic.Space 2)}
    (p : PParabolic.Exponent) (hp : p.val = 2) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫⁻ x, ‖u x‖ₑ ^ (4:ℝ) ∂volume.restrict D) ≤
      16 * (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ ^ (2:ℝ) ∂volume.restrict D) *
        (∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂volume.restrict D) := by
  let μ := volume.restrict D
  let G : PParabolic.Space 2 → PParabolic.HilbertVec 2 := fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  let Gseq : ℕ → PParabolic.Space 2 → PParabolic.HilbertVec 2 :=
    fun k x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hq : p.q = 2 := by simp only [PParabolic.Exponent.q,hp,ENNReal.ofReal_ofNat]
  have hG : MemLp G p.q μ := MemLp.of_eval_piLp u.gradMemLp
  have hGseq (k : ℕ) : MemLp (Gseq k) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact (((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.memLp_of_hasCompactSupport
        ((u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
  have hφseq (k : ℕ) : AEStronglyMeasurable (u.approx k) μ :=
    (u.approx_smooth k).continuous.aestronglyMeasurable
  have hGsub : Tendsto (fun k => eLpNorm (fun x => Gseq k x-G x) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => (hGseq k).aestronglyMeasurable.sub hG.aestronglyMeasurable)
    intro i
    exact u.tendsto_approx_grad i
  have hGnorm := Wiener.norm_limit (inferInstance : Fact (1 ≤ p.q)).out
    (fun k => (hGseq k).aestronglyMeasurable) hG.aestronglyMeasurable hG.eLpNorm_ne_top hGsub
  have hUnorm := Wiener.norm_limit (inferInstance : Fact (1 ≤ p.q)).out
    hφseq u.memLp.aestronglyMeasurable u.memLp.eLpNorm_ne_top u.tendsto_approx
  simp only [hq] at hGnorm hUnorm
  have hGtop : eLpNorm G 2 μ ≠ ⊤ := by simpa only [hq] using hG.eLpNorm_ne_top
  have hUtop : eLpNorm u.toFun 2 μ ≠ ⊤ := by simpa only [hq] using u.memLp.eLpNorm_ne_top
  let A := 16 * eLpNorm G 2 μ ^ (2:ℝ) * eLpNorm u.toFun 2 μ ^ (2:ℝ)
  let Aseq := fun k => 16 * eLpNorm (Gseq k) 2 μ ^ (2:ℝ) *
    eLpNorm (u.approx k) 2 μ ^ (2:ℝ)
  have hGpow := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp hGnorm
  have hUpow := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp hUnorm
  have hA : Tendsto Aseq atTop (𝓝 A) := by
    apply ENNReal.Tendsto.mul
      (ENNReal.Tendsto.const_mul hGpow (Or.inr (by norm_num)))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hUtop)) hUpow
    exact Or.inr (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hGtop))
  have hbound (k : ℕ) : eLpNorm (u.approx k) 4 μ ^ (4:ℝ) ≤ Aseq k := by
    have hs := PParabolic.FunctionSpaces.Internal.spatial_ladyzhenskaya_smooth (u.approx k) (u.approx_smooth k)
      (u.approx_hasCompactSupport k)
    dsimp only at hs
    have hφ : AEStronglyMeasurable (u.approx k) volume :=
      (u.approx_smooth k).continuous.aestronglyMeasurable
    have hGrad : AEStronglyMeasurable (Gseq k) volume := by
      apply Continuous.aestronglyMeasurable
      apply (PParabolic.HilbertVec.ofVecL 2).continuous.comp
      apply continuous_pi
      intro i
      exact ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
    rw [← Wiener.norm_four volume (u.approx k) hφ, ← Wiener.norm_two volume (Gseq k) hGrad,
      ← Wiener.norm_two volume (u.approx k) hφ] at hs
    have hv : Function.support (u.approx k) ⊆ D :=
      subset_closure.trans (u.approx_support_subset k)
    have hg : Function.support (Gseq k) ⊆ D := Wiener.gradient_support_subset (u.approx_support_subset k)
    simpa only [Aseq,μ,eLpNorm_restrict_eq_of_support_subset hφ hv,
      eLpNorm_restrict_eq_of_support_subset hGrad hg] using hs
  have hm : TendstoInMeasure μ u.approx atTop u.toFun :=
    tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero u.tendsto_approx
  have hroot : eLpNorm u.toFun 4 μ ≤ A ^ (1/(4:ℝ)) := by
    have hlim := (ENNReal.continuous_rpow_const (y := 1/(4:ℝ))).tendsto _ |>.comp hA
    have hb (k : ℕ) : eLpNorm (u.approx k) 4 μ ≤ Aseq k ^ (1/(4:ℝ)) := by
      apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<4)).mp
      simpa only [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (4:ℝ) ≠ 0),
        ENNReal.rpow_one] using hbound k
    by_contra h
    obtain ⟨b,hb1,hb2⟩ := exists_between (lt_of_not_ge h)
    have hev : ∀ᶠ k in atTop, eLpNorm (u.approx k) 4 μ ≤ b := by
      filter_upwards [(tendsto_order.1 hlim).2 b hb1] with k hk
      exact (hb k).trans hk.le
    exact (not_lt_of_ge (eLpNorm_le_of_tendstoInMeasure hev hm hφseq)) hb2
  have hfinal := ENNReal.rpow_le_rpow hroot (by norm_num : (0:ℝ) ≤ 4)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (4:ℝ) ≠ 0),
    ENNReal.rpow_one] at hfinal
  simpa only [Wiener.norm_four μ u.toFun u.memLp.aestronglyMeasurable,
    Wiener.norm_two μ G hG.aestronglyMeasurable,
    Wiener.norm_two μ u.toFun u.memLp.aestronglyMeasurable, A, μ, G] using hfinal

end Wiener

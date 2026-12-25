/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Order caps retain compact support and give L2 convergence by the actual original L2 value. -/
private theorem compact_caps_L2_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (v : ℕ → α → ℝ)
    (hu : MemLp u 2 μ) (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun k => v k x) atTop (𝓝 (u x))) :
    Tendsto (fun k => eLpNorm
      (fun x => min (max (u x) 0) (max (v k x) 0)-u x) 2 μ) atTop (𝓝 0) := by
  apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fun k => (hu.aestronglyMeasurable.sup aestronglyMeasurable_const).inf
      ((hv k).sup aestronglyMeasurable_const)) hu hu
  · intro k
    filter_upwards [hu0] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx]
    rw [abs_of_nonneg (le_min (le_max_right _ _) (le_max_right _ _))]
    exact (min_le_left _ _).trans_eq (max_eq_left hx)
  · filter_upwards [hu0,hconv] with x hx ht
    have hmax : Tendsto (fun k => max (v k x) 0) atTop (𝓝 (max (u x) 0)) :=
      ht.max tendsto_const_nhds
    change Tendsto (fun k => min (max (u x) 0) (max (v k x) 0)) atTop (𝓝 (u x))
    simpa only [max_eq_left hx,min_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => max (u x) 0) atTop
        (𝓝 (max (u x) 0))).min hmax

/-- The cap cannot acquire support away from its actual compact approximant. -/
theorem _root_.PParabolic.Comparison.Internal.compact_caps_support_subset {n : ℕ} (u v : PParabolic.Space n → ℝ) :
    Function.support (fun x => min (max (u x) 0) (max (v x) 0)) ⊆ tsupport v := by
  intro x hx
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport hn
  apply hx
  change min (max (u x) 0) (max (v x) 0) = 0
  rw [hz,max_self,min_eq_right (le_max_right _ _)]

/-- Literal minimum chain rule on any open domain, with no boundary geometry. -/
theorem _root_.PParabolic.Comparison.Internal.min_weakGradient {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (u v : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => min (u x) (v x))
      (fun x i => u.grad x i - if 0 < u x-v x then u.grad x i-v.grad x i else 0) := by
  have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -v x) (fun x i => -v.grad x i) := by
    simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) v.hasWeakGradient
  have hdiff : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x-v x)
      (fun x i => u.grad x i-v.grad x i) := by
    simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
      PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p u.memLp v.memLp.neg u.gradMemLp
        (fun i => (v.gradMemLp i).neg) u.hasWeakGradient hneg
  let a : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u x-v x
      grad := fun x i => u.grad x i-v.grad x i
      memLp := u.memLp.sub v.memLp
      gradMemLp := fun i => (u.gradMemLp i).sub (v.gradMemLp i)
      hasWeakGradient := hdiff }
  let b := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD a
  have hbneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -b x) (fun x i => -b.grad x i) := by
    simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) b.hasWeakGradient
  have hmin := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p u.memLp b.memLp.neg u.gradMemLp
    (fun i => (b.gradMemLp i).neg) u.hasWeakGradient hbneg
  have heq (x : PParabolic.Space n) : u x + -b x = min (u x) (v x) := by
    change u x + -max (u x-v x) 0 = min (u x) (v x)
    by_cases h : u x ≤ v x
    · rw [max_eq_right (sub_nonpos.mpr h),neg_zero,add_zero,min_eq_left h]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),min_eq_right (le_of_not_ge h)]
      ring
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x + -b x)
    (fun x i => u.grad x i + -b.grad x i) at hmin
  simp_rw [heq] at hmin
  simpa only [b,PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p,a,sub_eq_add_neg] using hmin

/-- Gradient error of an order cap is controlled by the actual approximant gradient error. -/
private theorem min_gradient_error_bound {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (u v : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    eLpNorm (fun x => PParabolic.HilbertVec.ofVec
      (fun i => u.grad x i - (if 0 < u x-v x then u.grad x i-v.grad x i else 0)) -
        PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) ≤
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (v.grad x)-PParabolic.HilbertVec.ofVec (u.grad x))
        p.q (volume.restrict D) := by
  have hum : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hvm : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp v.gradMemLp
  have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient
    (u.memLp.sub v.memLp).aestronglyMeasurable (hum.sub hvm) 0
  apply eLpNorm_mono
  · apply ht.aestronglyMeasurable.neg.congr
    filter_upwards with x
    apply PiLp.ext
    intro i
    dsimp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator]
    split <;> simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] <;> ring
  intro x
  by_cases h : 0 < u x-v x
  · have heq : PParabolic.HilbertVec.ofVec
        (fun i => u.grad x i - (if 0 < u x-v x then u.grad x i-v.grad x i else 0)) =
        PParabolic.HilbertVec.ofVec (v.grad x) := by
      apply PiLp.ext
      intro i
      simp only [h,ite_true]
      ring
    rw [heq]
  · have heq : PParabolic.HilbertVec.ofVec
        (fun i => u.grad x i - (if 0 < u x-v x then u.grad x i-v.grad x i else 0)) =
        PParabolic.HilbertVec.ofVec (u.grad x) := by
      apply PiLp.ext
      intro i
      simp only [h,ite_false,sub_zero]
    rw [heq,sub_self,norm_zero]
    exact norm_nonneg _

/-- Actual W10 approximation produces compact order caps converging in the original L2 space. -/
theorem _root_.PParabolic.Comparison.Internal.exists_w10p_compact_caps_L2 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (hu2 : MemLp u.toFun 2 (volume.restrict D))
    (hu0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ k, Function.support (fun x => min (max (u x) 0) (max (u.approx (σ k) x) 0))
        ⊆ tsupport (u.approx (σ k))) ∧
      (∀ k, HasCompactSupport (u.approx (σ k)) ∧ tsupport (u.approx (σ k)) ⊆ D) ∧
      Tendsto (fun k => eLpNorm (fun x =>
        min (max (u x) 0) (max (u.approx (σ k) x) 0)-u x) 2 (volume.restrict D))
        atTop (𝓝 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable (u.approx k) (volume.restrict D) :=
    (u.approx_smooth k).continuous.aestronglyMeasurable
  obtain ⟨σ,hσ,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero u.tendsto_approx).exists_seq_tendsto_ae
  exact ⟨σ,hσ,fun k => PParabolic.Comparison.Internal.compact_caps_support_subset _ _,
    fun k => ⟨u.approx_hasCompactSupport _,u.approx_support_subset _⟩,
    Wiener.compact_caps_L2_tendsto _ _ _ hu2 (fun k => hm (σ k)) hu0 hae⟩

/-- Strong convergence of approximant gradients controls the capped gradient in the same Lp norm. -/
theorem _root_.PParabolic.Comparison.Internal.min_gradient_tendsto {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (v : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hv : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.HilbertVec.ofVec ((v k).grad x)-PParabolic.HilbertVec.ofVec (u.grad x))
        p.q (volume.restrict D)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => PParabolic.HilbertVec.ofVec
      (fun i => u.grad x i - (if 0 < u x-v k x then u.grad x i-(v k).grad x i else 0)) -
        PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => zero_le) (fun k => Wiener.min_gradient_error_bound p u (v k))
end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps

import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import PParabolic.Equation.Operator.SharpCoercivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Zero trace witnesses for positive excesses and the resulting affine comparison. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff

namespace PParabolic.Elliptic.Internal.Comparison

/-- Produce one zero-trace witness for the positive part of the difference of
two ordered affine-trace data, with a nonnegative constant shift. -/
theorem exists_affine_excess_zero_trace {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g₁ g₂ : Space n → ℝ) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
    (hb₁ : Elliptic.Internal.Comparison.HasAffineTrace p D g₁ b₁)
    (hb₂ : Elliptic.Internal.Comparison.HasAffineTrace p D g₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ wₖ : FunctionSpaces.W10pFunction D p.q,
      wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) := by
  obtain ⟨v₁, hv₁⟩ := hb₁
  obtain ⟨v₂, hv₂⟩ := hb₂
  obtain ⟨a, ha, _⟩ := FunctionSpaces.Internal.exists_w10p_sub hD p v₁ v₂
  let d : Space n → ℝ := fun x => g₂ x - g₁ x + k
  have hd : ContDiff ℝ ∞ d := by
    exact (hg₂.sub hg₁).add contDiff_const
  obtain ⟨u, hu, _⟩ := Elliptic.Internal.Comparison.exists_smooth_lifting_w1p p hD hDb d hd
  have hu_nonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x := by
    filter_upwards [horder] with x hx
    rw [hu]
    dsimp [d]
    linarith
  obtain ⟨wₖ, hwₖ⟩ :=
    Elliptic.Internal.Comparison.exists_w10p_positivePart_below_nonnegative p hD a u hu_nonneg
  have hdiff :
      (fun x => a.toW1pFunction.toFun x - u.toFun x) =ᵐ[volume.restrict D]
        (fun x => b₁.toFun x - b₂.toFun x - k) := by
    filter_upwards [hv₁, hv₂] with x hb₁x hb₂x
    rw [ha, hu, hb₁x, hb₂x]
    dsimp [d]
    ring
  refine ⟨wₖ, ?_⟩
  filter_upwards [hwₖ, hdiff] with x hwₖx hdiffx
  rw [hwₖx, hdiffx]

/-- The strict positive-excess set for ordered affine Sobolev data. -/
def affineExcessSet {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q) (k : ℝ) : Set (Space n) :=
  {x | x ∈ D ∧ b₁.toFun x - b₂.toFun x > k}

/-- The vector field `1_{A_k}(∇b₁-∇b₂)` associated with
`affineExcessSet`. -/
noncomputable def affineExcessGradient {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q) (k : ℝ) : Space n → Space n := by
  classical
  exact fun x => if x ∈ affineExcessSet p b₁ b₂ k then b₁.grad x - b₂.grad x else 0

/-- Choose one zero-trace representative of the ordered affine excess whose
value is `(b₁-b₂-k)₊` and whose weak gradient is the strict excess indicator
times `∇b₁-∇b₂`. On the threshold level set the representative gradient is
zero. -/
theorem exists_affine_excess_zero_trace_with_gradient {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g₁ g₂ : Space n → ℝ) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
    (hb₁ : Elliptic.Internal.Comparison.HasAffineTrace p D g₁ b₁)
    (hb₂ : Elliptic.Internal.Comparison.HasAffineTrace p D g₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ wₖ : FunctionSpaces.W10pFunction D p.q,
      wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) ∧
      wₖ.toW1pFunction.grad =ᵐ[volume.restrict D]
        affineExcessGradient p b₁ b₂ k := by
  classical
  set_option linter.style.haveILetI false in
  letI instE2aTruncationGradientFiniteMeasure : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let negativeB₂ : FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => -b₂.toFun x
    grad := fun x i => -b₂.grad x i
    memLp := b₂.memLp.neg
    gradMemLp := fun i => (b₂.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
        FunctionSpaces.Internal.weakGradient_smul (-1) b₂.hasWeakGradient }
  let difference : FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => b₁.toFun x - b₂.toFun x
    grad := fun x i => b₁.grad x i - b₂.grad x i
    memLp := b₁.memLp.sub b₂.memLp
    gradMemLp := fun i => (b₁.gradMemLp i).sub (b₂.gradMemLp i)
    hasWeakGradient := by
      have hsum := FunctionSpaces.Internal.weakGradient_add_of_memLp hD p
        b₁.memLp negativeB₂.memLp b₁.gradMemLp negativeB₂.gradMemLp
        b₁.hasWeakGradient negativeB₂.hasWeakGradient
      simpa only [Pi.add_apply, sub_eq_add_neg] using hsum }
  let shifted : FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => difference.toFun x - k
    grad := difference.grad
    memLp := difference.memLp.sub (memLp_const k)
    gradMemLp := difference.gradMemLp
    hasWeakGradient := by
      have hconst : FunctionSpaces.HasWeakGradientOn D
          (fun _ : Space n => -k) (fun _ : Space n => (0 : Space n)) :=
        Equation.Internal.LocalEnergy.Weak.weakGradient_const D (-k)
      have hsum := FunctionSpaces.Internal.weakGradient_add_of_memLp hD p
        difference.memLp (memLp_const (-k)) difference.gradMemLp (fun _ => MemLp.zero)
        difference.hasWeakGradient hconst
      simpa only [Pi.add_apply, Pi.zero_apply, add_zero, sub_eq_add_neg] using hsum }
  let positive := FunctionSpaces.Internal.Replacement.Order.positivePartW1p p hD shifted
  obtain ⟨wₖ, hwₖ⟩ := exists_affine_excess_zero_trace p hD hDb g₁ g₂ hg₁ hg₂
    b₁ b₂ hb₁ hb₂ horder k hk
  have hpositiveValue : positive.toFun =ᵐ[volume.restrict D]
      (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) := by
    filter_upwards with x
    rfl
  have hwValue : wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D] positive.toFun :=
    hwₖ.trans hpositiveValue.symm
  have htransport : FunctionSpaces.HasWeakGradientOn D positive.toFun wₖ.toW1pFunction.grad :=
    FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hwValue
      (fun _ => Filter.Eventually.of_forall fun _ => rfl)
      wₖ.toW1pFunction.hasWeakGradient
  have hgrad := FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
    wₖ.toW1pFunction.gradMemLp positive.gradMemLp htransport positive.hasWeakGradient
  have hgradFormula : wₖ.toW1pFunction.grad =ᵐ[volume.restrict D]
      affineExcessGradient p b₁ b₂ k := by
    filter_upwards [ae_all_iff.mpr hgrad,
      ae_restrict_mem (μ := volume) hD.measurableSet] with x hxgrad hxD
    funext i
    have hcoordinate : positive.grad x i =
        affineExcessGradient p b₁ b₂ k x i := by
      change (if 0 < b₁.toFun x - b₂.toFun x - k
        then b₁.grad x i - b₂.grad x i else 0) = _
      by_cases hpos : 0 < b₁.toFun x - b₂.toFun x - k
      · have hexcess : x ∈ affineExcessSet p b₁ b₂ k := by
          exact ⟨hxD, sub_pos.mp hpos⟩
        simp [affineExcessGradient, hexcess, hpos]
      · have hnot : x ∉ affineExcessSet p b₁ b₂ k := by
          intro hexcess
          exact hpos (sub_pos.mpr hexcess.2)
        simp [affineExcessGradient, hnot, hpos]
    rw [hxgrad i]
    exact hcoordinate
  exact ⟨wₖ, hwₖ.trans hpositiveValue, hgradFormula⟩

/-- Ordered affine boundary data and ordered flux pairings imply
almost-everywhere order of the corresponding Sobolev witnesses. -/
theorem ae_le_of_ordered_affine_trace_of_flux_le {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (g₁ g₂ : Space n → ℝ)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
    (hb₁ : Elliptic.Internal.Comparison.HasAffineTrace p D g₁ b₁)
    (hb₂ : Elliptic.Internal.Comparison.HasAffineTrace p D g₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (hflux : ∀ φ : FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toW1pFunction.toFun x) →
      (∫ x in D,
        inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₁.grad x)))
          (HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤
      (∫ x in D,
        inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₂.grad x)))
          (HilbertVec.ofVec (φ.toW1pFunction.grad x)))) :
    ∀ᵐ x ∂volume.restrict D, b₁.toFun x ≤ b₂.toFun x := by
  classical
  obtain ⟨w, hwValue, hwGrad⟩ :=
    exists_affine_excess_zero_trace_with_gradient p hD hDb g₁ g₂ hg₁ hg₂ b₁ b₂ hb₁ hb₂ horder 0 le_rfl
  have hwNonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ w.toW1pFunction.toFun x := by
    filter_upwards [hwValue] with x hx
    rw [hx]
    exact le_max_right _ _
  have hG₁ : MemLp (fun x => HilbertVec.ofVec (b₁.grad x)) p.q
      (volume.restrict D) := MemLp.of_eval_piLp b₁.gradMemLp
  have hG₂ : MemLp (fun x => HilbertVec.ofVec (b₂.grad x)) p.q
      (volume.restrict D) := MemLp.of_eval_piLp b₂.gradMemLp
  have hGw : MemLp (fun x => HilbertVec.ofVec (w.grad x)) p.q
      (volume.restrict D) := MemLp.of_eval_piLp w.gradMemLp
  let f : Space n → ℝ := fun x =>
    inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₁.grad x)))
        (HilbertVec.ofVec (w.grad x)) -
      inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₂.grad x)))
        (HilbertVec.ofVec (w.grad x))
  have hInt₁ : Integrable (fun x =>
      inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₁.grad x)))
        (HilbertVec.ofVec (w.grad x))) (volume.restrict D) :=
    Equation.Internal.integrable_pFlux_inner p hG₁ hGw
  have hInt₂ : Integrable (fun x =>
      inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₂.grad x)))
        (HilbertVec.ofVec (w.grad x))) (volume.restrict D) :=
    Equation.Internal.integrable_pFlux_inner p hG₂ hGw
  have hInt : Integrable f (volume.restrict D) := hInt₁.sub hInt₂
  have hGmask : (fun x => HilbertVec.ofVec (w.grad x)) =ᵐ[volume.restrict D]
      (fun x => if x ∈ affineExcessSet p b₁ b₂ 0 then
        HilbertVec.ofVec (b₁.grad x) - HilbertVec.ofVec (b₂.grad x) else 0) := by
    filter_upwards [hwGrad] with x hx
    rw [hx]
    by_cases hA : x ∈ affineExcessSet p b₁ b₂ 0
    · simp only [affineExcessGradient, if_pos hA]
      exact (HilbertVec.ofVecL n).map_sub _ _
    · simp [affineExcessGradient, hA]
  have hNonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x := by
    filter_upwards [hGmask] with x hx
    dsimp only [f]
    rw [hx]
    by_cases hA : x ∈ affineExcessSet p b₁ b₂ 0
    · rw [if_pos hA, ← inner_sub_left]
      exact (mul_nonneg (by positivity)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans
          (PParabolic.pLaplace_strongly_monotone p (le_of_lt hp) n
            (HilbertVec.ofVec (b₁.grad x)) (HilbertVec.ofVec (b₂.grad x)))
    · simp [hA]
  have hIntegralUpper : (∫ x in D, f x) ≤ 0 := by
    rw [integral_sub hInt₁ hInt₂]
    exact sub_nonpos.mpr (hflux w hwNonneg)
  have hIntegralNonneg : 0 ≤ (∫ x in D, f x) := integral_nonneg_of_ae hNonneg
  have hIntegralZero : (∫ x in D, f x) = 0 := le_antisymm hIntegralUpper hIntegralNonneg
  have hfZero := (integral_eq_zero_iff_of_nonneg_ae hNonneg hInt).mp hIntegralZero
  have hGradZero : (fun x => HilbertVec.ofVec (w.grad x)) =ᵐ[volume.restrict D] 0 := by
    filter_upwards [hfZero, hGmask] with x hfx hx
    by_cases hA : x ∈ affineExcessSet p b₁ b₂ 0
    · have hPair : inner ℝ
          (Equation.pFlux p (HilbertVec.ofVec (b₁.grad x)) -
            Equation.pFlux p (HilbertVec.ofVec (b₂.grad x)))
          (HilbertVec.ofVec (b₁.grad x) - HilbertVec.ofVec (b₂.grad x)) = 0 := by
        dsimp only [f] at hfx
        rw [hx, if_pos hA] at hfx
        rw [← inner_sub_left] at hfx
        exact hfx
      have hmono := PParabolic.pLaplace_strongly_monotone p (le_of_lt hp) n
        (HilbertVec.ofVec (b₁.grad x)) (HilbertVec.ofVec (b₂.grad x))
      have hCoeff : 0 < (2 : ℝ) ^ (2 - p.val) := by positivity
      have hNormZero :
          ‖HilbertVec.ofVec (b₁.grad x) - HilbertVec.ofVec (b₂.grad x)‖ = 0 := by
        by_contra hne
        have hNormPos :
            0 < ‖HilbertVec.ofVec (b₁.grad x) - HilbertVec.ofVec (b₂.grad x)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hPowPos := Real.rpow_pos_of_pos hNormPos p.val
        rw [hPair] at hmono
        have := mul_pos hCoeff hPowPos
        linarith
      have hVecZero :
          HilbertVec.ofVec (b₁.grad x) - HilbertVec.ofVec (b₂.grad x) = 0 :=
        norm_eq_zero.mp hNormZero
      simp [hx, hA, hVecZero]
    · rw [hx, if_neg hA]
      rfl
  let i : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  have hCoordZero : (fun x => w.grad x i) =ᵐ[volume.restrict D] 0 :=
    hGradZero.mono fun x hx => congrArg (fun z : HilbertVec n => z i) hx
  have hwValueZero := Elliptic.Internal.Comparison.w10p_value_zero_of_gradient_coord_zero
    p hDb w i hCoordZero
  filter_upwards [hwValue, hwValueZero] with x hx₁ hx₂
  have hx₁' : w.toFun x = max (b₁.toFun x - b₂.toFun x) 0 := by
    simpa only [sub_zero] using hx₁
  have hle := le_max_left (b₁.toFun x - b₂.toFun x) 0
  rw [← hx₁', hx₂] at hle
  exact sub_nonpos.mp hle

end PParabolic.Elliptic.Internal.Comparison

end

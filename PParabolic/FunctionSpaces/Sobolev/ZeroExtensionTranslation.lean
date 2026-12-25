/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.ZeroExtensionTranslationSmooth
namespace Wiener
end Wiener


/-! Translation of the literal zero extension of a raw W10p witness. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace Wiener

private def w10pZeroTranslationValue {n : ℕ} {U : Set (PParabolic.Space n)}
    {p : PParabolic.Exponent} (u : PParabolic.FunctionSpaces.W10pFunction U p.q) : PParabolic.Space n → ℝ :=
  Set.indicator U u.toW1pFunction.toFun

private def w10pZeroTranslationGradientCoord {n : ℕ} {U : Set (PParabolic.Space n)}
    {p : PParabolic.Exponent} (u : PParabolic.FunctionSpaces.W10pFunction U p.q) (i : Fin n) :
    PParabolic.Space n → ℝ :=
  Set.indicator U (fun x => u.toW1pFunction.grad x i)

private theorem translation_approx_eq_zero_of_not_mem {n : ℕ} {U : Set (PParabolic.Space n)}
    {p : PParabolic.Exponent} (u : PParabolic.FunctionSpaces.W10pFunction U p.q) (k : ℕ)
    {x : PParabolic.Space n} (hx : x ∉ U) : u.approx k x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hx_support
  exact hx (u.approx_support_subset k hx_support)

private theorem translation_approx_gradient_eq_zero_of_not_mem
    {n : ℕ} {U : Set (PParabolic.Space n)} {p : PParabolic.Exponent}
    (u : PParabolic.FunctionSpaces.W10pFunction U p.q) (k : ℕ) (i : Fin n)
    {x : PParabolic.Space n} (hx : x ∉ U) :
    (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
  have hx_support : x ∉ tsupport (u.approx k) := fun hx_support =>
    hx (u.approx_support_subset k hx_support)
  have hzero : u.approx k =ᶠ[nhds x] 0 :=
    (isClosed_tsupport (f := u.approx k)).isOpen_compl.eventually_mem hx_support |>.mono
      (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  rw [hzero.fderiv_eq]
  simp only [fderiv_zero, Pi.zero_apply, zero_apply]

private theorem translation_approx_sub_value_eq_indicator
    {n : ℕ} {U : Set (PParabolic.Space n)} {p : PParabolic.Exponent}
    (u : PParabolic.FunctionSpaces.W10pFunction U p.q) (k : ℕ) :
    (fun x => u.approx k x - w10pZeroTranslationValue u x) =
      Set.indicator U (fun x => u.approx k x - u.toW1pFunction.toFun x) := by
  funext x
  by_cases hx : x ∈ U
  · simp [w10pZeroTranslationValue, hx]
  · simp [w10pZeroTranslationValue, hx, translation_approx_eq_zero_of_not_mem u k hx]

private theorem translation_approx_gradient_sub_coord_eq_indicator
    {n : ℕ} {U : Set (PParabolic.Space n)} {p : PParabolic.Exponent}
    (u : PParabolic.FunctionSpaces.W10pFunction U p.q) (k : ℕ) (i : Fin n) :
    (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
      w10pZeroTranslationGradientCoord u i x) =
      Set.indicator U (fun x =>
        (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - u.toW1pFunction.grad x i) := by
  funext x
  by_cases hx : x ∈ U
  · simp [w10pZeroTranslationGradientCoord, hx]
  · simp [w10pZeroTranslationGradientCoord, hx,
      translation_approx_gradient_eq_zero_of_not_mem u k i hx]

private theorem increment_error_identity (a b c d : ℝ) :
    a - b = (c - d) + ((d - b) - (c - a)) := by
  ring

private theorem eLpNorm_increment_le_add_error {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f v : PParabolic.Space n → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hv : AEStronglyMeasurable v volume) (h : PParabolic.Space n) :
    eLpNorm (fun x => v (x + h) - v x) p volume ≤
      eLpNorm (fun x => f (x + h) - f x) p volume +
        2 * eLpNorm (f - v) p volume := by
  let error : PParabolic.Space n → ℝ := f - v
  let errorShift : PParabolic.Space n → ℝ := error ∘ (fun x => x + h)
  have he : AEStronglyMeasurable error volume := hf.sub hv
  have hes : AEStronglyMeasurable errorShift volume :=
    he.comp_measurePreserving (measurePreserving_add_right volume h)
  have hs : eLpNorm errorShift p volume = eLpNorm error p volume :=
    eLpNorm_comp_measurePreserving (p := p) (g := error) he
      (measurePreserving_add_right volume h)
  have hc : eLpNorm (error - errorShift) p volume ≤
      2 * eLpNorm error p volume := by
    calc
      _ ≤ eLpNorm error p volume + eLpNorm errorShift p volume :=
        eLpNorm_sub_le hp
      _ = 2 * eLpNorm error p volume := by rw [hs, two_mul]
  have hi : AEStronglyMeasurable (fun x => f (x + h) - f x) volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right volume h)).sub hf
  have hid : (fun x => v (x + h) - v x) =
      (fun x => f (x + h) - f x) + (error - errorShift) := by
    funext x
    exact increment_error_identity (v (x + h)) (v x) (f (x + h)) (f x)
  calc
    _ = eLpNorm ((fun x => f (x + h) - f x) + (error - errorShift)) p volume :=
      congrArg (fun g : PParabolic.Space n → ℝ => eLpNorm g p volume) hid
    _ ≤ eLpNorm (fun x => f (x + h) - f x) p volume +
        eLpNorm (error - errorShift) p volume :=
      eLpNorm_add_le hp
    _ ≤ eLpNorm (fun x => f (x + h) - f x) p volume +
        2 * eLpNorm (f - v) p volume := add_le_add_right hc _

/-- Translation of the literal zero extension of an actual finite-`p`
zero-trace Sobolev function is bounded by translation length times the sum of
the original coordinate gradient norms. The proof uses the witness's genuine
supported smooth approximations, including when the dimension is zero. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.w10p_zero_extension_translation_bound
    {n : ℕ} {U : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hU : IsOpen U)
    (u : PParabolic.FunctionSpaces.W10pFunction U p.q) (h : PParabolic.Space n) :
    eLpNorm (fun x => Set.indicator U u.toW1pFunction.toFun (x + h) -
      Set.indicator U u.toW1pFunction.toFun x) p.q volume ≤
      ENNReal.ofReal (PParabolic.spatialLength h) *
        ∑ i : Fin n, eLpNorm (fun x => u.toW1pFunction.grad x i) p.q
          (volume.restrict U) := by
  change eLpNorm (fun x => Wiener.w10pZeroTranslationValue u (x + h) -
      Wiener.w10pZeroTranslationValue u x) p.q volume ≤
    ENNReal.ofReal (PParabolic.spatialLength h) *
      ∑ i : Fin n, eLpNorm (fun x => u.toW1pFunction.grad x i) p.q
        (volume.restrict U)
  have hpq : (1 : ℝ≥0∞) ≤ p.q := by
    rw [PParabolic.Exponent.q, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt p.one_lt)
  let value := Wiener.w10pZeroTranslationValue u
  let grad (i : Fin n) := Wiener.w10pZeroTranslationGradientCoord u i
  have hvalue_mem : MemLp value p.q volume := by
    exact (MeasureTheory.memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2
      u.toW1pFunction.memLp
  have hgrad_mem (i : Fin n) : MemLp (grad i) p.q volume := by
    exact (MeasureTheory.memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2
      (u.toW1pFunction.gradMemLp i)
  have happ_mem (k : ℕ) : MemLp (u.approx k) p.q volume :=
    (u.approx_smooth k).continuous.memLp_of_hasCompactSupport (u.approx_hasCompactSupport k)
  have happgrad_mem (k : ℕ) (i : Fin n) :
      MemLp (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume := by
    have hcont : Continuous
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      exact ((u.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply
        continuous_const
    have hcompact : HasCompactSupport
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      simpa only using
        (u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
    exact hcont.memLp_of_hasCompactSupport hcompact
  have hvalue_error_tendsto :
      Tendsto (fun k => eLpNorm (fun x => u.approx k x - value x) p.q volume)
        atTop (nhds 0) := by
    refine u.tendsto_approx.congr (fun k => ?_)
    rw [Wiener.translation_approx_sub_value_eq_indicator,
      MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
  have hgrad_error_tendsto (i : Fin n) :
      Tendsto (fun k => eLpNorm
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - grad i x)
        p.q volume) atTop (nhds 0) := by
    refine (u.tendsto_approx_grad i).congr (fun k => ?_)
    rw [Wiener.translation_approx_gradient_sub_coord_eq_indicator,
      MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
  let valueError : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (fun x => u.approx k x - value x) p.q volume
  let gradError (i : Fin n) : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - grad i x)
      p.q volume
  have hvalueError_tendsto : Tendsto valueError atTop (nhds 0) := by
    simpa only [valueError] using hvalue_error_tendsto
  have hgradError_tendsto (i : Fin n) : Tendsto (gradError i) atTop (nhds 0) := by
    simpa only [gradError] using hgrad_error_tendsto i
  let gradNorm (i : Fin n) : ℝ≥0∞ :=
    eLpNorm (fun x => u.toW1pFunction.grad x i) p.q (volume.restrict U)
  have hgrad_norm_eq (i : Fin n) : eLpNorm (grad i) p.q volume = gradNorm i := by
    change eLpNorm
      (Set.indicator U (fun x => u.toW1pFunction.grad x i)) p.q volume = gradNorm i
    rw [MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
  have hderiv_bound (k : ℕ) (i : Fin n) :
      eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume ≤
        gradNorm i + gradError i k := by
    have hadd := eLpNorm_add_le
      (f := (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) - grad i)
      (g := grad i) (μ := volume) hpq
    have hfun : (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        ((fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) - grad i + grad i) := by
      funext x
      change (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
        ((fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - grad i x) + grad i x
      exact (sub_add_cancel _ _).symm
    calc
      eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume =
          eLpNorm ((fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) - grad i +
            grad i) p.q volume := by
              exact congrArg (fun f : PParabolic.Space n → ℝ => eLpNorm f p.q volume) hfun
      _ ≤ eLpNorm
          ((fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) - grad i) p.q volume +
          eLpNorm (grad i) p.q volume := hadd
      _ = gradNorm i + gradError i k := by
        have herr : eLpNorm
            ((fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) - grad i) p.q volume =
            gradError i k := rfl
        rw [herr, hgrad_norm_eq i, add_comm]
  let coefficient : ℝ≥0∞ := ENNReal.ofReal (PParabolic.spatialLength h)
  let upper (k : ℕ) : ℝ≥0∞ :=
    2 * valueError k + coefficient * ∑ i : Fin n, (gradNorm i + gradError i k)
  have hupper_bound (k : ℕ) :
      eLpNorm (fun x => value (x + h) - value x) p.q volume ≤ upper k := by
    let approxIncrement : PParabolic.Space n → ℝ :=
      fun x => u.approx k (x + h) - u.approx k x
    calc
      eLpNorm (fun x => value (x + h) - value x) p.q volume ≤
          eLpNorm approxIncrement p.q volume + 2 * valueError k :=
        Wiener.eLpNorm_increment_le_add_error hpq (happ_mem k).aestronglyMeasurable
          hvalue_mem.aestronglyMeasurable h
      _ ≤ coefficient *
          ∑ i : Fin n, (gradNorm i + gradError i k) + 2 * valueError k := by
        have hsmooth := PParabolic.FunctionSpaces.Internal.smooth_value_translation_bound p (u.approx k)
          (u.approx_smooth k) h
        have happrox : eLpNorm approxIncrement p.q volume ≤
            coefficient * ∑ i : Fin n, (gradNorm i + gradError i k) := by
          calc
            eLpNorm approxIncrement p.q volume ≤
                coefficient * ∑ i : Fin n,
                  eLpNorm (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume := by
              simpa [approxIncrement, coefficient] using hsmooth
            _ ≤ coefficient * ∑ i : Fin n, (gradNorm i + gradError i k) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i hi => hderiv_bound k i) bot_le
        calc
          eLpNorm approxIncrement p.q volume + 2 * valueError k =
              2 * valueError k + eLpNorm approxIncrement p.q volume := add_comm _ _
          _ ≤ 2 * valueError k +
              coefficient * ∑ i : Fin n, (gradNorm i + gradError i k) :=
            add_le_add_right happrox (2 * valueError k)
          _ = coefficient * ∑ i : Fin n, (gradNorm i + gradError i k) +
              2 * valueError k := add_comm _ _
      _ = upper k := by
        simp only [upper]
        rw [add_comm (coefficient * _) (2 * valueError k)]
  have hsum_tendsto :
      Tendsto (fun k => ∑ i : Fin n, (gradNorm i + gradError i k))
        atTop (nhds (∑ i : Fin n, gradNorm i)) := by
    apply tendsto_finsetSum (Finset.univ : Finset (Fin n))
    intro i hi
    simpa only [add_zero] using (tendsto_const_nhds.add (hgradError_tendsto i))
  have hscaled_tendsto :
      Tendsto (fun k => coefficient *
        ∑ i : Fin n, (gradNorm i + gradError i k)) atTop
        (nhds (coefficient * ∑ i : Fin n, gradNorm i)) := by
    exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      hsum_tendsto
  have hvalue_scaled_tendsto : Tendsto (fun k => 2 * valueError k) atTop (nhds 0) := by
    change Tendsto ((fun x : ℝ≥0∞ => 2 * x) ∘ valueError) atTop (nhds 0)
    simpa only [mul_zero] using
      ((ENNReal.continuous_const_mul (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).tendsto
        (0 : ℝ≥0∞)).comp hvalueError_tendsto
  have hupper_tendsto : Tendsto upper atTop
      (nhds (coefficient * ∑ i : Fin n, gradNorm i)) := by
    simpa only [upper, zero_add] using hvalue_scaled_tendsto.add hscaled_tendsto
  by_contra hnot
  have hlt : coefficient * ∑ i : Fin n, gradNorm i <
      eLpNorm (fun x => value (x + h) - value x) p.q volume := lt_of_not_ge hnot
  have hev := hupper_tendsto.eventually_lt_const hlt
  obtain ⟨k, hk⟩ := hev.exists
  exact (not_lt_of_ge (hupper_bound k)) hk


end Wiener
end

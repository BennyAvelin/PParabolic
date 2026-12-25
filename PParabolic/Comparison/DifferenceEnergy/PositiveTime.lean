/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.MeasureAndDensity
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Weak.Basic.Adapters
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Smooth nonnegative scalar positive-part approximants with linear domination. -/
@[expose] def _root_.PParabolic.Comparison.Internal.smoothPositiveValue (k : ℕ) (s : ℝ) : ℝ :=
  s*Real.smoothTransition (((k:ℝ)+1)*s)

private lemma smoothPositiveValue_nonneg (k : ℕ) (s : ℝ) : 0 ≤ PParabolic.Comparison.Internal.smoothPositiveValue k s := by
  by_cases hs : 0 ≤ s
  · exact mul_nonneg hs (Real.smoothTransition.nonneg _)
  · rw [PParabolic.Comparison.Internal.smoothPositiveValue,Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hs)),mul_zero]

private lemma norm_smoothPositiveValue_le (k : ℕ) (s : ℝ) : ‖PParabolic.Comparison.Internal.smoothPositiveValue k s‖ ≤ ‖s‖ := by
  rw [PParabolic.Comparison.Internal.smoothPositiveValue,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg s)).trans_eq (mul_one _)

private lemma tendsto_smoothPositiveValue (s : ℝ) :
    Tendsto (fun k => PParabolic.Comparison.Internal.smoothPositiveValue k s) atTop (𝓝 (max s 0)) := by
  by_cases hs : 0 < s
  · have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)*s) atTop atTop := by
      have hn : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa only [Nat.cast_add,Nat.cast_one] using hn.atTop_mul_const hs
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
    rw [PParabolic.Comparison.Internal.smoothPositiveValue,Real.smoothTransition.one_of_one_le hk,mul_one,max_eq_left hs.le]
  · have hs0 : s ≤ 0 := le_of_not_gt hs
    apply tendsto_const_nhds.congr
    intro k
    rw [PParabolic.Comparison.Internal.smoothPositiveValue,Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs0),mul_zero,max_eq_right hs0]

/-- Genuine nonnegative time data admit nonnegative smooth compact interior approximants. -/
theorem _root_.PParabolic.Comparison.Internal.exists_nonneg_scalar_smooth_sequence (p : PParabolic.Exponent) (b T : ℝ) (hbt : b < T)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ f t) :
    ∃ a : ℕ → ℝ → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ Ioo b T ∧ ∀ t, 0 ≤ a k t) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => a k t.val-f t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  classical
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let S : Set (Lp ℝ p.q ν) := {z | ∃ a : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧ tsupport a ⊆ Ioo b T ∧
      (∀ t, 0 ≤ a t) ∧ (z : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) =ᵐ[ν] (fun t => a t.val)}
  have hex (k : ℕ) := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_scalar_smooth_approximation b T hbt
    p.q p.q_lt_top.ne f hf (1/((k:ℝ)+1)) (by positivity)
  choose g hgd hgc hgs hge using hex
  have hgm (k : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val) p.q ν :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
      (((hgd k).continuous.memLp_of_hasCompactSupport (hgc k)).restrict (Ioo b T))
  have hpm (k : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => max (g k t.val) 0) p.q ν := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,sub_zero,neg_zero,max_self] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart (hgm k) 0
  let P := fun k => (hpm k).toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => max (g k t.val) 0)
  have hlim : Tendsto (fun k => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-f t) p.q ν) atTop (𝓝 0) := by
    have he : Tendsto (fun k : ℕ => ENNReal.ofReal (1/((k:ℝ)+1))) atTop (𝓝 0) :=
      by simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => zero_le) (fun k => (hge k).le)
  have hPlim : Tendsto P atTop (𝓝 (hf.toLp f)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hpm f hf).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro k
    apply eLpNorm_mono_ae ((hpm k).sub hf).aestronglyMeasurable
    filter_upwards [hf0] with t ht
    have he := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_sub_le 0 (g k t.val) (f t)
    simpa only [Real.norm_eq_abs,PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,sub_zero,neg_zero,
      max_self,max_eq_left ht,Pi.sub_apply] using he
  have hPS (k : ℕ) : P k ∈ closure S := by
    let a : ℕ → ℝ → ℝ := fun j t => PParabolic.Comparison.Internal.smoothPositiveValue j (g k t)
    have had (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a j) :=
      (hgd k).mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hgd k)))
    have has (j : ℕ) : tsupport (a j) ⊆ tsupport (g k) :=
      tsupport_comp_subset (show PParabolic.Comparison.Internal.smoothPositiveValue j 0 = 0 by simp [PParabolic.Comparison.Internal.smoothPositiveValue]) (g k)
    have hac (j : ℕ) : HasCompactSupport (a j) :=
      (hgc k).mono' (fun t ht => has j (subset_tsupport _ ht))
    have ham (j : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => a j t.val) p.q ν :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
        ((had j).continuous.memLp_of_hasCompactSupport (hac j) |>.restrict (Ioo b T))
    have ht : Tendsto (fun j => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => a j t.val-max (g k t.val) 0) p.q ν) atTop (𝓝 0) := by
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        p.q_ne_zero p.q_lt_top.ne (fun j => (ham j).aestronglyMeasurable) (hpm k) (hgm k)
      · intro j
        exact Eventually.of_forall fun t => Wiener.norm_smoothPositiveValue_le j (g k t.val)
      · exact Eventually.of_forall fun t => Wiener.tendsto_smoothPositiveValue (g k t.val)
    have htlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ ham _ (hpm k)).mpr ht
    apply mem_closure_of_tendsto htlp
    exact Eventually.of_forall fun j =>
      ⟨a j,had j,hac j,(has j).trans (hgs k),fun t => Wiener.smoothPositiveValue_nonneg j (g k t),
        (ham j).coeFn_toLp⟩
  have hF : hf.toLp f ∈ closure S := isClosed_closure.mem_of_tendsto hPlim
    (Eventually.of_forall hPS)
  obtain ⟨z,hz,hzt⟩ := mem_closure_iff_seq_limit.mp hF
  choose a had hac has ha0 hae using hz
  refine ⟨a,fun k => ⟨had k,hac k,has k,ha0 k⟩,?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' z (hf.toLp f)).mp hzt
  apply ht.congr
  intro k
  exact eLpNorm_congr_ae ((hae k).sub hf.coeFn_toLp)
end Wiener

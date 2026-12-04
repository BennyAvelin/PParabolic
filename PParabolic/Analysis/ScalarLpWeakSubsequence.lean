/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.LpDuality.Representation
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.Normed.Module.WeakDual
namespace Wiener
end Wiener
namespace Wiener.ScalarLp
end Wiener.ScalarLp


/-! Weak subsequences in the original finite-measure scalar Lp, for every p > 1.
One subsequence and one Lp limit are obtained before quantifying over dual tests.
The separability assumption concerns the measure, not the entire strong dual. -/

public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Wiener.ScalarLp

private instance dual_q_ne_top (r : PParabolic.Exponent) : Fact (r.dual.q ≠ ∞) :=
  ⟨r.dual.q_lt_top.ne⟩

private instance holder_conjugate (r : PParabolic.Exponent) :
    ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate

private theorem scalar_pairing_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f g‖ ≤ ‖f‖ * ‖g‖ := by
  let H := (ContinuousLinearMap.mul ℝ ℝ).holderL μ p q 1
  have hH : ‖H‖ ≤ 1 := by
    dsimp [H]
    calc
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ := ContinuousLinearMap.norm_holderL_le _
      _ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hEval : ‖H f g‖ ≤ ‖f‖ * ‖g‖ := by
    calc
      ‖H f g‖ ≤ ‖H f‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H‖ * ‖f‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H f) (norm_nonneg _)
      _ ≤ (1 * ‖f‖) * ‖g‖ := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right hH (norm_nonneg _)
        · exact norm_nonneg _
      _ = ‖f‖ * ‖g‖ := by ring
  change ‖(MeasureTheory.L1.integralCLM' ℝ) (H f g)‖ ≤ ‖f‖ * ‖g‖
  calc
    _ ≤ ‖MeasureTheory.L1.integralCLM' ℝ‖ * ‖H f g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖H f g‖ :=
      mul_le_mul_of_nonneg_right
        (by simpa only [MeasureTheory.L1.integralCLM] using
          MeasureTheory.L1.norm_Integral_le_one)
        (norm_nonneg _)
    _ ≤ 1 * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hEval (by norm_num)
    _ = _ := by ring

private theorem scalar_pairing_functional_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (f : Lp ℝ p μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro g
  exact (scalar_pairing_bound f g).trans_eq (by ring)

/-- A bounded sequence in a finite-measure, separable scalar `Lp` space has one
strictly increasing subsequence converging against every continuous linear
functional to an actual member of that same `Lp` space. -/
theorem _root_.PParabolic.Analysis.Internal.ScalarLp.exists_weak_subsequence {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [IsSeparable μ]
    (r : PParabolic.Exponent)
    (u : ℕ → Lp ℝ r.q μ)
    (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : Lp ℝ r.q μ, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
        ∀ L : Lp ℝ r.q μ →L[ℝ] ℝ,
          Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v)) := by
  classical
  obtain ⟨C, hC⟩ := hbound
  let pair : Lp ℝ r.q μ →L[ℝ]
      Lp ℝ r.dual.q μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ r.q r.dual.q
  have hdualBound (k : ℕ) : ‖pair (u k)‖ ≤ C := by
    calc
      ‖pair (u k)‖ ≤ ‖u k‖ := Wiener.ScalarLp.scalar_pairing_functional_bound (u k)
      _ ≤ C := hC k
  let ψ : ℕ → WeakDual ℝ (Lp ℝ r.dual.q μ) :=
    fun k => StrongDual.toWeakDual (pair (u k))
  let ball : Set (WeakDual ℝ (Lp ℝ r.dual.q μ)) :=
    (WeakDual.toStrongDual) ⁻¹' Metric.closedBall
      (0 : StrongDual ℝ (Lp ℝ r.dual.q μ)) C
  have hψball : ∀ k, ψ k ∈ ball := by
    intro k
    change dist (WeakDual.toStrongDual (ψ k)) 0 ≤ C
    rw [show WeakDual.toStrongDual (ψ k) = pair (u k) from rfl,
      dist_eq_norm, sub_zero]
    exact hdualBound k
  obtain ⟨z, _hzball, σ, hσ, hzlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ
      (Lp ℝ r.dual.q μ) 0 C) hψball
  let s := r.dual
  have hdouble : s.dual.q = r.q := congrArg PParabolic.Exponent.q r.dual_dual
  let T : Lp ℝ s.q μ →L[ℝ] ℝ := WeakDual.toStrongDual z
  obtain ⟨w, hw, _hwNorm⟩ := PParabolic.Analysis.Internal.LpDuality.exists_integral_representation s T
  have hwMem : MemLp (w : α → ℝ) r.q μ := by
    rw [← hdouble]
    exact Lp.memLp w
  let v : Lp ℝ r.q μ := hwMem.toLp w
  have hvw : (v : α → ℝ) =ᵐ[μ] (w : α → ℝ) := MemLp.coeFn_toLp hwMem
  have hzrep (h : Lp ℝ s.q μ) : T h = ∫ x, v x * h x ∂μ := by
    calc
      T h = ∫ x, w x * h x ∂μ := hw h
      _ = ∫ x, v x * h x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hvw] with x hx
        rw [hx]
  have hEval (h : Lp ℝ s.q μ) :
      Tendsto (fun k => pair (u (σ k)) h) atTop (𝓝 (T h)) := by
    have hev : Tendsto (fun k => ψ (σ k) h) atTop (𝓝 (z h)) :=
      ((WeakDual.eval_continuous h).tendsto z).comp hzlim
    simpa only [ψ, T, StrongDual.toWeakDual_apply, WeakDual.toStrongDual_apply] using hev
  refine ⟨v, σ, hσ, ?_⟩
  intro L
  obtain ⟨g, hL, _hLNorm⟩ := PParabolic.Analysis.Internal.LpDuality.exists_integral_representation r L
  have hpair := hEval g
  have hLpair (k : ℕ) : L (u (σ k)) = pair (u (σ k)) g := by
    calc
      L (u (σ k)) = ∫ x, g x * u (σ k) x ∂μ := hL (u (σ k))
      _ = ∫ x, u (σ k) x * g x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = pair (u (σ k)) g := by
        symm
        exact ContinuousLinearMap.lpPairing_eq_integral
          (p := r.q) (q := r.dual.q) (ContinuousLinearMap.mul ℝ ℝ) (u (σ k)) g
  have hlimit : T g = L v := by
    calc
      T g = ∫ x, v x * g x ∂μ := hzrep g
      _ = ∫ x, g x * v x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = L v := (hL v).symm
  have hLseq : Tendsto (fun k => L (u (σ k))) atTop (𝓝 (T g)) :=
    hpair.congr (fun k => (hLpair k).symm)
  simpa only [hlimit] using hLseq

end Wiener.ScalarLp

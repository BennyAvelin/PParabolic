/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- A genuine positive regularization makes every real source power strongly
measurable, even when the power is negative. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {v : α → ℝ} (hv : AEStronglyMeasurable v μ)
    (hvn : ∀ᵐ y ∂μ, 0 ≤ v y) {eps : ℝ} (heps : 0 < eps) (r : ℝ) :
    AEStronglyMeasurable (fun y => (v y+eps)^r) μ := by
  have hpos (s : ℝ) : 0 < max eps s := lt_of_lt_of_le heps (le_max_left _ _)
  have hc : Continuous (fun s : ℝ => (max eps s)^r) :=
    (continuous_const.max continuous_id).rpow_const (fun s => Or.inl (hpos s).ne')
  apply (hc.comp_aestronglyMeasurable (hv.add_const eps)).congr
  filter_upwards [hvn] with y hy
  rw [max_eq_right (by linarith : eps ≤ v y+eps)]

/-- For each positive regularization the actual weighted principal density is
absolutely integrable from raw energy; its finiteness is never an assumption.
No finite spatial measure or state-height bound is needed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_shifted_weighted_gradient {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent)
    {v phi a : α → ℝ} {g : α → E} (hv : AEStronglyMeasurable v μ)
    (hg : MemLp g p.q μ) (hvn : ∀ᵐ y ∂μ, 0 ≤ v y)
    (hphi : AEStronglyMeasurable phi μ)
    (hphi01 : ∀ᵐ y ∂μ, 0 ≤ phi y ∧ phi y ≤ 1)
    (ha : AEStronglyMeasurable a μ) {K : ℝ} (haK : ∀ᵐ y ∂μ, ‖a y‖ ≤ K)
    {beta eps : ℝ} (hbeta : beta ≤ 1) (heps : 0 < eps) :
    Integrable (fun y => a y*((v y+eps)^(beta-1)*‖g y‖^p.val*(phi y)^p.val)) μ := by
  have hi : Integrable (fun y => ‖g y‖^p.val) μ := by
    simpa only [p.q_toReal] using hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hpow := PParabolic.Regularity.Internal.Necessity.aestronglyMeasurable_shifted_power μ hv hvn heps (beta-1)
  have hpowb : ∀ᵐ y ∂μ, ‖(v y+eps)^(beta-1)‖ ≤ eps^(beta-1) := by
    filter_upwards [hvn] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v y+eps) _)]
    exact Real.rpow_le_rpow_of_nonpos heps (by linarith) (by linarith)
  have hpm := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hphi
  have hpb : ∀ᵐ y ∂μ, ‖(phi y)^p.val‖ ≤ 1 := by
    filter_upwards [hphi01] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact Real.rpow_le_one hy.1 hy.2 p.pos.le
  exact ((hi.bdd_mul hpow hpowb).mul_bdd hpm hpb).bdd_mul ha haK
end Wiener.Necessity

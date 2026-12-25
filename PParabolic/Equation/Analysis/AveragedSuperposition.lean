/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Uses Mathlib measure and Bochner integration APIs (Apache-2.0). -/
module

public import PParabolic.Equation.Evolution.FrozenReactionAverage
public import PParabolic.Analysis.CompactStateSuperposition
public import PParabolic.Analysis.UniformBoundInterpolation
public import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic
namespace Wiener
end Wiener

namespace Wiener
end Wiener


/-! Bounded Carathéodory superposition for uniform time-cell averages. -/

@[expose] public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener

/-- Finite-valued measurable states have small tails on a finite measure. -/
theorem _root_.PParabolic.Equation.Internal.exists_measure_norm_gt_lt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {z : X → ℝ} (hz : AEStronglyMeasurable z μ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ μ.real {x | R < ‖z x‖} < η := by
  let s (n : ℕ) := {x | (n : ℝ) < ‖z x‖}
  have hs (n : ℕ) : NullMeasurableSet (s n) μ :=
    nullMeasurableSet_lt aemeasurable_const hz.norm.aemeasurable
  have hm : Antitone s := by
    intro n m hnm x hx
    change (n : ℝ) < ‖z x‖
    exact lt_of_le_of_lt (Nat.cast_le.mpr hnm) hx
  have hempty : (⋂ n, s n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z x‖
    exact (not_lt_of_ge hn.le) (mem_iInter.mp hx n)
  have ht := tendsto_measure_iInter_atTop hs hm ⟨0, measure_ne_top μ _⟩
  rw [hempty, measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hη)).exists
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  exact (measureReal_mono (fun x hx => lt_trans (by linarith : (n : ℝ) < n + 1) hx)).trans_lt hn

/-- Uniform tightness is a consequence of convergence in measure, with no Lr
bound on the states. The zero-measure case requires no separate premise. -/
theorem _root_.PParabolic.Equation.Internal.eventually_measure_norm_gt_lt_of_tendstoInMeasure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {zj : ℕ → X → ℝ} {z : X → ℝ} (hz : AEStronglyMeasurable z μ)
    (hconv : TendstoInMeasure μ zj atTop z) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, μ.real {x | R < ‖zj j x‖} < η := by
  obtain ⟨R, hR, htail⟩ := PParabolic.Equation.Internal.exists_measure_norm_gt_lt μ hz (half_pos hη)
  have hd := (tendstoInMeasure_iff_measureReal_norm.mp hconv) 1 zero_lt_one
  refine ⟨R + 1, by linarith only [hR], ?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos hη))] with j hj
  have hsub : {x | R + 1 < ‖zj j x‖} ⊆
      {x | R < ‖z x‖} ∪ {x | 1 ≤ ‖zj j x - z x‖} := by
    intro x hx
    change R + 1 < ‖zj j x‖ at hx
    by_cases h : R < ‖z x‖
    · exact Or.inl h
    · apply Or.inr
      change 1 ≤ ‖zj j x - z x‖
      have ht := norm_sub_le (zj j x - z x) (-z x)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
      linarith only [hx, not_lt.mp h, ht]
  exact (measureReal_mono (μ := μ) hsub).trans_lt ((measureReal_union_le (μ := μ) _ _).trans_lt
    (by linarith only [htail, hj]))

open Wiener.Evolution

private theorem ae_frozen_average_eq_evaluation
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T R : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (w : Y × PParabolic.FunctionSpaces.Evolution.Time b T → Icc (-R) R)
    {F : Y × PParabolic.FunctionSpaces.Evolution.Time b T → C(Icc (-R) R, ℝ)}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hchar : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∀ r : Icc (-R) R, F x r = f x.1 x.2 r) :
    ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN f (fun x => (w x : ℝ)) x =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun s => F (x.1, s)) x.2) (w x) := by
  have hsections := ae_ae_of_ae_prod hchar
  filter_upwards [quasiMeasurePreserving_fst.ae hsections,
    quasiMeasurePreserving_fst.ae hF.prod_right_ae] with x hx hix
  change _ = ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ • ∫ s, F (x.1, s) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).succ)) (w x)
  have hcell : Integrable (fun s => F (x.1, s)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).succ)) := hix.integrableOn
  rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply hcell]
  simp only [smul_eq_mul]
  unfold PParabolic.Equation.Internal.Evolution.frozenTimeAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [hx.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
  exact (hs (w x)).symm

private theorem ae_frozen_error_le
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M R : ℝ) (hR : 0 < R)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    {F : Y × PParabolic.FunctionSpaces.Evolution.Time b T → C(Icc (-R) R, ℝ)}
    (hF : Integrable F (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hchar : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∀ r : Icc (-R) R, F x r = f x.1 x.2 r) :
    ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN f z x - f x.1 x.2 (z x)‖ ≤
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun s => F (x.1, s)) x.2 - F x‖ +
        {x | R < ‖z x‖}.indicator (fun _ => 2 * |M|) x := by
  let w (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) : Icc (-R) R :=
    projIcc (-R) R (by linarith only [hR]) (z x)
  have heval := ae_frozen_average_eq_evaluation μ hbt hN f w hF hchar
  filter_upwards [heval, hchar, PParabolic.Equation.Internal.Evolution.ae_norm_frozenTimeAverage_le μ hbt hN f M hm hg z, hg]
    with x hx hcx hbx hgx
  by_cases hz : R < ‖z x‖
  · rw [indicator_of_mem (show x ∈ {x | R < ‖z x‖} from hz)]
    have hval : ‖f x.1 x.2 (z x)‖ ≤ |M| := (hgx.2 _).trans (le_abs_self M)
    exact (norm_sub_le _ _).trans ((add_le_add hbx hval).trans
      (by linarith only [norm_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun s => F (x.1, s)) x.2 - F x)]))
  · rw [indicator_of_notMem (show x ∉ {x | R < ‖z x‖} from hz), add_zero]
    have hmem : z x ∈ Icc (-R) R := abs_le.mp (not_lt.mp hz)
    have hw : (w x : ℝ) = z x :=
      congrArg Subtype.val (projIcc_of_mem (by linarith only [hR]) hmem)
    have hx' : PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN f z x =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun s => F (x.1, s)) x.2) (w x) := by
      simpa only [PParabolic.Equation.Internal.Evolution.frozenTimeAverage, hw] using hx
    rw [hx', ← hw, ← hcx (w x)]
    exact (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (fun s => F (x.1, s)) x.2 - F x).norm_coe_le_norm (w x)

private theorem tendsto_integral_norm_superposition_sub
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hg : ∀ᵐ x ∂μ, Continuous (f x) ∧ ∀ r, |f x r| ≤ M)
    {zj : ℕ → X → ℝ} {z : X → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) μ)
    (hzm : AEStronglyMeasurable z μ) (hz : TendstoInMeasure μ zj atTop z) :
    Tendsto (fun j => ∫ x, ‖f x (zj j x) - f x (z x)‖ ∂μ) atTop (𝓝 0) := by
  have ht := PParabolic.Analysis.Internal.tendsto_eLpNorm_superposition hm (hg.mono fun _ hx => hx.1)
    (hg.mono fun _ hx => hx.2) hzj hzm hz (q := 1) le_rfl
  simp only [ENNReal.ofReal_one] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have heq (j : ℕ) : (eLpNorm (fun x => f x (zj j x) - f x (z x)) 1 μ).toReal =
      ∫ x, ‖f x (zj j x) - f x (z x)‖ ∂μ := by
    have hm' := (PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hm
      (hg.mono fun _ hx => hx.1) (hzj j)).sub
      (PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hm (hg.mono fun _ hx => hx.1) hzm)
    rw [eLpNorm_one_eq_lintegral_eNorm (show AEStronglyMeasurable
      (fun x => f x (zj j x) - f x (z x)) μ from hm')]
    exact (integral_norm_eq_lintegral_enorm hm').symm
  simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using ht'

/-- For finite `μ` and `b < T`, assuming `hm` gives measurable Carathéodory
sections, `hg` gives almost-everywhere continuity and the uniform bound, and
`hzj`, `hzm`, and `hz` give measurable states converging in measure, the
time-cell averages converge in L1 on the `j+1` uniform cells. -/
private theorem tendsto_integral_norm_frozenTimeAverage_sub
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {zj : ℕ → Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) zj atTop z) :
    Tendsto (fun j => ∫ x,
      ‖PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) f (zj j) x - f x.1 x.2 (z x)‖
        ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let ν := μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let c (j : ℕ) (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) := f x.1 x.2 (zj j x)
  let d (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) := f x.1 x.2 (z x)
  let a (j : ℕ) := PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) f (zj j)
  have hiA (j : ℕ) : Integrable (a j) ν :=
    (PParabolic.Equation.Internal.Evolution.memLp_frozenTimeAverage μ hbt (Nat.succ_pos j) f M hm hg (hzj j) 1).integrable le_rfl
  have hiC (j : ℕ) : Integrable (c j) ν :=
    (PParabolic.Analysis.Internal.memLp_superposition hm (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2)
      (hzj j) 1).integrable le_rfl
  have hiD : Integrable d ν :=
    (PParabolic.Analysis.Internal.memLp_superposition hm (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2)
      hzm 1).integrable le_rfl
  have hfirst := tendsto_integral_norm_superposition_sub ν
    (fun x r => f x.1 x.2 r) M hm hg hzj hzm hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hη : 0 < ε / (6 * (|M| + 1)) := by positivity
  obtain ⟨R, hR, htail⟩ := PParabolic.Equation.Internal.eventually_measure_norm_gt_lt_of_tendstoInMeasure ν hzm hz hη
  obtain ⟨F, hFm, hchar, hFLp⟩ := PParabolic.Analysis.Internal.exists_compact_state_lift ν
    (fun x r => f x.1 x.2 r) M R hR hm hg
  have hFi : Integrable F ν := (hFLp 1).integrable le_rfl
  let A (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt (Nat.succ_pos j) F
  have hiAF (j : ℕ) : Integrable (fun x => A j x - F x) ν :=
    (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.integrable_averageProduct μ hbt (Nat.succ_pos j) hFi).sub hFi
  have hlimA := PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_integral_norm_averageProduct_sub μ hbt hFi
  filter_upwards [htail, hlimA.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    hfirst.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with j hjtail hjA hjC
  let s := {x | R < ‖zj j x‖}
  have hs : NullMeasurableSet s ν :=
    nullMeasurableSet_lt aemeasurable_const (hzj j).norm.aemeasurable
  have hiS : Integrable (s.indicator (fun _ => 2 * |M|)) ν :=
    (integrable_const _).indicator₀ hs
  have herror : (∫ x, ‖a j x - c j x‖ ∂ν) ≤
      (∫ x, ‖A j x - F x‖ ∂ν) + ν.real s * (2 * |M|) := by
    calc
      _ ≤ ∫ x, (‖A j x - F x‖ + s.indicator (fun _ => 2 * |M|) x) ∂ν :=
        integral_mono_ae ((hiA j).sub (hiC j)).norm ((hiAF j).norm.add hiS)
          (ae_frozen_error_le μ hbt (Nat.succ_pos j) f M R hR hm hg (zj j) hFi
            (hchar.mono fun _ hx => hx.1))
      _ = _ := by rw [integral_add (hiAF j).norm hiS, integral_indicator₀ hs,
        setIntegral_const, smul_eq_mul]
  have hscaled : ν.real s * (2 * |M|) ≤ ε / 3 := by
    calc
      _ ≤ (ε / (6 * (|M| + 1))) * (2 * (|M| + 1)) :=
        mul_le_mul hjtail.le (by linarith only [abs_nonneg M]) (by positivity) hη.le
      _ = ε / 3 := by field_simp; ring
  have htotal : (∫ x, ‖a j x - d x‖ ∂ν) ≤
      (∫ x, ‖a j x - c j x‖ ∂ν) + ∫ x, ‖c j x - d x‖ ∂ν := by
    calc
      _ ≤ ∫ x, (‖a j x - c j x‖ + ‖c j x - d x‖) ∂ν :=
        integral_mono ((hiA j).sub hiD).norm
          (((hiA j).sub (hiC j)).norm.add ((hiC j).sub hiD).norm)
          (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ = _ := integral_add ((hiA j).sub (hiC j)).norm ((hiC j).sub hiD).norm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  change (∫ x, ‖a j x - d x‖ ∂ν) < ε
  change (∫ x, ‖A j x - F x‖ ∂ν) < ε / 3 at hjA
  change (∫ x, ‖c j x - d x‖ ∂ν) < ε / 3 at hjC
  linarith only [htotal, herror, hscaled, hjA, hjC]

/-- Assuming `hm` gives measurable sections, `hg` gives almost-everywhere
continuity and a uniform bound, `hzj`, `hzm`, and `hz` give measurable states
converging in measure, and `hq` gives `1 ≤ q`, the time-cell averages converge
in every finite real `L^q`, even for unbounded states. -/
theorem _root_.PParabolic.Equation.Internal.tendsto_eLpNorm_frozenTimeAverage_sub
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {zj : ℕ → Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hzm : AEStronglyMeasurable z (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hz : TendstoInMeasure (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) zj atTop z)
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm (fun x =>
      PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) f (zj j) x - f x.1 x.2 (z x))
        (ENNReal.ofReal q) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) atTop (𝓝 0) := by
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound hq
    (fun j => ((PParabolic.Equation.Internal.Evolution.memLp_frozenTimeAverage μ hbt (Nat.succ_pos j) f M hm hg (hzj j) 1).integrable le_rfl).sub
      ((PParabolic.Analysis.Internal.memLp_superposition hm (hg.mono fun _ hx => hx.1) (hg.mono fun _ hx => hx.2) hzm 1).integrable le_rfl))
    (K := 2 * |M|) ?_ (Wiener.tendsto_integral_norm_frozenTimeAverage_sub μ hbt f M hm hg hzj hzm hz)
  intro j
  filter_upwards [PParabolic.Equation.Internal.Evolution.ae_norm_frozenTimeAverage_le μ hbt (Nat.succ_pos j) f M hm hg (zj j), hg]
    with x hx hfx
  have hval : ‖f x.1 x.2 (z x)‖ ≤ |M| := (hfx.2 (z x)).trans (le_abs_self M)
  exact (norm_sub_le _ _).trans ((add_le_add hx hval).trans_eq (two_mul |M|).symm)

end Wiener
end

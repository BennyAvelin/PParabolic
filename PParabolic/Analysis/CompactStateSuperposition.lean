/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
namespace Wiener
end Wiener


/-! Continuous-function-valued lifting on a compact scalar interval.

Countably many dense state evaluations determine the Borel structure of the separable Banach
space of continuous functions. Continuity is required only almost everywhere.
The lift is existential and agrees with the given field simultaneously at
all states on one full-measure set.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Wiener

private theorem aestronglyMeasurable_of_evaluations
    {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [MetricSpace K] [CompactSpace K] [SecondCountableTopology K]
    [Nonempty K] (F : X → C(K, ℝ))
    (hF : ∀ r : K, AEStronglyMeasurable (fun x => F x r) μ) :
    AEStronglyMeasurable F μ := by
  borelize C(K, ℝ)
  let d : ℕ → K := denseSeq K
  let E : C(K, ℝ) → ℕ → ℝ := fun g n => g (d n)
  have hE : Continuous E := by
    apply continuous_pi
    intro n
    exact continuous_eval_const (d n)
  have hEinj : Function.Injective E := by
    intro g h heq
    apply DFunLike.coe_injective
    exact (denseRange_denseSeq K).equalizer g.continuous h.continuous heq
  have heval : AEMeasurable (E ∘ F) μ := by
    apply aemeasurable_pi_lambda
    intro n
    exact (hF (d n)).aemeasurable
  exact (hE.measurableEmbedding hEinj |>.aemeasurable_comp_iff.mp heval).aestronglyMeasurable

/-- An AE Carathéodory field with a real uniform bound has a strongly
measurable lift to the actual sup-norm space on `[-R,R]`. Equality holds at
all states simultaneously. The same lift belongs to every `MemLp`, including
zero and infinity, for a finite measure. No sign hypothesis on `M` is needed. -/
theorem _root_.PParabolic.Analysis.Internal.exists_compact_state_lift
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M R : ℝ) (hR : 0 < R)
    (hsections : ∀ r : ℝ, AEStronglyMeasurable (fun x => f x r) μ)
    (hgood : ∀ᵐ x ∂μ, Continuous (f x) ∧ ∀ r : ℝ, |f x r| ≤ M) :
    ∃ F : X → C(Icc (-R) R, ℝ),
      AEStronglyMeasurable F μ ∧
      (∀ᵐ x ∂μ, (∀ r : Icc (-R) R, F x r = f x r) ∧ ‖F x‖ ≤ M) ∧
      ∀ q : ℝ≥0∞, MemLp F q μ := by
  classical
  let : Nonempty (Icc (-R) R) := ⟨⟨0, by constructor <;> linarith only [hR]⟩⟩
  let F : X → C(Icc (-R) R, ℝ) := fun x =>
    if hx : Continuous (f x) then
      ⟨fun r => f x r, hx.comp continuous_subtype_val⟩
    else 0
  have hchar : ∀ᵐ x ∂μ, ∀ r : Icc (-R) R, F x r = f x r := by
    filter_upwards [hgood] with x hx
    intro r
    simp only [F, dif_pos hx.1, ContinuousMap.coe_mk]
  have hmeas : AEStronglyMeasurable F μ := by
    apply Wiener.aestronglyMeasurable_of_evaluations
    intro r
    exact (hsections r).congr (hchar.mono fun x hx => (hx r).symm)
  have hbound : ∀ᵐ x ∂μ, (∀ r : Icc (-R) R, F x r = f x r) ∧ ‖F x‖ ≤ M := by
    filter_upwards [hgood, hchar] with x hx hxc
    refine ⟨hxc, (ContinuousMap.norm_le_of_nonempty (F x)).mpr ?_⟩
    intro r
    rw [hxc r, Real.norm_eq_abs]
    exact hx.2 r
  exact ⟨F, hmeas, hbound, fun _ => MemLp.of_bound hmeas M (hbound.mono fun _ hx => hx.2)⟩

private theorem exists_bounded_simple_approximation
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    (F : X → E) (M : ℝ) (hF : AEStronglyMeasurable F μ)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : SimpleFunc X E, (∀ x, ‖S x‖ ≤ |M|) ∧
      Integrable (fun x => F x - S x) μ ∧ (∫ x, ‖F x - S x‖ ∂μ) < ε := by
  borelize E
  let G := hF.mk F
  have hGm : Measurable G := hF.measurable_mk
  have hGi : Integrable G μ :=
    ((MemLp.of_bound hF M hbound : MemLp F 1 μ).ae_eq hF.ae_eq_mk).integrable le_rfl
  let B : Set E := Metric.closedBall 0 |M|
  have hzero : (0 : E) ∈ B := by
    simpa only [B, Metric.mem_closedBall, dist_self] using abs_nonneg M
  have hmem : ∀ᵐ x ∂μ, G x ∈ closure B := by
    filter_upwards [hbound, hF.ae_eq_mk] with x hx heq
    apply subset_closure
    change dist (G x) 0 ≤ |M|
    rw [dist_zero_right]
    change ‖hF.mk F x‖ ≤ |M|
    rw [← heq]
    exact hx.trans (le_abs_self M)
  let S (n : ℕ) := SimpleFunc.approxOn G hGm B 0 hzero n
  have ht : Filter.Tendsto (fun n => ∫ x, ‖S n x - G x‖ ∂μ)
      Filter.atTop (nhds 0) := by
    have ht' := SimpleFunc.tendsto_approxOn_L1_enorm hGm hzero hmem (by simpa only [sub_zero] using hGi.2)
    have ht'' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht'
    have heqint : (fun n => ∫ x, ‖S n x - G x‖ ∂μ) =
        (fun n => (∫⁻ x, ‖S n x - G x‖ₑ ∂μ).toReal) := by
      funext n
      exact integral_norm_eq_lintegral_enorm
        ((S n).aestronglyMeasurable.sub hGi.aestronglyMeasurable)
    rw [heqint]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht''
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hSn : ∀ x, ‖S n x‖ ≤ |M| := by
    intro x
    have hx := SimpleFunc.approxOn_mem hGm hzero n x
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx
  refine ⟨S n, hSn, ?_, ?_⟩
  · exact (MemLp.of_bound hF M hbound : MemLp F 1 μ).integrable le_rfl |>.sub
      ((MemLp.of_bound (S n).aestronglyMeasurable |M|
        (Filter.Eventually.of_forall hSn) : MemLp (S n) 1 μ).integrable le_rfl)
  · have heqint : (∫ x, ‖F x - S n x‖ ∂μ) = ∫ x, ‖S n x - G x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.ae_eq_mk] with x hx
      change ‖F x - S n x‖ = ‖S n x - hF.mk F x‖
      rw [hx, norm_sub_rev]
    exact heqint.trans_lt hn

/-- Finite simple continuous shapes approximate the actual source field in
integrated sup-state error. Each shape is bounded by `|M|` at every state.
The lift retains simultaneous AE agreement and the original bound `M`.
The displayed supremum is the actual continuous-function norm almost everywhere. -/
theorem _root_.PParabolic.Analysis.Internal.exists_compact_state_simple_approximation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (M R : ℝ) (hR : 0 < R)
    (hsections : ∀ r : ℝ, AEStronglyMeasurable (fun x => f x r) μ)
    (hgood : ∀ᵐ x ∂μ, Continuous (f x) ∧ ∀ r : ℝ, |f x r| ≤ M) :
    ∃ F : X → C(Icc (-R) R, ℝ),
      AEStronglyMeasurable F μ ∧
      (∀ᵐ x ∂μ, (∀ r : Icc (-R) R, F x r = f x r) ∧ ‖F x‖ ≤ M) ∧
      (∀ q : ℝ≥0∞, MemLp F q μ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ S : SimpleFunc X C(Icc (-R) R, ℝ),
        (∀ x, ‖S x‖ ≤ |M|) ∧
        (∀ᵐ x ∂μ, (⨆ r : Icc (-R) R, |f x r - S x r|) = ‖F x - S x‖) ∧
        Integrable (fun x => ⨆ r : Icc (-R) R, |f x r - S x r|) μ ∧
        (∫ x, ⨆ r : Icc (-R) R, |f x r - S x r| ∂μ) < ε := by
  obtain ⟨F, hF, hchar, hLp⟩ := PParabolic.Analysis.Internal.exists_compact_state_lift μ f M R hR hsections hgood
  refine ⟨F, hF, hchar, hLp, ?_⟩
  intro ε hε
  obtain ⟨S, hS, hi, hsmall⟩ := Wiener.exists_bounded_simple_approximation F M hF
    (hchar.mono fun _ hx => hx.2) hε
  have heq : (fun x => ⨆ r : Icc (-R) R, |f x r - S x r|) =ᵐ[μ]
      (fun x => ‖F x - S x‖) := by
    filter_upwards [hchar] with x hx
    rw [ContinuousMap.norm_eq_iSup_norm]
    apply iSup_congr
    intro r
    rw [ContinuousMap.sub_apply, hx.1 r, Real.norm_eq_abs]
  exact ⟨S, hS, heq, hi.norm.congr heq.symm, (integral_congr_ae heq).trans_lt hsmall⟩

end Wiener

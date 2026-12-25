/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Flux.Regularized
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Equation.Operator.Flux.Singular
import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
namespace Wiener
end Wiener


@[expose] public section
open MeasureTheory
open scoped Topology
namespace Wiener

/-- The source shifted flux. -/
noncomputable def _root_.PParabolic.Existence.Internal.shiftedFlux {α : Type*} {n : ℕ} (p : PParabolic.Exponent) (δ : NNReal)
    (a : α → PParabolic.HilbertVec n) (x : α) (z : PParabolic.HilbertVec n) : PParabolic.HilbertVec n :=
  PParabolic.Equation.Internal.regularizedFlux p δ (a x + z) - PParabolic.Equation.Internal.regularizedFlux p δ (a x)

/-- The regularized and unregularized flux are continuous for every parameter. -/
theorem _root_.PParabolic.Existence.Internal.continuous_regularizedFlux {n : ℕ} (p : PParabolic.Exponent) (δ : NNReal) :
    Continuous (PParabolic.Equation.Internal.regularizedFlux (n := n) p δ) := by
  by_cases hδ : δ = 0
  · subst δ
    have he : PParabolic.Equation.Internal.regularizedFlux (n := n) p 0 = PParabolic.Equation.pFlux p := funext (PParabolic.Equation.Internal.regularizedFlux_zero_parameter p)
    rw [he]
    exact PParabolic.Equation.Internal.continuous_pFlux p
  · have hδpos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ)
    have hbase : Continuous (fun z : PParabolic.HilbertVec n => (δ : ℝ) ^ 2 + ‖z‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    have hp : ∀ z : PParabolic.HilbertVec n, 0 < (δ : ℝ) ^ 2 + ‖z‖ ^ 2 := by
      intro z
      nlinarith [sq_pos_of_pos hδpos, sq_nonneg ‖z‖]
    have he : PParabolic.Equation.Internal.regularizedFlux (n := n) p δ = fun z =>
        ((δ : ℝ) ^ 2 + ‖z‖ ^ 2) ^ ((p.val - 2) / 2) • z :=
      funext (PParabolic.Equation.Internal.regularizedFlux_of_pos p (pos_iff_ne_zero.mpr hδ))
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro z
    have hr : ContinuousAt (fun w : PParabolic.HilbertVec n =>
        ((δ : ℝ) ^ 2 + ‖w‖ ^ 2) ^ ((p.val - 2) / 2)) z :=
      (hbase.continuousAt (x := z)).rpow_const (Or.inl (ne_of_gt (hp z)))
    exact hr.smul continuousAt_id

/-- The source shifted flux is continuous in the data variable and in the vector
variable and vanishes at zero. -/
theorem _root_.PParabolic.Existence.Internal.shiftedFlux_continuity {α : Type*} [TopologicalSpace α] {n : ℕ}
    (p : PParabolic.Exponent) (δ : NNReal) (a : α → PParabolic.HilbertVec n) (ha : Continuous a) :
    (∀ z, Continuous (fun x => PParabolic.Existence.Internal.shiftedFlux p δ a x z)) ∧
    (∀ x, Continuous (fun z => PParabolic.Existence.Internal.shiftedFlux p δ a x z)) ∧
    (∀ x, PParabolic.Existence.Internal.shiftedFlux p δ a x 0 = 0) := by
  have hf := PParabolic.Existence.Internal.continuous_regularizedFlux (n := n) p δ
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact (hf.comp (ha.add continuous_const)).sub (hf.comp ha)
  · intro x
    exact (hf.comp (continuous_const.add continuous_id)).sub continuous_const
  · intro x
    simp only [PParabolic.Existence.Internal.shiftedFlux, add_zero, sub_self]

/-- The complete measurability and continuity claim for the shifted flux. -/
private theorem shiftedFlux_measurable_continuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {n : ℕ}
    (p : PParabolic.Exponent) (δ : NNReal) (a : α → PParabolic.HilbertVec n) (ha : Continuous a) :
    (∀ z, Measurable (fun x => PParabolic.Existence.Internal.shiftedFlux p δ a x z)) ∧
    (∀ x, Continuous (fun z => PParabolic.Existence.Internal.shiftedFlux p δ a x z)) ∧
    (∀ x, PParabolic.Existence.Internal.shiftedFlux p δ a x 0 = 0) := by
  obtain ⟨h1, h2, h3⟩ := PParabolic.Existence.Internal.shiftedFlux_continuity p δ a ha
  exact ⟨fun z => (h1 z).measurable, h2, h3⟩

/-- Strict monotonicity for the parameter choice in the source C data. -/
theorem _root_.PParabolic.Existence.Internal.shiftedFlux_strict_mono {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (δ : NNReal) (hδsing : p.val ≤ 2 → 0 < δ) (hδdeg : 2 < p.val → δ = 0)
    (a z y : PParabolic.HilbertVec n) (hzy : z ≠ y) :
    0 < inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z -
      PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () y) (z - y) := by
  have hd : a + z - (a + y) = z - y := by abel
  have hs : PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z -
      PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () y =
      PParabolic.Equation.Internal.regularizedFlux p δ (a + z) - PParabolic.Equation.Internal.regularizedFlux p δ (a + y) := by
    simp only [PParabolic.Existence.Internal.shiftedFlux]
    abel
  rw [hs, ← hd]
  by_cases hp : p.val ≤ 2
  · have hm := PParabolic.Equation.Internal.singular_weighted_monotonicity p hp hn δ (a + z) (a + y)
    have hδp : 0 < (δ : ℝ) := NNReal.coe_pos.mpr (hδsing hp)
    have hden : 0 < (δ : ℝ) + ‖a + z‖ + ‖a + y‖ := by positivity
    have hnorm : 0 < ‖a + z - (a + y)‖ := by
      rw [hd]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    have hratio : 0 < ‖a + z - (a + y)‖ ^ 2 /
        ((δ : ℝ) + ‖a + z‖ + ‖a + y‖) ^ (2 - p.val) :=
      div_pos (sq_pos_of_pos hnorm) (Real.rpow_pos_of_pos hden _)
    exact (mul_pos hm.1 hratio).trans_le hm.2
  · have hp' : 2 < p.val := lt_of_not_ge hp
    have hd0 := hδdeg hp'
    subst δ
    simp only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter]
    have hm := PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp'.le
    have hnorm : 0 < ‖a + z - (a + y)‖ := by
      rw [hd]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    exact (mul_pos hm.1 (Real.rpow_pos_of_pos hnorm _)).trans_le
      (hm.2 n (a + z) (a + y))

/-- A p-only shifted-flux growth bound, uniform in the dimension and data. -/
theorem _root_.PParabolic.Existence.Internal.shiftedFlux_growth (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (p.val ≤ 2 → 0 < δ) → (2 < p.val → δ = 0) →
      ∀ a z : PParabolic.HilbertVec n,
        ‖PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z‖ ≤
          C * (‖a‖ + ‖z‖ + (δ : ℝ)) ^ (p.val - 1) := by
  by_cases hp : p.val ≤ 2
  · let C : ℝ := (2 : ℝ) ^ (2 - p.val)
    have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨C, hC, ?_⟩
    intro n hn δ _ _ a z
    have h := PParabolic.Equation.Internal.singular_shifted_growth p hp hn δ a z
    have hs : ‖z‖ ≤ ‖a‖ + ‖z‖ + (δ : ℝ) := by
      have := norm_nonneg a
      have := δ.coe_nonneg
      linarith
    have hpw := Real.rpow_le_rpow (norm_nonneg z) hs (sub_pos.mpr p.one_lt).le
    exact h.trans (mul_le_mul_of_nonneg_left hpw hC.le)
  · have hp' : 2 < p.val := lt_of_not_ge hp
    refine ⟨p.val - 1, sub_pos.mpr p.one_lt, ?_⟩
    intro n _ δ _ hδ a z
    have hd := hδ hp'
    subst δ
    have h := PParabolic.Existence.Internal.Resolutivity.pFlux_shifted_growth p hp'.le a z
    have hS : 0 ≤ ‖a‖ + ‖z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hz : ‖z‖ ≤ ‖a‖ + ‖z‖ := by linarith [norm_nonneg a]
    have hpow : ‖z‖ * (‖a‖ + ‖z‖) ^ (p.val - 2) ≤
        (‖a‖ + ‖z‖) ^ (p.val - 1) := by
      calc
        _ ≤ (‖a‖ + ‖z‖) * (‖a‖ + ‖z‖) ^ (p.val - 2) :=
          mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hS _)
        _ = _ := by
          rw [show p.val - 1 = (p.val - 2) + 1 by ring,
            Real.rpow_add' hS (by linarith [p.one_lt]), Real.rpow_one, mul_comm]
    simp only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter, NNReal.coe_zero, add_zero]
    calc
      _ ≤ (p.val - 1) * (‖z‖ * (‖a‖ + ‖z‖) ^ (p.val - 2)) := by
        simpa only [mul_assoc] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (sub_pos.mpr p.one_lt).le

/-- The source coercivity bound, including the stronger degenerate estimate. -/
theorem _root_.PParabolic.Existence.Internal.shiftedFlux_coercivity (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (2 < p.val → δ = 0) → ∀ a z : PParabolic.HilbertVec n,
      c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z ∧
      (2 < p.val → c * ‖z‖ ^ p.val ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) := by
  by_cases hp : p.val ≤ 2
  · obtain ⟨c, C, hc, hC, hbound⟩ := PParabolic.Equation.Internal.singular_shifted_coercivity p hp
    refine ⟨c, C, hc, hC, ?_⟩
    intro n hn δ _ a z
    refine ⟨hbound hn δ a z, ?_⟩
    intro hdeg
    exact (not_lt_of_ge hp hdeg).elim
  · have hp' : 2 < p.val := lt_of_not_ge hp
    let c : ℝ := (2 : ℝ) ^ (2 - p.val) / (p.val - 1)
    have hc := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp'.le).1
    refine ⟨c, 1, hc, zero_lt_one, ?_⟩
    intro n _ δ hδ a z
    have hd := hδ hp'
    subst δ
    have hm := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp'.le).2 n (a + z) a
    have he : a + z - a = z := by abel
    rw [he] at hm
    have h0 : 0 ≤ ‖a‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
    have hd0 : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow p.pos.ne'
    constructor
    · simp only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter, NNReal.coe_zero, hd0, add_zero, one_mul]
      linarith only [hm, h0]
    · intro _
      simpa only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hm

/-- The complete pointwise monotonicity, growth, and coercivity estimates for
the shifted flux. -/
theorem _root_.PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ (δ : NNReal),
      (p.val ≤ 2 → 0 < δ) → (2 < p.val → δ = 0) →
      ∀ a z y : PParabolic.HilbertVec n,
      (z ≠ y → 0 < inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z -
        PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () y) (z - y)) ∧
      (c * ‖z‖ ^ p.val - C * (‖a‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) ∧
      (‖PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z‖ ≤
        C * (‖a‖ + ‖z‖ + (δ : ℝ)) ^ (p.val - 1)) ∧
      (2 < p.val → c * ‖z‖ ^ p.val ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun _ : Unit => a) () z) z) := by
  obtain ⟨cg, hcg, hg⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  obtain ⟨c, cc, hc, hcc, hco⟩ := PParabolic.Existence.Internal.shiftedFlux_coercivity p
  refine ⟨c, max cg cc, hc, lt_of_lt_of_le hcg (le_max_left _ _), ?_⟩
  intro n hn δ hs hd a z y
  have hg' := hg hn δ hs hd a z
  have hc' := hco hn δ hd a z
  have hdef : 0 ≤ ‖a‖ ^ p.val + (δ : ℝ) ^ p.val :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg δ.coe_nonneg _)
  have hpow : 0 ≤ (‖a‖ + ‖z‖ + (δ : ℝ)) ^ (p.val - 1) :=
    Real.rpow_nonneg (by positivity) _
  refine ⟨PParabolic.Existence.Internal.shiftedFlux_strict_mono hn p δ hs hd a z y, ?_, ?_, hc'.2⟩
  · have h := mul_le_mul_of_nonneg_right (le_max_right cg cc) hdef
    linarith only [hc'.1, h]
  · exact hg'.trans (mul_le_mul_of_nonneg_right (le_max_left cg cc) hpow)

/-- The regularized flux vanishes at the origin. -/
private theorem regularizedFlux_zero {n : ℕ} (p : PParabolic.Exponent) (δ : NNReal) :
    PParabolic.Equation.Internal.regularizedFlux (n := n) p δ 0 = 0 := by
  by_cases hδ : δ = 0
  · subst δ
    simp only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter, PParabolic.Equation.Internal.pFlux_zero]
  · rw [PParabolic.Equation.Internal.regularizedFlux_of_pos p (pos_iff_ne_zero.mpr hδ)]
    simp only [smul_zero]

/-- Source regularized fluxes map Lp to the conjugate space. -/
theorem _root_.PParabolic.Existence.Internal.regularizedFlux_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (δ : NNReal)
    (hd : 2 < p.val → δ = 0) {u : α → PParabolic.HilbertVec n} (hu : MemLp u p.q μ) :
    MemLp (fun x => PParabolic.Equation.Internal.regularizedFlux p δ (u x)) p.dual.q μ := by
  by_cases hp : p.val ≤ 2
  · let C : ℝ := (2 : ℝ) ^ (2 - p.val)
    have hC : 0 ≤ C := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hflux : MemLp (C • (fun x => PParabolic.Equation.pFlux p (u x))) p.dual.q μ := by
      simpa only [PParabolic.Exponent.dual_q] using (PParabolic.Equation.Internal.memLp_pFlux p hu).const_smul C
    apply hflux.mono ((PParabolic.Existence.Internal.continuous_regularizedFlux p δ).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    filter_upwards with x
    have hh := PParabolic.Equation.Internal.singular_shifted_growth p hp hn δ 0 (u x)
    simp only [zero_add, Wiener.regularizedFlux_zero, sub_zero] at hh
    change ‖PParabolic.Equation.Internal.regularizedFlux p δ (u x)‖ ≤ ‖C • PParabolic.Equation.pFlux p (u x)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, PParabolic.Equation.Internal.norm_pFlux]
    exact hh
  · have hd0 := hd (lt_of_not_ge hp)
    subst δ
    simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter, PParabolic.Exponent.dual_q] using PParabolic.Equation.Internal.memLp_pFlux p hu

/-- The source shifted flux is in the dual class and its displayed defect is integrable. -/
theorem _root_.PParabolic.Existence.Internal.shiftedFlux_integrability {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (δ : NNReal) (hd : 2 < p.val → δ = 0)
    (a z : α → PParabolic.HilbertVec n) (ha : MemLp a p.q μ) (hz : MemLp z p.q μ)
    (c C : ℝ) :
    MemLp (fun x => PParabolic.Existence.Internal.shiftedFlux p δ a x (z x)) p.dual.q μ ∧
    Integrable (fun x => c * ‖z x‖ ^ p.val -
      C * (‖a x‖ ^ p.val + (δ : ℝ) ^ p.val)) μ := by
  constructor
  · exact (PParabolic.Existence.Internal.regularizedFlux_memLp hn p δ hd (ha.add hz)).sub
      (PParabolic.Existence.Internal.regularizedFlux_memLp hn p δ hd ha)
  · have ha' : Integrable (fun x => ‖a x‖ ^ p.val) μ := by
      simpa only [PParabolic.Exponent.q_toReal] using ha.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
    have hz' : Integrable (fun x => ‖z x‖ ^ p.val) μ := by
      simpa only [PParabolic.Exponent.q_toReal] using hz.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
    exact (hz'.const_mul c).sub ((ha'.add (integrable_const _)).const_mul C)

/-- A continuous background on a compact set carrying a finite measure is in Lp. -/
private theorem memLp_continuous_of_compact_supporting_measure {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {n : ℕ} (p : PParabolic.Exponent) (a : α → PParabolic.HilbertVec n) (ha : Continuous a)
    (K : Set α) (hK : IsCompact K) (hμK : μ Kᶜ = 0) : MemLp a p.q μ := by
  obtain ⟨M, hM⟩ := (hK.image ha).isBounded.exists_norm_le
  apply MemLp.of_bound ha.measurable.aestronglyMeasurable M
  have hae : ∀ᶠ x in ae μ, x ∈ K := by
    rw [ae_iff]
    exact hμK
  filter_upwards [hae] with x hx
  exact hM (a x) ⟨x, hx, rfl⟩

/-- Dual flux and displayed defect on the source's compactly contained cylinder. -/
private theorem shiftedFlux_integrability_compact {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) (δ : NNReal) (hd : 2 < p.val → δ = 0)
    (a : α → PParabolic.HilbertVec n) (ha : Continuous a) (K : Set α)
    (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (z : α → PParabolic.HilbertVec n) (hz : MemLp z p.q μ) (c C : ℝ) :
    MemLp (fun x => PParabolic.Existence.Internal.shiftedFlux p δ a x (z x)) p.dual.q μ ∧
    Integrable (fun x => c * ‖z x‖ ^ p.val -
      C * (‖a x‖ ^ p.val + (δ : ℝ) ^ p.val)) μ :=
  PParabolic.Existence.Internal.shiftedFlux_integrability hn p δ hd a z
    (memLp_continuous_of_compact_supporting_measure p a ha K hK hμK) hz c C

/-- The pointwise structural estimates for continuous backgrounds on a compact set carrying the cylinder measure.
The constants depend only on p and are chosen before the dimension and all data. -/
private theorem shiftedFlux_source_properties (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
        {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}, 1 ≤ n →
        ∀ (δ : NNReal), (p.val ≤ 2 → 0 < δ) → (2 < p.val → δ = 0) →
        ∀ (a : α → PParabolic.HilbertVec n), Continuous a →
        ∀ K : Set α, IsCompact K → μ Kᶜ = 0 →
        (∀ z, Measurable (fun x => PParabolic.Existence.Internal.shiftedFlux p δ a x z)) ∧
        (∀ x, Continuous (fun z => PParabolic.Existence.Internal.shiftedFlux p δ a x z)) ∧
        (∀ x, PParabolic.Existence.Internal.shiftedFlux p δ a x 0 = 0) ∧
        (∀ x z y, z ≠ y → 0 < inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ a x z -
          PParabolic.Existence.Internal.shiftedFlux p δ a x y) (z - y)) ∧
        (∀ x z, c * ‖z‖ ^ p.val - C * (‖a x‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ a x z) z) ∧
        (∀ x z, ‖PParabolic.Existence.Internal.shiftedFlux p δ a x z‖ ≤ C * (‖a x‖ + ‖z‖ + (δ : ℝ)) ^ (p.val - 1)) ∧
        (2 < p.val → ∀ x z, c * ‖z‖ ^ p.val ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ a x z) z) ∧
        (∀ z : α → PParabolic.HilbertVec n, MemLp z p.q μ →
          MemLp (fun x => PParabolic.Existence.Internal.shiftedFlux p δ a x (z x)) p.dual.q μ ∧
          Integrable (fun x => c * ‖z x‖ ^ p.val -
            C * (‖a x‖ ^ p.val + (δ : ℝ) ^ p.val)) μ) := by
  obtain ⟨c, C, hc, hC, hpoint⟩ := PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p
  refine ⟨c, C, hc, hC, ?_⟩
  intro α _ _ _ μ _ n hn δ hs hd a ha K hK hμK
  obtain ⟨h1, h2, h3⟩ := shiftedFlux_measurable_continuous p δ a ha
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z y hzy
    simpa only [PParabolic.Existence.Internal.shiftedFlux] using (hpoint hn δ hs hd (a x) z y).1 hzy
  · intro x z
    simpa only [PParabolic.Existence.Internal.shiftedFlux] using (hpoint hn δ hs hd (a x) z z).2.1
  · intro x z
    simpa only [PParabolic.Existence.Internal.shiftedFlux] using (hpoint hn δ hs hd (a x) z z).2.2.1
  · intro hp x z
    simpa only [PParabolic.Existence.Internal.shiftedFlux] using (hpoint hn δ hs hd (a x) z z).2.2.2 hp
  · intro z hz
    exact shiftedFlux_integrability_compact hn p δ hd a ha K hK hμK z hz c C


private def sourceCylinderSet {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) : Set (PParabolic.HilbertVec n × ℝ) :=
  {y | y.1 ∈ Metric.ball x₀ R ∧ y.2 ∈ Set.Ioo 0 T}

private noncomputable def sourceCylinderBox {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) : Set (PParabolic.HilbertVec n × ℝ) :=
  Metric.closedBall x₀ R ×ˢ Set.Icc 0 T

private theorem sourceCylinderSet_open {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) :
    IsOpen (sourceCylinderSet x₀ R T) := by
  change IsOpen (Metric.ball x₀ R ×ˢ Set.Ioo 0 T)
  exact IsOpen.prod Metric.isOpen_ball isOpen_Ioo

private theorem sourceCylinderBox_compact {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) :
    IsCompact (sourceCylinderBox x₀ R T) :=
  (isCompact_closedBall x₀ R).prod isCompact_Icc

private theorem sourceCylinderClosure_compact {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) :
    IsCompact (closure (sourceCylinderSet x₀ R T)) := by
  apply (sourceCylinderBox_compact x₀ R T).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (sourceCylinderBox_compact x₀ R T).isClosed
  rintro y ⟨hy, ht⟩
  exact ⟨Metric.ball_subset_closedBall hy, ⟨ht.1.le, ht.2.le⟩⟩

private abbrev sourceCylinder (n : ℕ) (x₀ : PParabolic.HilbertVec n) (R T : ℝ) :=
  ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T})

private noncomputable def sourceCylinderMeasure {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) :
    Measure (sourceCylinder n x₀ R T) :=
  (volume.comap (Subtype.val : {x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} → PParabolic.HilbertVec n)).prod
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)

private theorem sourceCylinder_ball_measure_finite {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R : ℝ) :
    IsFiniteMeasure
      (volume.comap (Subtype.val : {x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} → PParabolic.HilbertVec n)) := by
  let D := Metric.ball x₀ R
  let μ : Measure D := volume.comap (Subtype.val : D → PParabolic.HilbertVec n)
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hfinite : volume D < ⊤ := Metric.isBounded_ball.measure_lt_top
  have huniv : μ Set.univ = volume D := by
    dsimp [μ]
    rw [Measure.comap_apply _ Subtype.coe_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe hDm).measurableSet_image' hs)
      volume MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  refine ⟨?_⟩
  rw [huniv]
  exact hfinite

private theorem sourceCylinder_measure_finite {n : ℕ} (x₀ : PParabolic.HilbertVec n) (R T : ℝ) :
    IsFiniteMeasure (sourceCylinderMeasure x₀ R T) := by
  have hD : IsFiniteMeasure
      (volume.comap (Subtype.val : {x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} → PParabolic.HilbertVec n)) :=
    sourceCylinder_ball_measure_finite x₀ R
  have hT : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_finite 0 T
  refine ⟨?_⟩
  dsimp [sourceCylinderMeasure]
  rw [Measure.prod_apply MeasurableSet.univ]
  simp only [Set.preimage_univ, MeasureTheory.lintegral_const]
  exact ENNReal.mul_lt_top hT.measure_univ_lt_top hD.measure_univ_lt_top

/-- The pointwise structural estimates on the original ball cylinder: the local smooth background is restricted
from its fixed neighborhood of the closed cylinder, and the measure is precisely
Lebesgue measure pulled back to the open source cylinder. -/
private theorem shiftedFlux_C1_original_cylinder (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ} (_hn : 1 ≤ n)
        (x₀ : PParabolic.HilbertVec n) (R T : ℝ) (_hR : 0 < R) (_hT : 0 < T)
        (U : Set (PParabolic.HilbertVec n × ℝ)) (_hU : IsOpen U)
        (hUQ : closure ({y | y.1 ∈ Metric.ball x₀ R ∧ y.2 ∈ Set.Ioo 0 T} : Set (PParabolic.HilbertVec n × ℝ)) ⊆ U)
        (a : U → PParabolic.HilbertVec n) (_ha : Continuous a) (δ : NNReal)
        (_hδsing : p.val ≤ 2 → 0 < δ) (_hδdeg : 2 < p.val → δ = 0),
      (∀ z, Measurable (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
          PParabolic.Existence.Internal.shiftedFlux p δ (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
            a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y z)) ∧
      (∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), Continuous (PParabolic.Existence.Internal.shiftedFlux p δ
        (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
          a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y)) ∧
      (∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), PParabolic.Existence.Internal.shiftedFlux p δ
        (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
          a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y 0 = 0) ∧
      (∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), ∀ z w, z ≠ w →
        0 < inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p δ (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
            a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y z -
           PParabolic.Existence.Internal.shiftedFlux p δ (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
            a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y w) (z - w)) ∧
      (∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), ∀ z,
        c * ‖z‖ ^ p.val - C * (‖a ⟨(y.1.val, y.2.val),
          hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩‖ ^ p.val + (δ : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
            a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y z) z) ∧
      (∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), ∀ z,
        ‖PParabolic.Existence.Internal.shiftedFlux p δ (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
          a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y z‖ ≤
          C * (‖a ⟨(y.1.val, y.2.val),
            hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩‖ + ‖z‖ + (δ : ℝ)) ^ (p.val - 1)) ∧
      (2 < p.val → ∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), ∀ z,
        c * ‖z‖ ^ p.val ≤ inner ℝ (PParabolic.Existence.Internal.shiftedFlux p δ
          (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
            a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y z) z) ∧
      (∀ z : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) → PParabolic.HilbertVec n,
        MemLp z p.q (((volume.comap (Subtype.val : {x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} → PParabolic.HilbertVec n)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) →
        MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p δ
          (fun y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) =>
            a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩) y (z y))
          p.dual.q (((volume.comap (Subtype.val : {x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} → PParabolic.HilbertVec n)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) ∧
        Integrable (fun y => c * ‖z y‖ ^ p.val - C *
          (‖a ⟨(y.1.val, y.2.val),
            hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩‖ ^ p.val + (δ : ℝ) ^ p.val))
          (((volume.comap (Subtype.val : {x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} → PParabolic.HilbertVec n)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)))) := by
  obtain ⟨c, C, hc, hC, hpt⟩ := PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn x₀ R T _hR _hT U _hU hUQ a ha δ hδsing hδdeg
  have hK : IsCompact (closure ({y | y.1 ∈ Metric.ball x₀ R ∧ y.2 ∈ Set.Ioo 0 T} : Set (PParabolic.HilbertVec n × ℝ))) :=
    sourceCylinderClosure_compact x₀ R T
  let K := closure ({y | y.1 ∈ Metric.ball x₀ R ∧ y.2 ∈ Set.Ioo 0 T} : Set (PParabolic.HilbertVec n × ℝ))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → U := fun y => ⟨y.val, hUQ y.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let g : K → PParabolic.HilbertVec n := fun y => a (f y)
  have hg : Continuous g := ha.comp hf
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).exists_bound_of_continuousOn hg.continuousOn
  let aQ : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}) → PParabolic.HilbertVec n := fun y =>
    a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩
  have haQ : Continuous aQ := by
    apply ha.comp
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hbound : ∀ y : ({x : PParabolic.HilbertVec n // x ∈ Metric.ball x₀ R} × {t : ℝ // t ∈ Set.Ioo 0 T}), ‖aQ y‖ ≤ M := by
    intro y
    let k : K :=
      ⟨(y.1.val, y.2.val), subset_closure ⟨y.1.property, y.2.property⟩⟩
    have he : f k = ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩ := by
      apply Subtype.ext
      rfl
    change ‖a ⟨(y.1.val, y.2.val), hUQ (subset_closure ⟨y.1.property, y.2.property⟩)⟩‖ ≤ M
    rw [← he]
    exact hM k (Set.mem_univ k)
  let μ := sourceCylinderMeasure x₀ R T
  have hμ : IsFiniteMeasure μ := sourceCylinder_measure_finite x₀ R T
  have haLp : MemLp aQ p.q μ :=
    MemLp.of_bound haQ.measurable.aestronglyMeasurable M (Filter.Eventually.of_forall hbound)
  have hmc := shiftedFlux_measurable_continuous p δ aQ haQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact hmc.1 z
  · intro y
    exact (hmc.2.1 y)
  · intro y
    exact hmc.2.2 y
  · intro y z w hzw
    exact (hpt hn δ hδsing hδdeg (aQ y) z w).1 hzw
  · intro y z
    exact (hpt hn δ hδsing hδdeg (aQ y) z z).2.1
  · intro y z
    exact (hpt hn δ hδsing hδdeg (aQ y) z z).2.2.1
  · intro hp y z
    exact (hpt hn δ hδsing hδdeg (aQ y) z z).2.2.2 hp
  · intro z hz
    exact @PParabolic.Existence.Internal.shiftedFlux_integrability _ _ μ hμ n hn p δ hδdeg aQ z haLp hz c C

end Wiener

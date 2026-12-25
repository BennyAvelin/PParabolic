/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.LpDuality.DisjointIndicators
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Construct a signed measure from indicator inputs and take its actual RN derivative. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace Wiener.LpDuality

-- Mathlib's VectorMeasure requires zero on nonmeasurable sets. This private
-- totalization serves only that convention; the source pairing uses measurable indicators.
private noncomputable def dualFunctionalSetValue {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp ℝ p μ →L[ℝ] ℝ) (A : Set α) : ℝ :=
  if hA : MeasurableSet A then
    T (indicatorConstLp p hA (measure_ne_top μ A) (1 : ℝ))
  else 0

private theorem dualFunctionalSetValue_abs_summable {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) (f : ℕ → Set α)
    (hfm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    Summable (fun i => |dualFunctionalSetValue T (f i)|) := by
  classical
  let c : ℕ → ℝ := fun i =>
    if dualFunctionalSetValue T (f i) < 0 then -1 else 1
  have hc (i : ℕ) : |c i| = 1 := by
    dsimp [c]
    split_ifs <;> norm_num
  let g : ℕ → Lp ℝ p μ := fun i =>
    c i • indicatorConstLp p (hfm i) (measure_ne_top μ (f i)) (1 : ℝ)
  let part (n : ℕ) : α → ℝ := PParabolic.Analysis.Internal.LpDuality.dualSignedPartial f c n
  have hpartmeas (n : ℕ) : Measurable (part n) := by
    change Measurable (fun x => ∑ i ∈ Finset.range n,
      c i * (if x ∈ f i then (1 : ℝ) else 0))
    apply Finset.measurable_sum
    intro i hi
    exact measurable_const.mul
      (Measurable.ite (hfm i) measurable_const measurable_const)
  have hpartmem (n : ℕ) : MemLp (part n) p μ := by
    apply MemLp.of_bound (hpartmeas n).aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs, PParabolic.Analysis.Internal.LpDuality.abs_dualSignedPartial (f := f) hd c hc n x]
    split_ifs <;> simp
  let u (n : ℕ) : Lp ℝ p μ := ∑ i ∈ Finset.range n, g i
  have hu_ae (n : ℕ) : (u n : α → ℝ) =ᵐ[μ] part n := by
    have hsum := PParabolic.Analysis.Internal.LpDuality.coeFn_finset_sum (Finset.range n) g
    have hterm (i : ℕ) :
        (g i : α → ℝ) =ᵐ[μ]
          fun x => c i * (if x ∈ f i then 1 else 0) := by
      filter_upwards [Lp.coeFn_smul (c i)
        (indicatorConstLp p (hfm i) (measure_ne_top μ (f i)) (1 : ℝ)),
        (indicatorConstLp_coeFn (p := p) (μ := μ) (s := f i)
          (hs := hfm i) (hμs := measure_ne_top μ (f i)) (c := (1 : ℝ)))]
        with x hsmul hind
      calc
        (g i : α → ℝ) x =
            (c i • indicatorConstLp p (hfm i)
              (measure_ne_top μ (f i)) (1 : ℝ)) x := rfl
        _ = (c i •
            (indicatorConstLp p (hfm i) (measure_ne_top μ (f i)) (1 : ℝ) :
              α → ℝ)) x := hsmul
        _ = c i * (if x ∈ f i then 1 else 0) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hind]
          simp [Set.indicator]
    have hall : ∀ᵐ x ∂μ, ∀ i, i ∈ Finset.range n →
        (g i : α → ℝ) x = c i * (if x ∈ f i then 1 else 0) := by
      apply (ae_all_iff).2
      intro i
      by_cases hi : i ∈ Finset.range n
      · exact (hterm i).mono fun _ h => fun _ => h
      · exact Filter.Eventually.of_forall fun _ hii => (hi hii).elim
    filter_upwards [hsum, hall] with x hs hx
    calc
      (u n : α → ℝ) x = ∑ i ∈ Finset.range n, (g i : α → ℝ) x := hs
      _ = ∑ i ∈ Finset.range n, c i * (if x ∈ f i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hx i hi
      _ = part n x := rfl
  have hnormPart (n : ℕ) :
      eLpNorm (part n) p μ ≤ μ Set.univ ^ (1 / p.toReal) := by
    have hnormae : ∀ᵐ x ∂μ,
        ‖part n x‖ = ‖(PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n).indicator (fun _ : α => (1 : ℝ)) x‖ := by
      filter_upwards [] with x
      simp [part, Real.norm_eq_abs, PParabolic.Analysis.Internal.LpDuality.abs_dualSignedPartial (f := f) hd c hc,
        PParabolic.Analysis.Internal.LpDuality.dualPartialSet, Set.indicator]
      split_ifs <;> norm_num
    have hs : MeasurableSet (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hfm i
    rw [eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable (u n)).congr (hu_ae n))
      (aestronglyMeasurable_const.indicator hs) hnormae]
    rw [eLpNorm_indicator_const (μ := μ) (p := p)
      (s := PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) (c := (1 : ℝ))]
    · simp only [Real.enorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, one_mul]
      exact ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) (by positivity)
    · exact hs.nullMeasurableSet
    · exact hp0
    · exact hpTop
  have hexp : 0 ≤ (1 / p.toReal : ℝ) := by
    have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    positivity
  have hpowTop : μ Set.univ ^ (1 / p.toReal : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ Set.univ)
  have hnormU (n : ℕ) :
      ‖u n‖ ≤ (μ Set.univ).toReal ^ (1 / p.toReal) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hu_ae n)]
    have hne : eLpNorm (part n) p μ ≠ ∞ := (hpartmem n).eLpNorm_ne_top
    calc
      (eLpNorm (part n) p μ).toReal ≤
          (μ Set.univ ^ (1 / p.toReal : ℝ)).toReal :=
            ENNReal.toReal_mono hpowTop (hnormPart n)
      _ = _ := by rw [ENNReal.toReal_rpow]
  have hEval (n : ℕ) :
      T (u n) = ∑ i ∈ Finset.range n, |dualFunctionalSetValue T (f i)| := by
    change T (∑ i ∈ Finset.range n,
      c i • indicatorConstLp p (hfm i) (measure_ne_top μ (f i)) (1 : ℝ)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
    have hvalue : dualFunctionalSetValue T (f i) =
        T (indicatorConstLp p (hfm i) (measure_ne_top μ (f i)) (1 : ℝ)) := by
      simp [dualFunctionalSetValue, hfm i]
    change c i * T (indicatorConstLp p (hfm i)
      (measure_ne_top μ (f i)) (1 : ℝ)) = _
    by_cases hneg : dualFunctionalSetValue T (f i) < 0
    · have hneg' : T (indicatorConstLp p (hfm i)
          (measure_ne_top μ (f i)) (1 : ℝ)) < 0 := by
        rw [← hvalue]
        exact hneg
      rw [hvalue]
      simp [c, hneg, abs_of_neg hneg']
    · have hnonneg : 0 ≤ dualFunctionalSetValue T (f i) := le_of_not_gt hneg
      have hnonneg' : 0 ≤ T (indicatorConstLp p (hfm i)
          (measure_ne_top μ (f i)) (1 : ℝ)) := by
        rw [← hvalue]
        exact hnonneg
      rw [hvalue]
      simp [c, hneg, abs_of_nonneg hnonneg']
  have hbound (n : ℕ) :
      (∑ i ∈ Finset.range n, |dualFunctionalSetValue T (f i)|) ≤
        ‖T‖ * (μ Set.univ).toReal ^ (1 / p.toReal) := by
    calc
      _ = T (u n) := (hEval n).symm
      _ ≤ |T (u n)| := le_abs_self _
      _ = ‖T (u n)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖T‖ * ‖u n‖ := T.le_opNorm (u n)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnormU n) (norm_nonneg T)
  exact summable_of_sum_range_le (fun i => abs_nonneg _) hbound

private theorem dualFunctionalSetValue_partial_eval {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp ℝ p μ →L[ℝ] ℝ) (f : ℕ → Set α)
    (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (n : ℕ) :
    dualFunctionalSetValue T (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) =
      ∑ i ∈ Finset.range n, dualFunctionalSetValue T (f i) := by
  have hpartialMeas := PParabolic.Analysis.Internal.LpDuality.measurableSet_dualPartialSet hf n
  rw [dualFunctionalSetValue, dif_pos hpartialMeas]
  rw [PParabolic.Analysis.Internal.LpDuality.indicator_partial_eq_sum f hf hd n hpartialMeas]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [dualFunctionalSetValue, hf i]

private theorem dualFunctionalSetValue_partial_apply {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp ℝ p μ →L[ℝ] ℝ) (f : ℕ → Set α)
    (hf : ∀ i, MeasurableSet (f i)) (n : ℕ) :
    dualFunctionalSetValue T (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) =
      T (indicatorConstLp p (PParabolic.Analysis.Internal.LpDuality.measurableSet_dualPartialSet hf n)
        (measure_ne_top μ (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n)) (1 : ℝ)) := by
  simp [dualFunctionalSetValue, PParabolic.Analysis.Internal.LpDuality.measurableSet_dualPartialSet hf n]

private theorem dualFunctionalSetValue_iUnion_apply {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp ℝ p μ →L[ℝ] ℝ) (f : ℕ → Set α)
    (hf : ∀ i, MeasurableSet (f i)) :
    dualFunctionalSetValue T (⋃ i, f i) =
      T (indicatorConstLp p (MeasurableSet.iUnion hf)
        (measure_ne_top μ (⋃ i, f i)) (1 : ℝ)) := by
  simp [dualFunctionalSetValue, MeasurableSet.iUnion hf]

private theorem dualFunctionalSetValue_partial_tendsto {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) (f : ℕ → Set α)
    (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, dualFunctionalSetValue T (f i)) atTop
      (nhds (dualFunctionalSetValue T (⋃ i, f i))) := by
  have hIndicators := PParabolic.Analysis.Internal.LpDuality.tendsto_partial_indicatorConstLp
    (p := p) (μ := μ) hpTop f hf hd
  have hTendsto := (T.continuous.tendsto _).comp hIndicators
  rw [dualFunctionalSetValue_iUnion_apply T f hf]
  apply Filter.Tendsto.congr (fun n => ?_) hTendsto
  calc
    T (indicatorConstLp p (PParabolic.Analysis.Internal.LpDuality.measurableSet_dualPartialSet hf n)
      (measure_ne_top μ (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n)) (1 : ℝ)) =
        dualFunctionalSetValue T (PParabolic.Analysis.Internal.LpDuality.dualPartialSet f n) :=
          (dualFunctionalSetValue_partial_apply T f hf n).symm
    _ = ∑ i ∈ Finset.range n, dualFunctionalSetValue T (f i) :=
          dualFunctionalSetValue_partial_eval T f hf hd n

private theorem real_hasSum_of_summable_norm_and_partial_tendsto
    (f : ℕ → ℝ) (a : ℝ) (hs : Summable (fun n => ‖f n‖))
    (hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (nhds a)) :
    HasSum f a :=
  (hasSum_iff_tendsto_nat_of_summable_norm hs).2 hlim

private theorem dualFunctionalSetValue_iUnion_hasSum {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) (f : ℕ → Set α)
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => dualFunctionalSetValue T (f i))
      (dualFunctionalSetValue T (⋃ i, f i)) := by
  classical
  have habs := dualFunctionalSetValue_abs_summable hp0 hpTop T f hf hd
  exact real_hasSum_of_summable_norm_and_partial_tendsto
    (fun i => dualFunctionalSetValue T (f i))
    (dualFunctionalSetValue T (⋃ i, f i)) habs
    (dualFunctionalSetValue_partial_tendsto
      (p := p) (μ := μ) hpTop T f hf hd)

private theorem dualFunctionalSetValue_empty {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp ℝ p μ →L[ℝ] ℝ) :
    dualFunctionalSetValue T ∅ = 0 := by
  simp [dualFunctionalSetValue]

private theorem dualFunctionalSetValue_notMeasurable {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp ℝ p μ →L[ℝ] ℝ) {A : Set α} (hA : ¬ MeasurableSet A) :
    dualFunctionalSetValue T A = 0 := by
  simp [dualFunctionalSetValue, hA]

private noncomputable def dualFunctionalSetValue_signedMeasure {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) : SignedMeasure α :=
  { measureOf' := dualFunctionalSetValue T
    empty' := dualFunctionalSetValue_empty T
    not_measurable' := fun {A} hA =>
      dualFunctionalSetValue_notMeasurable T (A := A) hA
    m_iUnion' := fun f hf hd =>
      dualFunctionalSetValue_iUnion_hasSum hp0 hpTop T f hf hd }

private theorem dualFunctionalSetValue_rnAbsolutelyContinuous {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] ℝ) :
    dualFunctionalSetValue_signedMeasure hp0 hpTop T ≪ᵥ μ.toENNRealVectorMeasure := by
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro A hA hzero
  by_cases hmeas : MeasurableSet A
  · have hμA : μ A = 0 := by
      simpa [Measure.toENNRealVectorMeasure_apply_measurable hmeas] using hzero
    have hnorm : ‖indicatorConstLp p hmeas (measure_ne_top μ A) (1 : ℝ)‖ = 0 := by
      rw [norm_indicatorConstLp hp0 hpTop]
      simp only [Real.norm_eq_abs, abs_one, one_mul, measureReal_def,
        hμA, ENNReal.toReal_zero]
      have hpReal : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hpTop).ne'
      exact Real.zero_rpow (div_ne_zero one_ne_zero hpReal)
    have hzeroLp : indicatorConstLp p hmeas (measure_ne_top μ A) (1 : ℝ) = 0 :=
      norm_eq_zero.mp hnorm
    change dualFunctionalSetValue T A = 0
    simp [dualFunctionalSetValue, hmeas, hzeroLp]
  · change dualFunctionalSetValue T A = 0
    exact dualFunctionalSetValue_notMeasurable T hmeas

/-- An actual Radon–Nikodym density representing every measurable indicator input.
The auxiliary signed set value is private: its zero value on nonmeasurable sets
is precisely the convention required by Mathlib's `VectorMeasure`. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.exists_integrable_indicator_representation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hpTop : p ≠ ∞) (T : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : α → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ (s : Set α) (hs : MeasurableSet s),
        T (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)) = ∫ x in s, g x ∂μ := by
  let ν : SignedMeasure α := Wiener.LpDuality.dualFunctionalSetValue_signedMeasure hp0 hpTop T
  have hac : ν ≪ᵥ μ.toENNRealVectorMeasure :=
    Wiener.LpDuality.dualFunctionalSetValue_rnAbsolutelyContinuous hp0 hpTop T
  let g : α → ℝ := ν.rnDeriv μ
  have hgMeas : Measurable g := SignedMeasure.measurable_rnDeriv _ _
  have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv _ _
  have hRN : μ.withDensityᵥ g = ν :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq ν μ).mp hac
  refine ⟨g, hgMeas, hg, ?_⟩
  intro s hs
  calc
    T (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)) = ν s := by
      change _ = Wiener.LpDuality.dualFunctionalSetValue T s
      simp only [Wiener.LpDuality.dualFunctionalSetValue, dif_pos hs]
    _ = μ.withDensityᵥ g s := congrArg (fun v : VectorMeasure α ℝ => v s) hRN.symm
    _ = ∫ x in s, g x ∂μ := withDensityᵥ_apply hg hs

end Wiener.LpDuality

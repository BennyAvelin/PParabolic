/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Geometry
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough


public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Wiener.Evolution.IntervalPartition

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus {X : Type*} [NormedAddCommGroup X] {b T : ℝ} (_hbt : b < T)
    (ψ : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (h : ℝ≥0) : ℝ :=
  sSup {r | ∃ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, |s.val-t.val| ≤ (h:ℝ) ∧ r = ‖ψ s-ψ t‖}

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.compact_time_uniform_continuity
    {X : Type*} [NormedAddCommGroup X]
    (K : Set ℝ) (hK : IsCompact K) (v : ℝ → X) (hv : ContinuousOn v K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ K, ∀ t ∈ K, |s-t| < δ → ‖v s-v t‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hv) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht hst
  exact (dist_eq_norm (v s) (v t)) ▸ hc s hs t ht (by simpa only [Real.dist_eq] using hst)

private theorem exists_simple_time_approximation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (_hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hg : MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) X,
      eLpNorm (fun t => S t-g t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
  obtain ⟨S, hS, _hSmem⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hq
    (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  refine ⟨S, ?_⟩
  exact (eLpNorm_sub_comm (S : PParabolic.FunctionSpaces.Evolution.Time b T → X) g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ▸ hS

private theorem timeModulus_characterization {X : Type*} [NormedAddCommGroup X] {b T : ℝ}
    (hbt : b < T) (ψ : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) :
    (∀ h : ℝ≥0, 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt ψ h ∧ ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      |s.val-t.val| ≤ (h:ℝ) → ‖ψ s-ψ t‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt ψ h) ∧
    Tendsto (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt ψ) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_range ψ.continuous).isBounded.exists_norm_le
  have hdiff (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ‖ψ s-ψ t‖ ≤ C+C :=
    (norm_sub_le _ _).trans (add_le_add (hC _ (mem_range_self s)) (hC _ (mem_range_self t)))
  have hbd (h : ℝ≥0) : BddAbove {r | ∃ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      |s.val-t.val| ≤ (h:ℝ) ∧ r = ‖ψ s-ψ t‖} := by
    refine ⟨C+C, ?_⟩
    rintro r ⟨s, t, _hst, rfl⟩
    exact hdiff s t
  have hzero (h : ℝ≥0) : (0:ℝ) ∈ {r | ∃ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      |s.val-t.val| ≤ (h:ℝ) ∧ r = ‖ψ s-ψ t‖} :=
    ⟨PParabolic.FunctionSpaces.Evolution.initialTime hbt, PParabolic.FunctionSpaces.Evolution.initialTime hbt, by simp, by simp⟩
  have hchar : ∀ h : ℝ≥0, 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt ψ h ∧ ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      |s.val-t.val| ≤ (h:ℝ) → ‖ψ s-ψ t‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt ψ h := by
    intro h
    exact ⟨le_csSup (hbd h) (hzero h), fun s t hst => le_csSup (hbd h) ⟨s,t,hst,rfl⟩⟩
  refine ⟨hchar, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ψ.continuous) (ε/2) (half_pos hε)
  have hevent : ∀ᶠ h : ℝ≥0 in 𝓝 0, (h:ℝ) < δ :=
    (NNReal.continuous_coe.tendsto 0).eventually (gt_mem_nhds hδ)
  filter_upwards [hevent] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hchar h).1]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply csSup_le ⟨0, hzero h⟩
  rintro r ⟨s,t,hst,rfl⟩
  apply le_of_lt
  exact (dist_eq_norm (ψ s) (ψ t)) ▸ hc
    (by simpa only [Subtype.dist_eq, Real.dist_eq] using hst.trans_lt hh)

@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend {X : Type*} [Zero X] {b T : ℝ} (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) : ℝ → X :=
  fun t => if ht : t ∈ Ioo b T then g ⟨t,ht⟩ else 0

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translation_density_isometry
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (F : ℝ → X) (hF : MemLp F q volume) :
    (∀ a : ℝ, eLpNorm (fun t => F (t+a)) q volume = eLpNorm F q volume) ∧
    Tendsto (fun a : ℝ => eLpNorm (fun t => F (t+a)-F t) q volume) (𝓝 0) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ v : ℝ → X,
      Continuous v ∧ HasCompactSupport v ∧ eLpNorm (fun t => F t-v t) q volume < ENNReal.ofReal ε) ∧
    (∀ (b T : ℝ) (_hbt : b < T) (g : PParabolic.FunctionSpaces.Evolution.Time b T → X), MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q volume ∧ eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q volume = eLpNorm g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ b T : ℝ, eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ eLpNorm F q volume) := by
  have hshift (a : ℝ) := measurePreserving_add_right volume a
  have hiso : ∀ a : ℝ, eLpNorm (fun t => F (t+a)) q volume = eLpNorm F q volume :=
    fun a => eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (hshift a)
  have hcont : Tendsto (fun a : ℝ => eLpNorm (fun t => F (t+a)-F t) q volume) (𝓝 0) (𝓝 0) := by
    let f : Lp X q volume := hF.toLp F
    let g : C(ℝ, C(ℝ, ℝ)) :=
      (⟨fun x : ℝ × ℝ => x.2+x.1, continuous_snd.add continuous_fst⟩ : C(ℝ × ℝ, ℝ)).curry
    have hLp := (continuous_const : Continuous (fun _ : ℝ => f)).compMeasurePreservingLp
      g.continuous (fun a => hshift a) hq
    have hzero : Lp.compMeasurePreserving (g 0) (hshift 0) f = f := by
      apply Lp.ext
      apply (Lp.coeFn_compMeasurePreserving (f := (g 0 : ℝ → ℝ)) f (hshift 0)).trans
      exact Eventually.of_forall fun t => by
        change f (t+0) = f t
        rw [add_zero]
    have hlim := hLp.tendsto 0
    rw [hzero] at hlim
    have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun a => Lp.compMeasurePreserving (g a) (hshift a) f) f).mp hlim
    have hnorm (a : ℝ) : eLpNorm
        ((Lp.compMeasurePreserving (g a) (hshift a) f : ℝ → X)-(f : ℝ → X)) q volume =
        eLpNorm (fun t => F (t+a)-F t) q volume := by
      apply eLpNorm_congr_ae
      have hfs := (hshift a).quasiMeasurePreserving.ae (hF.coeFn_toLp)
      filter_upwards [Lp.coeFn_compMeasurePreserving f (hshift a), hF.coeFn_toLp, hfs] with t ht hf hfa
      exact congrArg₂ (fun x y : X => x-y) (ht.trans hfa) hf
    simpa only [hnorm] using he
  refine ⟨hiso, hcont, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨v, hvcomp, hvnorm, hvcont, _hvmem⟩ :=
      hF.exists_hasCompactSupport_eLpNorm_sub_le hq (ε := ENNReal.ofReal (ε/2))
        (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hε)))
    exact ⟨v, hvcont, hvcomp, hvnorm.trans_lt (ENNReal.ofReal_lt_ofReal_iff
      hε |>.mpr (half_lt_self hε))⟩
  · intro b T _hbt g hg
    have hgeq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g t.val) = g := by
      funext t
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
    have hrestricted : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q (volume.restrict (Ioo b T)) := by
      rw [← map_comap_subtype_coe measurableSet_Ioo]
      apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mpr
      change MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      rw [hgeq]
      exact hg
    have hind : (Ioo b T).indicator (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g := by
      funext x
      by_cases hx : x ∈ Ioo b T
      · exact Set.indicator_of_mem hx _
      · simp only [Set.indicator_of_notMem hx, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg hx]
    refine ⟨?_, ?_⟩
    · rw [← hind]
      exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hrestricted
    · rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
        ← map_comap_subtype_coe measurableSet_Ioo,
        (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
      exact congrArg (fun f : PParabolic.FunctionSpaces.Evolution.Time b T → X => eLpNorm f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) hgeq
  · intro b T
    have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        eLpNorm F q (volume.restrict (Ioo b T)) := by
      rw [← map_comap_subtype_coe measurableSet_Ioo,
        (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
      rfl
    rw [he]
    exact eLpNorm_restrict_le F q volume (Ioo b T)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.scalar_indicator_approximation
    {b T : ℝ} (hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (S : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K O : Set ℝ) (χ : ℝ → ℝ), IsCompact K ∧ IsOpen O ∧
      K ⊆ Subtype.val '' S ∧ Subtype.val '' S ⊆ O ∧ O ⊆ Ioo b T ∧
      volume (O \ K) < ENNReal.ofReal ε ∧ Continuous χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t ∈ K, χ t = 1) ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => χ t.val-S.indicator (fun _ => (1:ℝ)) t)
        q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
  let A : Set ℝ := Subtype.val '' S
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image' hS
  have hAI : A ⊆ Ioo b T := by rintro x ⟨t, _ht, rfl⟩; exact t.property
  have hAfin : volume A ≠ ∞ := ((measure_mono hAI).trans_lt (Metric.isBounded_Ioo b T).measure_lt_top).ne
  obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := (volume : Measure ℝ))
    (p := q) hq (1:ℝ) (ε := ENNReal.ofReal (ε/2))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hε)))
  let τ : ℝ≥0∞ := min (η:ℝ≥0∞) (ENNReal.ofReal ε) / 2
  have hmin : 0 < min (η:ℝ≥0∞) (ENNReal.ofReal ε) :=
    lt_min (ENNReal.coe_pos.mpr hη) (ENNReal.ofReal_pos.mpr hε)
  have hτ : τ ≠ 0 := ne_of_gt (ENNReal.div_pos hmin.ne' (by norm_num))
  obtain ⟨K, hKA, hK, hKdiff⟩ := hA.exists_isCompact_sdiff_lt hAfin hτ
  obtain ⟨U, hAU, hU, _hUfin, hUdiff⟩ := hA.exists_isOpen_sdiff_lt hAfin hτ
  let O := U ∩ Ioo b T
  have hO : IsOpen O := hU.inter isOpen_Ioo
  have hAO : A ⊆ O := subset_inter hAU hAI
  have hKO : K ⊆ O := hKA.trans hAO
  have hOI : O ⊆ Ioo b T := inter_subset_right
  have hmass : volume (O \ K) < min (η:ℝ≥0∞) (ENNReal.ofReal ε) := by
    calc
      _ ≤ volume ((U \ A) ∪ (A \ K)) := measure_mono (by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxA, hx.2⟩
        · exact Or.inl ⟨hx.1.1, hxA⟩)
      _ ≤ volume (U \ A) + volume (A \ K) := measure_union_le _ _
      _ < τ+τ := ENNReal.add_lt_add hUdiff hKdiff
      _ = _ := ENNReal.add_halves _
  have hIcompact : IsCompact (closure (Ioo b T)) := by
    rw [closure_Ioo hbt.ne]
    exact isCompact_Icc
  have hOcompact : IsCompact (closure O) :=
    hIcompact.of_isClosed_subset isClosed_closure (closure_mono hOI)
  obtain ⟨χ, hχsupport, hχone, hχrange⟩ :=
    exists_tsupport_one_of_isOpen_isClosed hO hOcompact hK.isClosed hKO
  have hχcomp : HasCompactSupport χ :=
    hOcompact.of_isClosed_subset (isClosed_tsupport _) (hχsupport.trans subset_closure)
  have herror (x : ℝ) : ‖χ x-A.indicator (fun _ => (1:ℝ)) x‖ ≤
      ‖(O \ K).indicator (fun _ => (1:ℝ)) x‖ := by
    by_cases hxK : x ∈ K
    · have hxA := hKA hxK
      simp only [hχone hxK, Pi.one_apply, Set.indicator_of_mem hxA, sub_self, norm_zero]
      exact norm_nonneg _
    · by_cases hxO : x ∈ O
      · rw [Set.indicator_of_mem (s := O \ K) (f := fun _ : ℝ => (1:ℝ)) ⟨hxO,hxK⟩, norm_one]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hχrange x).2)]
          linarith only [(hχrange x).1]
        · rw [Set.indicator_of_notMem hxA, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hχrange x).1]
          exact (hχrange x).2
      · have hxA : x ∉ A := fun hx => hxO (hAO hx)
        have hxχ : x ∉ tsupport χ := fun hx => hxO (hχsupport hx)
        rw [image_eq_zero_of_notMem_tsupport hxχ, Set.indicator_of_notMem hxA, sub_zero, norm_zero]
        exact norm_nonneg _
  have hnorm : eLpNorm (fun x => χ x-A.indicator (fun _ => (1:ℝ)) x) q volume ≤ ENNReal.ofReal (ε/2) :=
    (eLpNorm_mono (χ.continuous.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator hA)) herror).trans (hsmall (O \ K) (hmass.le.trans (min_le_left _ _))
        (hO.measurableSet.diff hK.isClosed.measurableSet).nullMeasurableSet)
  refine ⟨K,O,χ,hK,hO,hKA,hAO,hOI,hmass.trans_le (min_le_right _ _),χ.continuous,
    hχcomp,hχsupport,hχrange,hχone,?_⟩
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => χ t.val-S.indicator (fun _ => (1:ℝ)) t) =
      (fun x => χ x-A.indicator (fun _ => (1:ℝ)) x) ∘ Subtype.val := by
    funext t
    by_cases ht : t ∈ S
    · have htA : t.val ∈ A := ⟨t,ht,rfl⟩
      simp only [Function.comp_apply, Set.indicator_of_mem ht, Set.indicator_of_mem htA]
    · have htA : t.val ∉ A := by
        rintro ⟨u,hu,hut⟩
        exact ht ((Subtype.ext hut) ▸ hu)
      simp only [Function.comp_apply, Set.indicator_of_notMem ht, Set.indicator_of_notMem htA]
  rw [heq]
  have hnorm' : eLpNorm ((fun x => χ x-A.indicator (fun _ => (1:ℝ)) x) ∘ Subtype.val)
      q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal (ε/2) := by
    have hm := (MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo).eLpNorm_map_measure
      (g := fun x => χ x-A.indicator (fun _ => (1:ℝ)) x) (p := q) (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    unfold PParabolic.FunctionSpaces.Evolution.timeMeasure at hm
    rw [map_comap_subtype_coe measurableSet_Ioo] at hm
    unfold PParabolic.FunctionSpaces.Evolution.timeMeasure
    rw [← hm]
    exact (eLpNorm_restrict_le _ q volume _).trans hnorm
  exact hnorm'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

private theorem exists_finite_rank_time_approximation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (_hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hg : MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin m → X) (ψ : Fin m → C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)),
      eLpNorm (fun t => (∑ i, ψ i (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • v i) - g t)
        q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
  classical
  obtain ⟨S, hS, _hSmem⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hq
    (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hε)))
  let C := {x // x ∈ S.range}
  let N : ℝ := 1 + ∑ c : C, ‖c.val‖
  have hN0 : 0 < N := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let δ := ε/(4*N)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hN0)
  have hcut (c : C) : ∃ ψ : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ψ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)-
        (S ⁻¹' {c.val}).indicator (fun _ => (1:ℝ)) t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal δ := by
    obtain ⟨_K,_O,χ,_hK,_hO,_hKS,_hSO,_hOI,_hm,hχ,_hc,_hs,_hr,_ho,herr⟩ :=
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.scalar_indicator_approximation _hbt q hq (S ⁻¹' {c.val}) (S.measurableSet_fiber c.val) hδ
    exact ⟨⟨fun t => χ t.val, hχ.comp continuous_subtype_val⟩, herr⟩
  choose ψ hψ using hcut
  let a : C → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun c t => ψ c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)-
    (S ⁻¹' {c.val}).indicator (fun _ => (1:ℝ)) t
  let V : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => ∑ c : C, ψ c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • c.val
  have ha (c : C) : AEStronglyMeasurable (a c) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((ψ c).continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable.sub
      ((stronglyMeasurable_const.indicator (S.measurableSet_fiber c.val)).aestronglyMeasurable)
  have hSrep (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∑ c : C, (S ⁻¹' {c.val}).indicator (fun _ => c.val) t) = S t := by
    let c0 : C := ⟨S t, S.mem_range_self t⟩
    rw [Finset.sum_eq_single c0]
    · change (S ⁻¹' {S t}).indicator (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => S t) t = S t
      exact Set.indicator_of_mem (show t ∈ S ⁻¹' {S t} from rfl) _
    · intro c _ hc
      apply Set.indicator_of_notMem
      intro ht
      exact hc (Subtype.ext ht.symm)
    · intro h
      exact False.elim (h (Finset.mem_univ c0))
  have heq : (fun t => V t-S t) = ∑ c : C, (fun t => a c t • c.val) := by
    funext t
    simp only [Finset.sum_apply, a, V, sub_smul, Finset.sum_sub_distrib]
    congr 1
    calc
      S t = ∑ c : C, (S ⁻¹' {c.val}).indicator (fun _ => c.val) t := (hSrep t).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases ht : t ∈ S ⁻¹' {c.val}
        · simp only [Set.indicator_of_mem ht, one_smul]
        · simp only [Set.indicator_of_notMem ht, zero_smul]
  have hnormc (c : C) : eLpNorm (fun t => a c t • c.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ENNReal.ofReal ‖c.val‖ * ENNReal.ofReal δ := by
    have he : eLpNorm (fun t => a c t • c.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ENNReal.ofReal ‖c.val‖ * eLpNorm (a c) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      calc
        _ = eLpNorm (‖c.val‖ • a c) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
          eLpNorm_congr_norm_ae ((ha c).smul_const c.val) ((ha c).const_smul ‖c.val‖)
            (Eventually.of_forall fun t => by
            simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg c.val)]
            exact mul_comm _ _)
        _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg c.val)]
    rw [he]
    exact mul_le_mul le_rfl (hψ c).le bot_le bot_le
  have hsum : eLpNorm (fun t => V t-S t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal (ε/4) := by
    rw [heq]
    calc
      _ ≤ ∑ c : C, eLpNorm (fun t => a c t • c.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        eLpNorm_sum_le Fact.out
      _ ≤ ∑ c : C, ENNReal.ofReal ‖c.val‖ * ENNReal.ofReal δ := Finset.sum_le_sum fun c _ => hnormc c
      _ = ENNReal.ofReal ((∑ c : C, ‖c.val‖)*δ) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => norm_nonneg c.val),
          ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ ENNReal.ofReal (N*δ) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le)
      _ = _ := by congr 1; dsimp only [δ]; field_simp
  have hV : AEStronglyMeasurable V (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hs : AEStronglyMeasurable (∑ c : C, (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ψ c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • c.val))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      Finset.aestronglyMeasurable_sum Finset.univ fun c _ =>
        ((ψ c).continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable.smul_const c.val
    exact hs.congr (Eventually.of_forall fun t => by simp only [V, Finset.sum_apply])
  have herr : eLpNorm (fun t => V t-g t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ENNReal.ofReal ε := by
    have hid : (fun t => V t-g t) = (fun t => V t-S t)+(fun t => S t-g t) := by
      funext t
      simp only [Pi.add_apply]
      abel
    rw [hid]
    calc
      _ ≤ eLpNorm (fun t => V t-S t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          eLpNorm (fun t => S t-g t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
        eLpNorm_add_le Fact.out
      _ ≤ ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/2) :=
        add_le_add hsum (((eLpNorm_sub_comm (S : PParabolic.FunctionSpaces.Evolution.Time b T → X) g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ▸ hS).le)
      _ = ENNReal.ofReal (ε/4+ε/2) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith only [hε])
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  refine ⟨Fintype.card C, fun i => (e i).val, fun i => ψ (e i), ?_⟩
  have hvsum (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (∑ i : Fin (Fintype.card C), ψ (e i) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • (e i).val) = V t :=
    e.sum_comp (fun c => ψ c (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • c.val)
  simpa only [hvsum] using herr

private theorem cell_moment_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (i : P.Cell) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i * ‖(PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T‖ ^ q.toReal ≤
      ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, ‖f s‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hgeom := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.2.2 i
  have hlen := hgeom.2.1
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hr : 1 ≤ q.toReal := by
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).mpr (Fact.out : 1 ≤ q)
  have hmass : PParabolic.FunctionSpaces.Evolution.timeMeasure b T (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) = ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i) := by
    rw [← hgeom.2.2]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let ν := (ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i))⁻¹ • (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i)
  have hnorm0 : ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i) ≠ 0 := (ENNReal.ofReal_pos.mpr hlen).ne'
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hmass]
    exact ENNReal.inv_mul_cancel hnorm0 ENNReal.ofReal_ne_top⟩
  have hfn : MemLp f q ν := (hf.restrict (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i)).smul_measure (ENNReal.inv_ne_top.mpr hnorm0)
  have hc : ConvexOn ℝ (univ : Set X) (fun x => ‖x‖ ^ q.toReal) := by
    have hn : ConvexOn ℝ (univ : Set X) norm := convexOn_norm convex_univ
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    calc
      _ ≤ (a*‖x‖+b*‖y‖)^q.toReal := Real.rpow_le_rpow (norm_nonneg _)
        (by simpa only [smul_eq_mul] using hn.2 hx hy ha hb hab) ENNReal.toReal_nonneg
      _ ≤ _ := by simpa only [smul_eq_mul] using
        (convexOn_rpow hr).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  have hj := hc.map_integral_le
    ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp continuous_norm).continuousOn
    isClosed_univ (ae_of_all ν fun _ => mem_univ _)
    (hfn.integrable (Fact.out : 1 ≤ q)) (hfn.integrable_norm_rpow hq0 hq)
  have hnorm (g : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) : (∫ t, g t ∂ν) =
      (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ * ∫ t in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    dsimp only [ν]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hlen.le, smul_eq_mul]
  have hx : (∫ t, f t ∂ν) = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ t in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    dsimp only [ν]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hlen.le]
  rw [hx, hnorm] at hj
  have hb := mul_le_mul_of_nonneg_left hj hlen.le
  rw [← mul_assoc, mul_inv_cancel₀ hlen.ne', one_mul] at hb
  exact hb

private theorem exists_partition_index {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) :
    ∃ idx : PParabolic.FunctionSpaces.Evolution.Time b T → Option P.Cell, @Measurable _ _ _ ⊤ idx ∧
      ∀ t i, idx t = some i ↔ t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := by
  classical
  let _ : MeasurableSpace (Option P.Cell) := ⊤
  have hunique {t : PParabolic.FunctionSpaces.Evolution.Time b T} {i j : P.Cell} (hi : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) (hj : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P j) : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (P.disjoint hij) hi hj
  let idx : PParabolic.FunctionSpaces.Evolution.Time b T → Option P.Cell := fun t =>
    if h : ∃ i, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i then some h.choose else none
  have hsome (t : PParabolic.FunctionSpaces.Evolution.Time b T) (i : P.Cell) : idx t = some i ↔ t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := by
    dsimp only [idx]
    split_ifs with h
    · constructor
      · intro he
        have hj := Option.some.inj he
        exact hj ▸ h.choose_spec
      · intro hi
        exact congrArg some (hunique h.choose_spec hi)
    · simp only [false_iff]
      exact fun hi => h ⟨i,hi⟩
  have hnone (t : PParabolic.FunctionSpaces.Evolution.Time b T) : idx t = none ↔ ¬ ∃ i, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := by
    dsimp only [idx]
    split_ifs with h
    · simp only [false_iff, not_not]
      exact h
    · simp only [not_false_eq_true, h]
  refine ⟨idx, ?_, hsome⟩
  apply measurable_to_countable'
  intro i
  cases i with
  | none =>
    have heq : {t | idx t = none} = (⋃ j, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P j)ᶜ := by
      ext t
      simp only [hnone, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    change MeasurableSet {t | idx t = none}
    rw [heq]
    exact (MeasurableSet.iUnion fun j => ((PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.2.2 j).1).compl
  | some i =>
    have heq : {t | idx t = some i} = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := Set.ext fun t => hsome t i
    change MeasurableSet {t | idx t = some i}
    rw [heq]
    exact ((PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.2.2 i).1

private theorem exists_conditional_lp_operator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time b T))
    (_hm : m ≤ (Subtype.instMeasurableSpace : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time b T))) :
    ∃ E : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖E‖ ≤ 1 ∧ ∀ f : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (E f : PParabolic.FunctionSpaces.Evolution.Time b T → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[f | m] := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hp : 1 ≤ q := Fact.out
  let CE (f : Lp X q μ) : Lp X q μ := ((Lp.memLp f).condExp hp (m := m)).toLp (μ[f | m])
  have hCE (f : Lp X q μ) : (CE f : PParabolic.FunctionSpaces.Evolution.Time b T → X) =ᵐ[μ] μ[f | m] :=
    ((Lp.memLp f).condExp hp (m := m)).coeFn_toLp
  have hadd (f g : Lp X q μ) : CE (f+g) = CE f+CE g := by
    apply Lp.ext
    have hfg := condExp_congr_ae (m := m) (Lp.coeFn_add f g)
    have hsum := condExp_add ((Lp.memLp f).integrable hp) ((Lp.memLp g).integrable hp) m
    filter_upwards [hCE (f+g), hCE f, hCE g, Lp.coeFn_add (CE f) (CE g), hfg, hsum]
      with t ht hf hg hout hinput hsum
    exact ht.trans (hinput.trans (hsum.trans (by simpa only [Pi.add_apply] using (congrArg₂ (·+·) hf hg).symm.trans hout.symm)))
  have hsmul (c : ℝ) (f : Lp X q μ) : CE (c • f) = c • CE f := by
    apply Lp.ext
    have hinput := condExp_congr_ae (m := m) (Lp.coeFn_smul c f)
    have hmul := condExp_smul (μ := μ) c (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) m
    filter_upwards [hCE (c • f), hCE f, Lp.coeFn_smul c (CE f), hinput, hmul]
      with t ht hf hout hinput hmul
    exact ht.trans (hinput.trans (hmul.trans (by simpa only [Pi.smul_apply] using (congrArg (c • ·) hf).symm.trans hout.symm)))
  let A : Lp X q μ →ₗ[ℝ] Lp X q μ := {
    toFun := CE
    map_add' := hadd
    map_smul' := hsmul }
  have hbound (f : Lp X q μ) : ‖A f‖ ≤ 1*‖f‖ := by
    simp only [one_mul]
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    change eLpNorm (CE f : PParabolic.FunctionSpaces.Evolution.Time b T → X) q μ ≤ eLpNorm (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) q μ
    rw [eLpNorm_congr_ae (hCE f)]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  exact ⟨A.mkContinuous 1 hbound, A.mkContinuous_norm_le zero_le_one hbound, hCE⟩

private theorem exists_cell_operator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃ E : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖E‖ ≤ 1 ∧ ∀ (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) i,
        IntegrableOn (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
          E g t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i * ‖(PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T‖ ^ q.toReal ≤
          ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, ‖g s‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let _ : MeasurableSpace (Option P.Cell) := ⊤
  obtain ⟨idx, hi, hidx⟩ := exists_partition_index P
  let m := (⊤ : MeasurableSpace (Option P.Cell)).comap idx
  have hm : m ≤ (Subtype.instMeasurableSpace : MeasurableSpace (PParabolic.FunctionSpaces.Evolution.Time b T)) := by
    dsimp only [m]
    exact hi.comap_le
  obtain ⟨E,hE,hCE⟩ := exists_conditional_lp_operator (X := X) q m hm
  refine ⟨E,hE,?_⟩
  intro g i
  have hg : Integrable (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (Lp.memLp g).integrable Fact.out
  have hgeom := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.2.2 i
  have hσcell : MeasurableSet[m] (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) := by
    have heq : idx ⁻¹' {some i} = PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i := Set.ext fun t => hidx t i
    rw [← heq]
    exact (comap_measurable idx) (measurableSet_singleton _)
  have hfactor := (stronglyMeasurable_condExp (m := m) (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (f := (g : PParabolic.FunctionSpaces.Evolution.Time b T → X))).factorsThrough
  have hmean (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ht : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) :
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[g | m] t =
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hconst : (∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[g | m] s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i • (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[g | m] t := by
      calc
        _ = ∫ _ in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[g | m] t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
          setIntegral_congr_fun hgeom.1 fun s hs =>
            hfactor (((hidx s i).mpr hs).trans ((hidx t i).mpr ht).symm)
        _ = _ := by rw [setIntegral_const, hgeom.2.2]
    calc
      _ = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i • (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[g | m] t) := by
        rw [inv_smul_smul₀ hgeom.2.1.ne']
      _ = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)[g | m] s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by rw [hconst]
      _ = _ := congrArg (fun z : X => (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • z)
        (setIntegral_condExp (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (m := m) hm hg hσcell)
  refine ⟨hg.integrableOn, ?_, cell_moment_bound P q hq g (Lp.memLp g) i⟩
  filter_upwards [hCE g] with t ht hcell
  exact ht.trans (hmean t hcell)

private theorem length_le_mesh {b T : ℝ} {hbt : b < T} (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (i : P.Cell) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P := by
  have hb : BddAbove (range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P)) := ⟨T-b, by
    rintro x ⟨j,rfl⟩
    exact sub_le_sub (P.right j).property.2 (P.left j).property.1⟩
  exact le_csSup hb (mem_range_self i)

private theorem continuous_average_bounds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt)
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hE : ∀ (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i → E g t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (v : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hgv : (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖E g t-g t‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt v (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P).toNNReal) ∧
    ‖E g-g‖ ≤ (T-b)^(1/q.toReal) * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt v (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P).toNNReal := by
  let C := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt v (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P).toNNReal
  have hchar := (timeModulus_characterization hbt v).1 (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P).toNNReal
  have hmean : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ i, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
      E g t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := ae_all_iff.mpr (hE g)
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖E g t-g t‖ ≤ C := by
    filter_upwards [hgv,hmean,P.cover] with t ht hm htcell
    obtain ⟨i,hi⟩ := htcell
    have hgeom := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.2.2 i
    have hlen := hgeom.2.1
    have hbound : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, s ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
        ‖g s-v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ C := by
      filter_upwards [hgv] with s hs hsi
      rw [hs]
      apply hchar.2
      rw [Real.coe_toNNReal (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry P).2.1.le]
      apply le_trans _ (length_le_mesh P i)
      change |s.val-t.val| ≤ (P.right i).val-(P.left i).val
      rw [abs_le]
      constructor <;> linarith only [hsi.1, hsi.2, hi.1, hi.2]
    have hconst : (∫ _ in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i • v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by rw [setIntegral_const,hgeom.2.2]
    have hid : (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T - v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s-v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [integral_sub ((Lp.memLp g).integrable (Fact.out : 1 ≤ q)).integrableOn
        (integrable_const _).integrableOn,hconst,smul_sub,inv_smul_smul₀ hlen.ne']
    rw [hm i hi,ht,hid,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hlen.le)]
    have hb := norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _) hbound
    rw [hgeom.2.2] at hb
    calc
      _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ * (C*PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hlen.le)
      _ = C := by field_simp
  refine ⟨hpoint,?_⟩
  have hlp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖((E g-g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : PParabolic.FunctionSpaces.Evolution.Time b T → X) t‖ ≤ C := by
    filter_upwards [hpoint,Lp.coeFn_sub (E g) g] with t ht he
    rw [he]
    exact ht
  have hb := Lp.norm_le_of_ae_bound hchar.1 hlp
  have hmass : ((measureUnivNNReal (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) : ℝ≥0) : ℝ) = T-b := by
    change (PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ).toReal = T-b
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_pos.mpr hbt).le]
  simpa only [hmass,one_div] using hb

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃! E : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt →
        (Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      (∀ P, ‖E P‖ ≤ 1) ∧
      (∀ P (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) i,
        IntegrableOn (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
          E P g t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i * ‖(PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T‖ ^ q.toReal ≤
          ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, ‖g s‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ P (v : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
        ((g : PParabolic.FunctionSpaces.Evolution.Time b T → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖E P g t-g t‖ ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt v (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P).toNNReal) ∧
        ‖E P g-g‖ ≤ (T-b)^(1/q.toReal) * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt v (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh P).toNNReal) ∧
      (∀ P (g v : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)), ‖E P g-g‖ ≤ 2*‖g-v‖+‖E P v-v‖) ∧
      (∀ (ι : Type) (l : Filter ι) (P : ι → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt), Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)) l (𝓝 0) →
        ∀ g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), Tendsto (fun j => E (P j) g) l (𝓝 g)) := by
  choose E hnorm hcell using fun P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt => Wiener.Evolution.IntervalPartition.exists_cell_operator (X := X) P q hq
  have hcontinuous (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (v : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
      (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (hgv : (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :=
    Wiener.Evolution.IntervalPartition.continuous_average_bounds hbt P q (E P) (fun f i => (hcell P f i).2.1) v g hgv
  have htriangle (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt) (g v : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      ‖E P g-g‖ ≤ 2*‖g-v‖+‖E P v-v‖ := by
    have he : ‖E P (g-v)‖ ≤ ‖g-v‖ :=
      ((E P).le_opNorm (g-v)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnorm P) (norm_nonneg (g-v)))
    calc
      _ = ‖E P (g-v)+(E P v-v)+(v-g)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ (‖E P (g-v)‖+‖E P v-v‖)+‖v-g‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖g-v‖+‖E P v-v‖)+‖v-g‖ := add_le_add (add_le_add he le_rfl) le_rfl
      _ = _ := by rw [norm_sub_rev v g]; ring
  have hlimit (ι : Type) (l : Filter ι) (P : ι → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt)
      (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)) l (𝓝 0)) (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      Tendsto (fun j => E (P j) g) l (𝓝 g) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m,v,ψ,happ⟩ := Wiener.Evolution.IntervalPartition.exists_finite_rank_time_approximation hbt q hq
      (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (Lp.memLp g) (show 0 < ε/4 by positivity)
    let vC : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T,X) := ⟨fun t => ∑ i, ψ i t • v i,
      continuous_finsetSum _ fun i _ => (ψ i).continuous.smul continuous_const⟩
    let vf : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => vC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    obtain ⟨C,hC⟩ := (isCompact_range vC.continuous).isBounded.exists_norm_le
    have hvmem : MemLp vf q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      MemLp.of_bound (vC.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable C
        (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    let vLp : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hvmem.toLp vf
    have hclose : ‖g-vLp‖ < ε/4 := by
      calc
        _ = ‖vLp-g‖ := norm_sub_rev _ _
        _ = (eLpNorm (fun t => vf t-g t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
          rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub vLp g),
            eLpNorm_congr_ae (hvmem.coeFn_toLp.sub ae_eq_rfl)]
          rfl
        _ < _ := ENNReal.toReal_lt_of_lt_ofReal happ
    have hnn : Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)).toNNReal) l (𝓝 0) := by
      simpa only [Real.toNNReal_zero,Function.comp_def] using (continuous_real_toNNReal.tendsto 0).comp hmesh
    have hmod := (Wiener.Evolution.IntervalPartition.timeModulus_characterization hbt vC).2.comp hnn
    have hboundlim : Tendsto (fun j => (T-b)^(1/q.toReal)*
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.timeModulus hbt vC (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)).toNNReal) l (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply] using hmod.const_mul ((T-b)^(1/q.toReal))
    filter_upwards [hboundlim.eventually (gt_mem_nhds (half_pos hε))] with j hj
    rw [dist_eq_norm]
    have hb := (hcontinuous (P j) vC vLp hvmem.coeFn_toLp).2
    exact (htriangle (P j) g vLp).trans_lt (by linarith only [hb,hclose,hj])
  refine ⟨E,⟨hnorm,hcell,hcontinuous,htriangle,hlimit⟩,?_⟩
  intro F hF
  funext P
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  have he : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ i, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
      E P g t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    ae_all_iff.mpr fun i => (hcell P g i).2.1
  have hf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ i, t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
      F P g t = (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ • ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i, g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    ae_all_iff.mpr fun i => (hF.2.1 P g i).2.1
  filter_upwards [P.cover,he,hf] with t ht hE hF
  obtain ⟨i,hi⟩ := ht
  exact (hF i hi).trans (hE i hi).symm

private theorem mixed_section_norm_measurable
    {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup X]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q : ℝ≥0∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (G : α × β → X)
    (hG : AEStronglyMeasurable G (μ.prod ν)) :
    AEMeasurable (fun s => eLpNorm (fun t => G (t,s)) q μ) ν := by
  apply ((hG.enorm.pow_const q.toReal).lintegral_prod_left'.pow_const (1/q.toReal)).congr
  filter_upwards [hG.prodMk_right] with s hs
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hs).symm

private theorem mixed_integrable
    {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup X]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (G : α × β → X)
    (hG : AEStronglyMeasurable G (μ.prod ν))
    (hfinite : (∫⁻ s, eLpNorm (fun t => G (t,s)) q μ ∂ν) < ∞) :
    Integrable G (μ.prod ν) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hM := mixed_section_norm_measurable q hq0 hq G hG
  have hr : 1 ≤ q.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).mpr Fact.out
  have hc0 : 0 ≤ 1-1/q.toReal := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hr)).mpr hr)
  have hc : μ univ ^ (1-1/q.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hc0 (measure_ne_top μ univ)
  refine ⟨hG,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod_symm _ hG.enorm]
  calc
    _ ≤ ∫⁻ s, eLpNorm (fun t => G (t,s)) q μ * μ univ ^ (1-1/q.toReal) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hG.prodMk_right] with s hs
      simpa only [eLpNorm_one_eq_lintegral_eNorm hs, ENNReal.toReal_one, div_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ q) hs
    _ = (∫⁻ s, eLpNorm (fun t => G (t,s)) q μ ∂ν) * μ univ ^ (1-1/q.toReal) :=
      lintegral_mul_const'' _ hM
    _ < ∞ := ENNReal.mul_lt_top hfinite hc

private theorem truncated_minkowski
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : ℝ) (hp : 1 < p) (F : α × β → ℝ) (hF0 : ∀ z, 0 ≤ F z)
    (hF : Integrable F (μ.prod ν))
    (hsections : ∀ᵐ s ∂ν, MemLp (fun t => F (t,s)) (ENNReal.ofReal p) μ)
    (hM : Integrable (fun s => (eLpNorm (fun t => F (t,s)) (ENNReal.ofReal p) μ).toReal) ν)
    (N : ℝ) (hN : 0 < N) :
    (∫ x, (min (∫ s, F (x,s) ∂ν) N)^p ∂μ)^(1/p) ≤
      ∫ s, (eLpNorm (fun t => F (t,s)) (ENNReal.ofReal p) μ).toReal ∂ν := by
  let U : α → ℝ := fun x => ∫ s, F (x,s) ∂ν
  let f : α → ℝ := fun x => min (U x) N
  let w : α → ℝ := fun x => f x ^ (p-1)
  let I : ℝ := ∫ x, f x ^ p ∂μ
  let r := Real.conjExponent p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp
  have hu0 (x : α) : 0 ≤ U x := integral_nonneg fun s => hF0 (x,s)
  have hf0 (x : α) : 0 ≤ f x := le_min (hu0 x) hN.le
  have hfN (x : α) : f x ≤ N := min_le_right _ _
  have hfs : AEStronglyMeasurable f μ :=
    (show Continuous (fun x : ℝ => min x N) from continuous_id.min continuous_const).comp_aestronglyMeasurable
      hF.integral_prod_left.aestronglyMeasurable
  have hw0 (x : α) : 0 ≤ w x := Real.rpow_nonneg (hf0 x) _
  have hwN (x : α) : ‖w x‖ ≤ N^(p-1) := by
    rw [Real.norm_of_nonneg (hw0 x)]
    exact Real.rpow_le_rpow (hf0 x) (hfN x) (sub_pos.mpr hp).le
  have hws : AEStronglyMeasurable w μ :=
    (Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_aestronglyMeasurable hfs
  have hfmem : MemLp f (ENNReal.ofReal p) μ := MemLp.of_bound hfs N
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hf0 x)]; exact hfN x)
  have hwmem : MemLp w (ENNReal.ofReal r) μ := MemLp.of_bound hws _ (Eventually.of_forall hwN)
  have hIpow : Integrable (fun x => f x ^ p) μ := by
    have hi := hfmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have he (x : α) : ‖f x‖^(ENNReal.ofReal p).toReal = f x^p := by
      rw [ENNReal.toReal_ofReal hp0.le,Real.norm_of_nonneg (hf0 x)]
    simpa only [he] using hi
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p
  have hfwpow (x : α) : f x * w x = f x ^ p := by
    calc
      _ = f x ^ 1 * f x ^ (p-1) := by rw [Real.rpow_one]
      _ = f x ^ (1+(p-1)) := (Real.rpow_add_of_nonneg (hf0 x) zero_le_one (sub_pos.mpr hp).le).symm
      _ = _ := by congr 1; ring
  have hwpow (x : α) : w x ^ r = f x ^ p := by
    rw [← Real.rpow_mul (hf0 x),hpq.sub_one_mul_conj]
  have hfw : Integrable (fun x => f x*w x) μ := hIpow.congr (Eventually.of_forall fun x => (hfwpow x).symm)
  have huw : Integrable (fun x => U x*w x) μ := hF.integral_prod_left.mul_bdd hws (Eventually.of_forall hwN)
  have hprod : Integrable (fun z : α × β => F z*w z.1) (μ.prod ν) :=
    hF.mul_bdd hws.comp_fst (Eventually.of_forall fun z => hwN z.1)
  have hroot (s : β) (hs : MemLp (fun t => F (t,s)) (ENNReal.ofReal p) μ) :
      (∫ x, F (x,s)^p ∂μ)^(1/p) = (eLpNorm (fun x => F (x,s)) (ENNReal.ofReal p) μ).toReal := by
    have he := hs.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hnorm (x : α) : ‖F (x,s)‖ = F (x,s) := Real.norm_of_nonneg (hF0 _)
    simp_rw [ENNReal.toReal_ofReal hp0.le,hnorm] at he
    rw [he,ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hF0 (x,s)) p) _)]
    rw [one_div]
  have hinner : ∀ᵐ s ∂ν, (∫ x, F (x,s)*w x ∂μ) ≤
      (eLpNorm (fun x => F (x,s)) (ENNReal.ofReal p) μ).toReal * I^(1/r) := by
    filter_upwards [hsections] with s hs
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun x => hF0 (x,s)) (Eventually.of_forall hw0) hs hwmem
    simp_rw [hwpow] at hh
    rw [hroot s hs] at hh
    exact hh
  have hineq : I ≤ I^(1/r) * ∫ s, (eLpNorm (fun x => F (x,s)) (ENNReal.ofReal p) μ).toReal ∂ν := by
    calc
      _ = ∫ x, f x*w x ∂μ := by apply integral_congr_ae; exact Eventually.of_forall fun x => (hfwpow x).symm
      _ ≤ ∫ x, U x*w x ∂μ := integral_mono hfw huw fun x =>
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hw0 x)
      _ = ∫ x, ∫ s, F (x,s)*w x ∂ν ∂μ := by simp only [integral_mul_const,U]
      _ = ∫ s, ∫ x, F (x,s)*w x ∂μ ∂ν := integral_integral_swap hprod
      _ ≤ ∫ s, (eLpNorm (fun x => F (x,s)) (ENNReal.ofReal p) μ).toReal * I^(1/r) ∂ν :=
        integral_mono_ae hprod.integral_prod_right (hM.mul_const _) hinner
      _ = _ := by rw [integral_mul_const,mul_comm]
  by_cases hI : I = 0
  · change I^(1/p) ≤ _
    rw [hI,Real.zero_rpow (one_div_pos.mpr hp0).ne']
    exact integral_nonneg fun _ => ENNReal.toReal_nonneg
  · have hIp : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hI)
    have hrpow : 0 < I^(1/r) := Real.rpow_pos_of_pos hIp _
    have hdiv : I / I^(1/r) ≤
        ∫ s, (eLpNorm (fun t => F (t,s)) (ENNReal.ofReal p) μ).toReal ∂ν :=
      (div_le_iff₀ hrpow).mpr (by rw [mul_comm]; exact hineq)
    change I^(1/p) ≤ _
    calc
      _ = I^(1-1/r) := by congr 1; have := hpq.inv_add_inv_eq_one; simp only [one_div] at *; linarith only [this]
      _ = I / I^(1/r) := by rw [Real.rpow_sub hIp,Real.rpow_one]
      _ ≤ _ := hdiv

private theorem norm_integral_minkowski
    {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (G : α × β → X)
    (hG : AEStronglyMeasurable G (μ.prod ν))
    (hfinite : (∫⁻ s, eLpNorm (fun t => G (t,s)) q μ ∂ν) < ∞) :
    MemLp (fun t => ∫ s, G (t,s) ∂ν) q μ ∧
    eLpNorm (fun t => ∫ s, G (t,s) ∂ν) q μ ≤ ∫⁻ s, eLpNorm (fun t => G (t,s)) q μ ∂ν := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hi := mixed_integrable q hq G hG hfinite
  let M : β → ℝ≥0∞ := fun s => eLpNorm (fun t => G (t,s)) q μ
  have hM : AEMeasurable M ν := mixed_section_norm_measurable q hq0 hq G hG
  have hMf : ∀ᵐ s ∂ν, M s < ∞ := ae_lt_top' hM hfinite.ne
  have hMint : Integrable (fun s => (M s).toReal) ν := integrable_toReal_of_lintegral_ne_top hM hfinite.ne
  have hsections : ∀ᵐ s ∂ν, MemLp (fun t => G (t,s)) q μ := by
    exact hMf.mono fun _ hnorm => (memLp_iff_eLpNorm_of_ne_zero hq0).2 hnorm
  let U : α → ℝ := fun t => ∫ s, ‖G (t,s)‖ ∂ν
  have hU0 (t : α) : 0 ≤ U t := integral_nonneg fun s => norm_nonneg (G (t,s))
  have hUInt : Integrable U μ := hi.norm.integral_prod_left
  have hboundU : eLpNorm U q μ ≤ ∫⁻ s, M s ∂ν := by
    by_cases hq1 : q = 1
    · subst q
      have hnU (t : α) : ‖U t‖ = U t := Real.norm_of_nonneg (hU0 t)
      rw [eLpNorm_one_eq_lintegral_eNorm hUInt.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hUInt]
      simp_rw [hnU]
      have he : (∫ t, U t ∂μ) = (∫⁻ s, M s ∂ν).toReal := by
        calc
          _ = ∫ s, ∫ t, ‖G (t,s)‖ ∂μ ∂ν := integral_integral_swap hi.norm
          _ = ∫ s, (M s).toReal ∂ν := by
            apply integral_congr_ae
            filter_upwards [hG.prodMk_right] with s hs
            change (∫ t, ‖G (t,s)‖ ∂μ) = (eLpNorm (fun t => G (t,s)) 1 μ).toReal
            rw [eLpNorm_one_eq_lintegral_eNorm hs]
            exact integral_norm_eq_lintegral_eNorm hs
          _ = _ := integral_toReal hM hMf
      rw [he,ENNReal.ofReal_toReal hfinite.ne]
    · have hrle : 1 ≤ q.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).mpr Fact.out
      have hreq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq
      have hrne : q.toReal ≠ 1 := by
        intro he
        apply hq1
        rw [← hreq,he,ENNReal.ofReal_one]
      have hr : 1 < q.toReal := lt_of_le_of_ne hrle (Ne.symm hrne)
      let f : ℕ → α → ℝ := fun n t => min (U t) ((n:ℝ)+1)
      have hf0 (n : ℕ) (t : α) : 0 ≤ f n t := le_min (hU0 t) (by positivity)
      have hfs (n : ℕ) : AEStronglyMeasurable (f n) μ :=
        (show Continuous (fun x : ℝ => min x ((n:ℝ)+1)) from continuous_id.min continuous_const).comp_aestronglyMeasurable
          hUInt.aestronglyMeasurable
      have hfmem (n : ℕ) : MemLp (f n) q μ := MemLp.of_bound (hfs n) ((n:ℝ)+1)
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hf0 n t)]; exact min_le_right _ _)
      have hFsections : ∀ᵐ s ∂ν, MemLp (fun t => ‖G (t,s)‖) (ENNReal.ofReal q.toReal) μ := by
        rw [hreq]
        exact hsections.mono fun s hs => hs.norm
      have hMeq : (fun s => (eLpNorm (fun t => ‖G (t,s)‖)
          (ENNReal.ofReal q.toReal) μ).toReal) =ᵐ[ν] fun s => (M s).toReal := by
        filter_upwards [hG.prodMk_right] with s hs
        rw [hreq, eLpNorm_norm _ hs]
      have hFM := hMint.congr hMeq.symm
      have htrunc (n : ℕ) : (∫ t, f n t ^ q.toReal ∂μ)^(1/q.toReal) ≤ ∫ s, (M s).toReal ∂ν := by
        rw [← integral_congr_ae hMeq]
        exact truncated_minkowski q.toReal hr
          (fun z : α × β => ‖G z‖) (fun z => norm_nonneg (G z)) hi.norm
          hFsections hFM ((n:ℝ)+1) (by positivity)
      have hfnorm (n : ℕ) : eLpNorm (f n) q μ ≤ ENNReal.ofReal (∫ s, (M s).toReal ∂ν) := by
        have he := (hfmem n).eLpNorm_eq_integral_rpow_norm hq0 hq
        have hn (t : α) : ‖f n t‖ = f n t := Real.norm_of_nonneg (hf0 n t)
        simp_rw [hn] at he
        rw [he]
        exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using htrunc n)
      have hlim (t : α) : Tendsto (fun n => f n t) atTop (𝓝 (U t)) := by
        have ht : ∀ᶠ n : ℕ in atTop, U t ≤ (n:ℝ)+1 :=
          ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
            (eventually_ge_atTop (U t))).mono fun n hn => hn.trans (le_add_of_nonneg_right zero_le_one)
        apply tendsto_const_nhds.congr'
        filter_upwards [ht] with n hn
        exact (min_eq_left hn).symm
      calc
        _ ≤ atTop.liminf (fun n => eLpNorm (f n) q μ) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm hfs U hUInt.aestronglyMeasurable (Eventually.of_forall hlim)
        _ ≤ atTop.liminf (fun _ : ℕ => ENNReal.ofReal (∫ s, (M s).toReal ∂ν)) :=
          liminf_le_liminf (Eventually.of_forall hfnorm)
        _ = ENNReal.ofReal (∫ s, (M s).toReal ∂ν) := liminf_const _
        _ = _ := by rw [integral_toReal hM hMf,ENNReal.ofReal_toReal hfinite.ne]
  have hbound : eLpNorm (fun t => ∫ s, G (t,s) ∂ν) q μ ≤ ∫⁻ s, M s ∂ν := by
    apply le_trans _ hboundU
    apply eLpNorm_mono hi.integral_prod_left.aestronglyMeasurable
    intro t
    rw [Real.norm_of_nonneg (hU0 t)]
    exact norm_integral_le_integral_norm _
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hq0).2 (hbound.trans_lt hfinite), hbound⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.bochner_minkowski
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T h : ℝ} (_hbt : b < T) (hh : 0 < h)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (G : PParabolic.FunctionSpaces.Evolution.Time b T × PParabolic.FunctionSpaces.Evolution.Time 0 h → X)
    (hG : AEStronglyMeasurable G ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)))
    (hfinite : (∫⁻ s, eLpNorm (fun t => G (t,s)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) < ∞) :
    MemLp (fun t => h⁻¹ • ∫ s, G (t,s) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun s => G (t,s)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) ∧
    eLpNorm (fun t => h⁻¹ • ∫ s, G (t,s) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ s, eLpNorm (fun t => G (t,s)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h := by
  have hc := Wiener.Evolution.IntervalPartition.norm_integral_minkowski q hq G hG hfinite
  have hi := Wiener.Evolution.IntervalPartition.mixed_integrable q hq G hG hfinite
  refine ⟨hc.1.const_smul h⁻¹,hi.prod_right_ae,?_⟩
  change eLpNorm (h⁻¹ • (fun t => ∫ s, G (t,s) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal (inv_nonneg.mpr hh.le)]
  exact mul_le_mul le_rfl hc.2 bot_le bot_le

end Wiener.Evolution.IntervalPartition

namespace PParabolic.FunctionSpaces.Internal.Evolution

/-- Choose the
contractive finite-cell mean operators on every finite interval partition;
for every finite exponent at least one, these operators converge strongly
along every family whose mesh tends to zero. -/
@[expose] noncomputable def intervalAverageOperatorFamily
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt →
      (Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
        Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
  Classical.choose
    (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
      (X := X) hbt q hqfin).exists


/-- The chosen
finite-cell mean family has norm at most one, agrees almost everywhere on
each cell with the literal Bochner cell mean, and converges strongly for
every finite partition family whose mesh tends to zero. -/
theorem intervalAverageOperatorFamily_spec
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqfin : q ≠ ∞) :
    (∀ P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt,
      ‖intervalAverageOperatorFamily (X := X) hbt q hqfin P‖ ≤ 1) ∧
    (∀ (P : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt)
      (g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (i : P.Cell),
      IntegrableOn (g : PParabolic.FunctionSpaces.Evolution.Time b T → X)
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i →
          intervalAverageOperatorFamily (X := X) hbt q hqfin P g t =
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ •
              ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i,
                g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i *
          ‖(PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length P i)⁻¹ •
            ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i,
              g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T‖ ^ q.toReal ≤
        ∫ s in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell P i,
          ‖g s‖ ^ q.toReal ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ (ι : Type) (l : Filter ι)
      (P : ι → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt),
      Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j))
        l (𝓝 0) →
      ∀ g : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        Tendsto (fun j => intervalAverageOperatorFamily (X := X) hbt q hqfin (P j) g) l (𝓝 g)) := by
  have hspec := Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
      (X := X) hbt q hqfin).exists
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2⟩


end PParabolic.FunctionSpaces.Internal.Evolution

end

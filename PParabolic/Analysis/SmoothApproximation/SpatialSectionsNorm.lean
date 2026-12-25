/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.EpsilonYoung
public import PParabolic.Analysis.UniformBoundInterpolation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import PParabolic.Analysis.QuadraticMidpointCauchy
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Measure Set Filter TopologicalSpace
open scoped ENNReal Topology symmDiff
namespace Wiener

/-- Measurable product sets give strongly measurable indicator sections on finite spatial sets. -/
private theorem stronglyMeasurable_indicator_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {M : Set α} (hM : MeasurableSet M) (hMfin : μ M ≠ ∞) (c : E)
    {s : Set (α × β)} (hs : MeasurableSet s) :
    StronglyMeasurable (fun t : β =>
      indicatorConstLp (μ := μ) q (hM.inter (measurable_prodMk_right (y := t) hs))
        (ne_top_of_le_ne_top hMfin (measure_mono inter_subset_left)) c) := by
  classical
  let R (A : Set (α × β)) (t : β) := M ∩ (fun x => (x, t)) ⁻¹' A
  have hm (A : Set (α × β)) (hA : MeasurableSet A) (t : β) : MeasurableSet (R A t) :=
    hM.inter (measurable_prodMk_right (y := t) hA)
  have hfin (A : Set (α × β)) (t : β) : μ (R A t) ≠ ∞ :=
    ne_top_of_le_ne_top hMfin (measure_mono inter_subset_left)
  let J (A : Set (α × β)) (hA : MeasurableSet A) (t : β) :=
    indicatorConstLp (μ := μ) q (hm A hA t) (hfin A t) c
  have hcoe (A : Set (α × β)) (hA : MeasurableSet A) (t : β) :
      (J A hA t : α → E) =ᵐ[μ] (R A t).indicator (fun _ => c) :=
    indicatorConstLp_coeFn
  have hzero : J ∅ MeasurableSet.empty = 0 := by
    funext t
    apply Lp.ext
    filter_upwards [hcoe ∅ MeasurableSet.empty t, Lp.coeFn_zero E q μ] with x hx h0
    change (J ∅ MeasurableSet.empty t : α → E) x = (0 : Lp E q μ) x
    rw [hx, h0]
    simp [R]
  change StronglyMeasurable (J s hs)
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    rw [hzero]
    exact stronglyMeasurable_const
  | basic _ hrect =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hrect
    let V := indicatorConstLp (μ := μ) q (hM.inter hA)
      (ne_top_of_le_ne_top hMfin (measure_mono inter_subset_left)) c
    have he : J (A ×ˢ B) (hA.prod hB) = B.indicator (fun _ => V) := by
      funext t
      by_cases ht : t ∈ B
      · rw [indicator_of_mem ht]
        apply Lp.ext
        filter_upwards [hcoe _ (hA.prod hB) t,
          (indicatorConstLp_coeFn : (V : α → E) =ᵐ[μ] (M ∩ A).indicator (fun _ => c))]
          with x hx hy
        rw [hx, hy]
        have he : R (A ×ˢ B) t = M ∩ A := by ext y; simp [R, ht]
        rw [he]
      · rw [indicator_of_notMem ht]
        apply Lp.ext
        filter_upwards [hcoe _ (hA.prod hB) t, Lp.coeFn_zero E q μ] with x hx hy
        rw [hx, hy]
        apply indicator_of_notMem
        exact fun hx => ht hx.2.2
    rw [he]
    exact stronglyMeasurable_const.indicator hB
  | compl A hA ih =>
    let V := indicatorConstLp (μ := μ) q hM hMfin c
    have he : J Aᶜ hA.compl = fun t => V - J A hA t := by
      funext t
      apply Lp.ext
      filter_upwards [hcoe _ hA.compl t, Lp.coeFn_sub V (J A hA t),
        (indicatorConstLp_coeFn : (V : α → E) =ᵐ[μ] M.indicator (fun _ => c)), hcoe _ hA t] with x hx hd hm hxA
      rw [hx, hd, Pi.sub_apply, hm, hxA]
      by_cases hxM : x ∈ M <;> by_cases ht : (x, t) ∈ A <;>
        simp [R, hxM, ht]
    rw [he]
    exact stronglyMeasurable_const.sub ih
  | iUnion f hf hfm ih =>
    let B (n : ℕ) := ⋃ i < n, f i
    have hB (n : ℕ) : MeasurableSet (B n) := MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => hfm _
    have hBsm (n : ℕ) : StronglyMeasurable (J (B n) (hB n)) := by
      induction n with
      | zero =>
        have he (t : β) : J (B 0) (hB 0) t = 0 := by
          apply Lp.ext
          filter_upwards [hcoe _ (hB 0) t, Lp.coeFn_zero E q μ] with x hx h0
          rw [hx, h0]
          simp [R, B]
        simpa only [funext he] using (stronglyMeasurable_const (b := (0 : Lp E q μ)))
      | succ n ihn =>
        have hsu : B (n + 1) = B n ∪ f n := by
          ext x
          simp only [B, mem_iUnion, mem_union]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            · exact Or.inl ⟨i, hi, hx⟩
            · exact Or.inr hx
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, hi.trans (Nat.lt_succ_self _), hx⟩
            · exact ⟨n, Nat.lt_succ_self _, hx⟩
        have hdis (t : β) : Disjoint (R (B n) t) (R (f n) t) := by
          refine disjoint_left.2 fun x hx hx' => ?_
          obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
          obtain ⟨hi, hxi⟩ := mem_iUnion.1 hi
          exact disjoint_left.1 (hf (Nat.ne_of_lt hi)) hxi hx'.2
        have he : J (B (n + 1)) (hB (n + 1)) =
            fun t => J (B n) (hB n) t + J (f n) (hfm n) t := by
          funext t
          simp only [J, hsu]
          have heq : R (B n ∪ f n) t = R (B n) t ∪ R (f n) t := by
            simp only [R, preimage_union, inter_union_distrib_left]
          simp only [heq]
          exact indicatorConstLp_disjoint_union _ _ _ _ (hdis t) _
        rw [he]
        exact ihn.add (ih n)
    have hlim (t : β) : Tendsto (fun n => J (B n) (hB n) t) atTop
        (𝓝 (J (⋃ i, f i) (MeasurableSet.iUnion hfm) t)) := by
      have hsub (n : ℕ) : R (B n) t ⊆ R (⋃ i, f i) t := by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
        obtain ⟨_, hxi⟩ := mem_iUnion.1 hi
        exact ⟨hx.1, mem_iUnion.2 ⟨i, hxi⟩⟩
      have hmeasure : Tendsto (fun n => μ (R (B n) t)) atTop (𝓝 (μ (R (⋃ i, f i) t))) := by
        have heq : (⋃ n, R (B n) t) = R (⋃ i, f i) t := by
          apply Subset.antisymm (iUnion_subset hsub)
          intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
          exact mem_iUnion.2 ⟨i + 1, hx.1, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨Nat.lt_succ_self i, hi⟩⟩⟩
        rw [← heq]
        apply tendsto_measure_iUnion_atTop
        intro n m hnm x hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
        obtain ⟨hi, hxi⟩ := mem_iUnion.1 hi
        exact ⟨hx.1, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi.trans_le hnm, hxi⟩⟩⟩
      apply tendsto_indicatorConstLp_set hq
      have he (n : ℕ) : μ (R (B n) t ∆ R (⋃ i, f i) t) =
          μ (R (⋃ i, f i) t) - μ (R (B n) t) := by
        rw [symmDiff_comm, symmDiff_of_ge (hsub n),
          measure_sdiff (hsub n) (hm _ (hB n) t).nullMeasurableSet (hfin _ t)]
      simp_rw [he]
      simpa only [tsub_self] using ENNReal.Tendsto.sub
        (tendsto_const_nhds (x := μ (R (⋃ i, f i) t))) hmeasure (Or.inl (hfin _ t))
    exact stronglyMeasurable_of_tendsto _ hBsm (tendsto_pi_nhds.2 hlim)

/-- Simple approximations give measurable Lp sections on each finite spatial set. -/
private theorem aeStronglyMeasurable_sections_on_finite_set
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {M : Set α} (hM : MeasurableSet M) (hMfin : μ M ≠ ∞)
    {U : α × β → E} (hU : StronglyMeasurable U) (W : β → Lp E q μ)
    (hsec : ∀ᵐ t ∂ν, (W t : α → E) =ᵐ[μ] M.indicator (fun x => U (x,t))) :
    AEStronglyMeasurable W ν := by
  classical
  borelize E
  let R := range U ∪ {0}
  letI : SeparableSpace R := hU.separableSpace_range_union_singleton
  have h0 : (0 : E) ∈ R := by simp [R]
  let S n := SimpleFunc.approxOn U hU.measurable R 0 h0 n
  let A (n : ℕ) (c : E) (t : β) := M ∩ (fun x => (x,t)) ⁻¹' (S n ⁻¹' {c})
  have hAm (n : ℕ) (c : E) (t : β) : MeasurableSet (A n c t) :=
    hM.inter (measurable_prodMk_right ((S n).measurableSet_fiber c))
  have hAf (n : ℕ) (c : E) (t : β) : μ (A n c t) ≠ ∞ :=
    ne_top_of_le_ne_top hMfin (measure_mono inter_subset_left)
  let Y (n : ℕ) (c : E) (t : β) := indicatorConstLp (μ := μ) q (hAm n c t) (hAf n c t) c
  let V (n : ℕ) (t : β) := ∑ c ∈ (S n).range, Y n c t
  have hVm (n : ℕ) : StronglyMeasurable (V n) := by
    exact Finset.stronglyMeasurable_fun_sum _ fun c _ =>
      stronglyMeasurable_indicator_sections hq hM hMfin c ((S n).measurableSet_fiber c)
  have hVco (n : ℕ) (t : β) :
      (V n t : α → E) =ᵐ[μ] M.indicator (fun x => S n (x,t)) := by
    have hcy (c : E) : (Y n c t : α → E) =ᵐ[μ] (A n c t).indicator (fun _ => c) :=
      indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_fun_finsetSum (S n).range (Y n · t),
      ((S n).range.eventually_all.2 fun c _ => hcy c)] with x hx hy
    change (V n t : α → E) x = _
    rw [hx]
    refine (Finset.sum_congr rfl hy).trans ?_
    by_cases h : x ∈ M
    · rw [indicator_of_mem h, Finset.sum_eq_single (S n (x,t))]
      · simp [A, h]
      · intro c _ hc
        exact indicator_of_notMem (s := A n c t) (fun hx => hc hx.2.symm) _
      · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
    · rw [indicator_of_notMem h]
      exact Finset.sum_eq_zero fun c _ => indicator_of_notMem (s := A n c t) (fun hx => h hx.1) _
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hVm n).aestronglyMeasurable)
  filter_upwards [hsec] with t ht
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  have hnorm (n : ℕ) :
      eLpNorm ((V n t : α → E) - (W t : α → E)) q μ =
        eLpNorm (fun x => S n (x,t) - U (x,t)) q (μ.restrict M) := by
    rw [eLpNorm_congr_ae ((hVco n t).sub ht)]
    have he : M.indicator (fun x => S n (x,t)) - M.indicator (fun x => U (x,t)) =
        M.indicator (fun x => S n (x,t) - U (x,t)) := by
      funext x
      by_cases hx : x ∈ M <;> simp [hx, Pi.sub_apply]
    rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hM.nullMeasurableSet]
  simp only [hnorm]
  have hmem : MemLp (fun x => U (x,t)) q (μ.restrict M) :=
    (memLp_indicator_iff_restrict hM.nullMeasurableSet).1 ((Lp.memLp (W t)).ae_eq ht)
  let F : α → E := fun x => U (x,t)
  have hFm : Measurable F := hU.measurable.comp measurable_prodMk_right
  have hRa (x : α) : F x ∈ closure R :=
    subset_closure (Or.inl ⟨(x,t), rfl⟩)
  have happrox := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hFm h0 hq
    (Eventually.of_forall hRa) (by simpa only [sub_zero] using hmem.eLpNorm_lt_top)
  convert happrox using 1
  funext n
  apply congrArg (fun f : α → E => eLpNorm f q (μ.restrict M))
  funext x
  have hcomp := SimpleFunc.approxOn_comp hU.measurable (measurable_prodMk_right (y := t)) h0 n
  exact congrArg (fun v : SimpleFunc α E => v x - F x) hcomp.symm

private theorem lp_ae_zero_off_sigmaFiniteSet
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [SFinite μ] {q : ℝ≥0∞} (hq : q ≠ ∞) (w : Lp E q μ) :
    ∀ᵐ x ∂μ, x ∉ μ.sigmaFiniteSet → w x = 0 := by
  obtain ⟨s, hs, hz, hsf⟩ := (Lp.memLp w).aefinStronglyMeasurable hq |>.exists_set_sigmaFinite
  let ρ := μ.restrict μ.sigmaFiniteSetᶜ
  have hzρ (i : ℕ) : ρ (s ∩ spanningSets (μ.restrict s) i) = 0 := by
    rcases restrict_compl_sigmaFiniteSet_eq_zero_or_top μ (s ∩ spanningSets (μ.restrict s) i) with h | h
    · exact h
    · have hfin : ρ (s ∩ spanningSets (μ.restrict s) i) < ∞ := by
        apply lt_of_le_of_lt (Measure.restrict_le_self _)
        rw [inter_comm, ← Measure.restrict_apply' hs]
        exact measure_spanningSets_lt_top _ _
      exact (hfin.ne h).elim
  have hsρ : ρ s = 0 := by
    have he : s = ⋃ i, s ∩ spanningSets (μ.restrict s) i := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [he, measure_iUnion_null hzρ]
  have h₁ : ∀ᵐ x ∂μ, x ∉ s → w x = 0 := (ae_restrict_iff' hs.compl).1 hz
  have h₂ : ∀ᵐ x ∂μ, x ∉ μ.sigmaFiniteSet → x ∉ s := by
    apply (ae_restrict_iff' (measurableSet_sigmaFiniteSet (μ := μ)).compl).1
    exact (ae_iff.2 (by simpa [ρ] using hsρ) : ∀ᵐ x ∂ρ, x ∉ s)
  filter_upwards [h₁, h₂] with x hx hy hx'
  exact hx (hy hx')

/-- Joint strong measurability and almost everywhere Lp sections give a Bochner profile. -/
private theorem aeStronglyMeasurable_lp_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {U : α × β → E} (hU : AEStronglyMeasurable U (μ.prod ν)) (W : β → Lp E q μ)
    (hsec : ∀ᵐ t ∂ν, (W t : α → E) =ᵐ[μ] fun x => U (x,t)) :
    AEStronglyMeasurable W ν := by
  let σ := μ.sigmaFiniteSet
  have hσ : MeasurableSet σ := measurableSet_sigmaFiniteSet
  let M (n : ℕ) := σ ∩ spanningSets (μ.restrict σ) n
  have hM (n : ℕ) : MeasurableSet (M n) := hσ.inter (measurableSet_spanningSets _ _)
  have hMf (n : ℕ) : μ (M n) ≠ ∞ := by
    change μ (σ ∩ spanningSets (μ.restrict σ) n) ≠ ∞
    rw [inter_comm, ← Measure.restrict_apply' hσ]
    exact (measure_spanningSets_lt_top _ _).ne
  let V (n : ℕ) (t : β) := ((Lp.memLp (W t)).indicator (hM n).nullMeasurableSet).toLp
    ((M n).indicator (W t : α → E))
  have hV (n : ℕ) (t : β) : (V n t : α → E) =ᵐ[μ] (M n).indicator (W t : α → E) :=
    MemLp.coeFn_toLp _
  have hVm (n : ℕ) : AEStronglyMeasurable (V n) ν := by
    apply aeStronglyMeasurable_sections_on_finite_set hq (hM n) (hMf n) hU.stronglyMeasurable_mk
    have heq : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, U (x,t) = hU.mk U (x,t) :=
      ae_ae_of_ae_prod ((measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hU.ae_eq_mk)
    filter_upwards [hsec, heq] with t ht he
    refine (hV n t).trans ?_
    filter_upwards [ht, he] with x hx hxe
    by_cases h : x ∈ M n <;> simp [h, hx, hxe]
  apply aestronglyMeasurable_of_tendsto_ae atTop hVm
  refine Eventually.of_forall fun t => ?_
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  let w : α → E := W t
  let F (n : ℕ) (x : α) := ‖(M n).indicator w x - w x‖ₑ ^ q.toReal
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hqp : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hw : AEStronglyMeasurable w μ := Lp.aestronglyMeasurable (W t)
  have hFm (n : ℕ) : AEMeasurable (F n) μ :=
    (((hw.indicator (hM n)).sub hw).eNorm.pow_const q.toReal)
  have hbound (n : ℕ) : F n ≤ᵐ[μ] fun x => ‖w x‖ₑ ^ q.toReal := by
    filter_upwards with x
    by_cases hx : x ∈ M n <;> simp [F, hx, ENNReal.zero_rpow_of_pos hqp]
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [lp_ae_zero_off_sigmaFiniteSet hq (W t)] with x hx
    by_cases hs : x ∈ σ
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (show x ∈ ⋃ i, spanningSets (μ.restrict σ) i by
        rw [iUnion_spanningSets]; trivial)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      have hm : x ∈ M n := ⟨hs, monotone_spanningSets _ hn hk⟩
      simp [F, hm, ENNReal.zero_rpow_of_pos hqp]
    · have hzero : w x = 0 := hx hs
      have he (n : ℕ) : F n x = 0 := by
        by_cases hm : x ∈ M n <;> simp [F, hm, hzero, ENNReal.zero_rpow_of_pos hqp]
      simpa only [he] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hi := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq (Lp.memLp (W t)).eLpNorm_lt_top
  have hconv := tendsto_lintegral_of_dominated_convergence' _ hFm hbound hi.ne hpoint
  have hnorm (n : ℕ) : eLpNorm ((V n t : α → E) - (W t : α → E)) q μ =
      (∫⁻ x, F n x ∂μ) ^ (1 / q.toReal) := by
    rw [eLpNorm_congr_ae ((hV n t).sub EventuallyEq.rfl),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq ((hw.indicator (hM n)).sub hw)]
    rfl
  simp only [hnorm]
  simpa only [lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqp)] using
    hconv.ennrpow_const (1 / q.toReal)

theorem _root_.PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {U : α × β → E} (hU : AEStronglyMeasurable U (μ.prod ν))
    (W : β → Lp E q μ)
    (hsec : ∀ᵐ t ∂ν, (W t : α → E) =ᵐ[μ] fun x => U (x,t)) :
    eLpNorm U q (μ.prod ν) = eLpNorm W q ν := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hW := aeStronglyMeasurable_lp_sections hq hU W hsec
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hU,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hW]
  apply congrArg (fun z : ℝ≥0∞ => z^(1/q.toReal))
  rw [lintegral_prod_symm _ (hU.enorm.pow_const q.toReal)]
  apply lintegral_congr_ae
  filter_upwards [hsec] with t ht
  have he : ‖W t‖ₑ = eLpNorm (fun x => U (x,t)) q μ :=
    (Lp.enorm_def (W t)).trans (eLpNorm_congr_ae ht)
  rw [he, eLpNorm_eq_eLpNorm' hq0 hq ((Lp.aestronglyMeasurable (W t)).congr ht)]
  exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hqpos

private theorem memLp_prod_of_Lp_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {U : α × β → E} (hU : AEStronglyMeasurable U (μ.prod ν))
    {W : β → Lp E q μ} (hW : MemLp W q ν)
    (hsec : ∀ᵐ t ∂ν, (W t : α → E) =ᵐ[μ] fun x => U (x,t)) :
    MemLp U q (μ.prod ν) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  apply (memLp_iff_eLpNorm_of_ne_zero hq0).2
  rw [PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections hq hU W hsec]
  exact hW.eLpNorm_lt_top

end Wiener
end

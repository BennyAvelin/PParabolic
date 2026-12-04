/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.BoundedSuperposition
namespace Wiener
end Wiener

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- Integrating bounded spatially continuous slices against a finite time
measure preserves spatial continuity. Exceptional time slices may be discarded. -/
private theorem continuousOn_integral_of_ae_continuous_slices
    {X : Type*} [PseudoMetricSpace X] (D : Set X) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : X → α → ℝ) (M : ℝ)
    (hmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M)
    (hcont : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D) :
    ContinuousOn (fun x => ∫ s, f x s ∂μ) D := by
  intro x hx
  have hD : ∀ᶠ y in 𝓝[D] x, y ∈ D := self_mem_nhdsWithin
  have hm : ∀ᶠ y in 𝓝[D] x, AEStronglyMeasurable (f y) μ :=
    hD.mono fun y hy => hmeas y hy
  have hb : ∀ᶠ y in 𝓝[D] x, ∀ᵐ s ∂μ, ‖f y s‖ ≤ M :=
    hD.mono fun y hy => hbound y hy
  have hl : ∀ᵐ s ∂μ, Tendsto (fun y => f y s) (𝓝[D] x) (𝓝 (f x s)) :=
    hcont.mono fun _ hs => hs.continuousWithinAt hx
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    hm hb (integrable_const M) hl
end Wiener
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener
/-- Spatial continuity and a uniform time Lipschitz bound imply joint continuity. -/
private theorem continuousOn_prod_of_spatial_and_time_lipschitz
    {X : Type*} [PseudoMetricSpace X] (D : Set X) (I : Set ℝ)
    (f : X → ℝ → ℝ) (C : ℝ)
    (hspace : ∀ t ∈ I, ContinuousOn (fun x => f x t) D)
    (htime : ∀ x ∈ D, ∀ t ∈ I, ∀ s ∈ I, ‖f x t - f x s‖ ≤ C * ‖t-s‖) :
    ContinuousOn (fun z : X × ℝ => f z.1 z.2) (D ×ˢ I) := by
  intro z hz
  have hzset : ∀ᶠ w in 𝓝[D ×ˢ I] z, w ∈ D ×ˢ I := self_mem_nhdsWithin
  have hproj : Tendsto Prod.fst (𝓝[D ×ˢ I] z) (𝓝[D] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hzset.mono fun _ hw => hw.1⟩
  have hs0 : Tendsto (fun x => f x z.2) (𝓝[D] z.1) (𝓝 (f z.1 z.2)) :=
    hspace z.2 hz.2 z.1 hz.1
  have hs := hs0.comp hproj
  have ht : Tendsto (fun w : X × ℝ => C * ‖w.2 - z.2‖)
      (𝓝[D ×ˢ I] z) (𝓝 0) := by
    have hsnd : Tendsto (fun w : X × ℝ => w.2) (𝓝[D ×ˢ I] z) (𝓝 z.2) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := hsnd.sub_const z.2
    simpa only [sub_self, norm_zero, mul_zero] using h.norm.const_mul C
  have ht0 : Tendsto (fun w : X × ℝ => f w.1 w.2 - f w.1 z.2)
      (𝓝[D ×ˢ I] z) (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [hzset] with w hw
    exact htime w.1 hw.1 w.2 hw.2 z.2 hz.2
  have h := ht0.add hs
  change Tendsto (fun w : X × ℝ => f w.1 w.2) (𝓝[D ×ˢ I] z) (𝓝 (f z.1 z.2))
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using h
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- A bounded family of almost-everywhere continuous spatial slices has a
jointly continuous future integral against an atomless finite time measure. -/
private theorem continuousOn_future_integral_of_ae_continuous_slices
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (f : X → ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M)
    (hcont : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D) :
    ContinuousOn (fun z : X × ℝ => ∫ s in Ioi z.2, f z.1 s ∂μ) (D ×ˢ univ) := by
  intro z hz
  have hzset : ∀ᶠ w in 𝓝[D ×ˢ univ] z, w.1 ∈ D :=
    (show ∀ᶠ w in 𝓝[D ×ˢ univ] z, w ∈ D ×ˢ univ from self_mem_nhdsWithin).mono
      (fun _ hw => hw.1)
  have hproj : Tendsto Prod.fst (𝓝[D ×ˢ univ] z) (𝓝[D] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hzset⟩
  have ht : Tendsto (fun w : X × ℝ => w.2) (𝓝[D ×ˢ univ] z) (𝓝 z.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let F : (X × ℝ) → ℝ → ℝ := fun w => (Ioi w.2).indicator (f w.1)
  have hm : ∀ᶠ w in 𝓝[D ×ˢ univ] z, AEStronglyMeasurable (F w) μ :=
    hzset.mono fun w hw => (hmeas w.1 hw).indicator measurableSet_Ioi
  have hb : ∀ᶠ w in 𝓝[D ×ˢ univ] z, ∀ᵐ s ∂μ, ‖F w s‖ ≤ M := by
    filter_upwards [hzset] with w hw
    filter_upwards [hbound w.1 hw] with s hs
    by_cases h : s ∈ Ioi w.2
    · simpa only [F, indicator_of_mem h] using hs
    · simpa only [F, indicator_of_notMem h, norm_zero] using hM
  have hne : ∀ᵐ s ∂μ, s ≠ z.2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using (measure_singleton z.2 : μ {z.2} = 0)
  have hl : ∀ᵐ s ∂μ, Tendsto (fun w => F w s) (𝓝[D ×ˢ univ] z) (𝓝 (F z s)) := by
    filter_upwards [hcont,hne] with s hs hsz
    have hs0 : Tendsto (fun x => f x s) (𝓝[D] z.1) (𝓝 (f z.1 s)) := hs z.1 hz.1
    have hsp : Tendsto (fun w : X × ℝ => f w.1 s)
        (𝓝[D ×ˢ univ] z) (𝓝 (f z.1 s)) := hs0.comp hproj
    rcases lt_or_gt_of_ne hsz with hlt | hgt
    · have he : ∀ᶠ w in 𝓝[D ×ˢ univ] z, s < w.2 := ht.eventually (eventually_gt_nhds hlt)
      have heq : (fun w : X × ℝ => F w s) =ᶠ[𝓝[D ×ˢ univ] z] fun _ => 0 := by
        filter_upwards [he] with w hw
        exact indicator_of_notMem (show s ∉ Ioi w.2 from not_lt_of_ge hw.le) _
      have hz0 : F z s = 0 := indicator_of_notMem (not_lt_of_ge hlt.le) _
      rw [hz0]
      exact tendsto_const_nhds.congr' heq.symm
    · have he : ∀ᶠ w in 𝓝[D ×ˢ univ] z, w.2 < s := ht.eventually (eventually_lt_nhds hgt)
      have heq : (fun w : X × ℝ => F w s) =ᶠ[𝓝[D ×ˢ univ] z] fun w => f w.1 s := by
        filter_upwards [he] with w hw
        exact indicator_of_mem hw _
      have hz1 : F z s = f z.1 s := indicator_of_mem hgt _
      rw [hz1]
      exact hsp.congr' heq.symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    hm hb (integrable_const M) hl
  change Tendsto (fun w : X × ℝ => ∫ s in Ioi w.2, f w.1 s ∂μ)
    (𝓝[D ×ˢ univ] z) (𝓝 (∫ s in Ioi z.2, f z.1 s ∂μ))
  simpa only [F, integral_indicator measurableSet_Ioi] using h
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- A dominated family of almost-everywhere continuous spatial slices has a
jointly continuous future integral against an atomless time measure. -/
theorem _root_.PParabolic.Analysis.Internal.continuousOn_future_integral_of_dominated_ae_continuous_slices
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (μ : Measure ℝ) [NullSingletonClass μ]
    (f : X → ℝ → ℝ) (M : ℝ → ℝ) (hM : ∀ᵐ s ∂μ, 0 ≤ M s) (hMi : Integrable M μ)
    (hmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M s)
    (hcont : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D) :
    ContinuousOn (fun z : X × ℝ => ∫ s in Ioi z.2, f z.1 s ∂μ) (D ×ˢ univ) := by
  intro z hz
  have hzset : ∀ᶠ w in 𝓝[D ×ˢ univ] z, w.1 ∈ D :=
    (show ∀ᶠ w in 𝓝[D ×ˢ univ] z, w ∈ D ×ˢ univ from self_mem_nhdsWithin).mono
      (fun _ hw => hw.1)
  have hproj : Tendsto Prod.fst (𝓝[D ×ˢ univ] z) (𝓝[D] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hzset⟩
  have ht : Tendsto (fun w : X × ℝ => w.2) (𝓝[D ×ˢ univ] z) (𝓝 z.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let F : (X × ℝ) → ℝ → ℝ := fun w => (Ioi w.2).indicator (f w.1)
  have hm : ∀ᶠ w in 𝓝[D ×ˢ univ] z, AEStronglyMeasurable (F w) μ :=
    hzset.mono fun w hw => (hmeas w.1 hw).indicator measurableSet_Ioi
  have hb : ∀ᶠ w in 𝓝[D ×ˢ univ] z, ∀ᵐ s ∂μ, ‖F w s‖ ≤ M s := by
    filter_upwards [hzset] with w hw
    filter_upwards [hbound w.1 hw, hM] with s hs hMs
    by_cases h : s ∈ Ioi w.2
    · simpa only [F, indicator_of_mem h] using hs
    · simpa only [F, indicator_of_notMem h, norm_zero] using hMs
  have hne : ∀ᵐ s ∂μ, s ≠ z.2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using (measure_singleton z.2 : μ {z.2} = 0)
  have hl : ∀ᵐ s ∂μ, Tendsto (fun w => F w s) (𝓝[D ×ˢ univ] z) (𝓝 (F z s)) := by
    filter_upwards [hcont,hne] with s hs hsz
    have hs0 : Tendsto (fun x => f x s) (𝓝[D] z.1) (𝓝 (f z.1 s)) := hs z.1 hz.1
    have hsp : Tendsto (fun w : X × ℝ => f w.1 s)
        (𝓝[D ×ˢ univ] z) (𝓝 (f z.1 s)) := hs0.comp hproj
    rcases lt_or_gt_of_ne hsz with hlt | hgt
    · have he : ∀ᶠ w in 𝓝[D ×ˢ univ] z, s < w.2 := ht.eventually (eventually_gt_nhds hlt)
      have heq : (fun w : X × ℝ => F w s) =ᶠ[𝓝[D ×ˢ univ] z] fun _ => 0 := by
        filter_upwards [he] with w hw
        exact indicator_of_notMem (show s ∉ Ioi w.2 from not_lt_of_ge hw.le) _
      have hz0 : F z s = 0 := indicator_of_notMem (not_lt_of_ge hlt.le) _
      rw [hz0]
      exact tendsto_const_nhds.congr' heq.symm
    · have he : ∀ᶠ w in 𝓝[D ×ˢ univ] z, w.2 < s := ht.eventually (eventually_lt_nhds hgt)
      have heq : (fun w : X × ℝ => F w s) =ᶠ[𝓝[D ×ˢ univ] z] fun w => f w.1 s := by
        filter_upwards [he] with w hw
        exact indicator_of_mem hw _
      have hz1 : F z s = f z.1 s := indicator_of_mem hgt _
      rw [hz1]
      exact hsp.congr' heq.symm
  have h := tendsto_integral_filter_of_dominated_convergence M
    hm hb hMi hl
  change Tendsto (fun w : X × ℝ => ∫ s in Ioi w.2, f w.1 s ∂μ)
    (𝓝[D ×ˢ univ] z) (𝓝 (∫ s in Ioi z.2, f z.1 s ∂μ))
  simpa only [F, integral_indicator measurableSet_Ioi] using h
end Wiener
end

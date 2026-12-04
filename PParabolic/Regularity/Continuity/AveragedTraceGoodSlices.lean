/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import PParabolic.Analysis.Euclidean
public import PParabolic.Regularity.Entropy.Estimate.TraceContinuity
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Regularity

/-- The source discrepancy: the extended `L¹` norm, equal to infinity when the slice
is not integrable. -/
@[expose] noncomputable def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) : ℝ≥0∞ := by
  classical
  exact if Integrable g μ then ENNReal.ofReal (∫ x, |g x| ∂μ) else ∞

private theorem extendedL1Norm_eq_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (hg : AEStronglyMeasurable g μ) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm μ g = ∫⁻ x, ‖g x‖ₑ ∂μ := by
  classical
  by_cases hi : Integrable g μ
  · have hfinite : (∫⁻ x, ‖g x‖ₑ ∂μ) < ∞ :=
      hasFiniteIntegral_iff_enorm.mp hi.2
    have hreal : (∫ x, |g x| ∂μ) = (∫⁻ x, ‖g x‖ₑ ∂μ).toReal := by
      simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_enorm hg
    unfold PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm
    rw [if_pos hi, hreal, ENNReal.ofReal_toReal (ne_of_lt hfinite)]
  · have hnot : ¬ (∫⁻ x, ‖g x‖ₑ ∂μ) < ∞ := by
      intro hfin
      exact hi ⟨hg, hasFiniteIntegral_iff_enorm.mpr hfin⟩
    have htop : (∫⁻ x, ‖g x‖ₑ ∂μ) = ∞ := top_unique (le_of_not_gt hnot)
    simp [PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm, hi, htop]

/-- The source Markov estimate on one actual integrable slice. -/
private theorem trace_slice_level_estimate {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f u : α → ℝ) (M θ : ℝ)
    (hM : 0 < M) (_hθ : 0 < θ) (hf : Integrable f μ) (hu : Integrable u μ)
    (hshare : θ * μ.real univ ≤ μ.real {x | M ≤ f x})
    (hdist : (∫ x, |u x - f x| ∂μ) < θ * M * μ.real univ / 4) :
    μ.real {x | M ≤ f x ∧ u x ≤ M/2} ≤
        2 * (∫ x, |u x-f x| ∂μ) / M ∧
      2 * (∫ x, |u x-f x| ∂μ) / M < θ * μ.real univ / 2 ∧
      θ / 2 * μ.real univ ≤ μ.real {x | M/2 < u x} := by
  let B : Set α := {x | M ≤ f x ∧ u x ≤ M/2}
  let H : Set α := {x | M/2 < u x}
  let g : α → ℝ := fun x => |u x-f x| / (M/2)
  have hMh : 0 < M/2 := by positivity
  have hg : Integrable g μ := (hu.sub hf).abs.div_const _
  have hB : μ B ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    apply hg.measure_le_integral (Filter.Eventually.of_forall fun x => div_nonneg (abs_nonneg _) hMh.le)
    intro x hx
    apply (le_div_iff₀ hMh).2
    have hfx := hx.1
    have hux := hx.2
    have hab := neg_le_abs (u x-f x)
    linarith
  have hBreal : μ.real B ≤ (∫ x, |u x - f x| ∂μ) / (M/2) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    dsimp [g] at hh
    rw [integral_div, ENNReal.toReal_ofReal] at hh
    · exact hh
    · apply div_nonneg _ hMh.le
      exact integral_nonneg (fun x => abs_nonneg _)
  have hsubset : {x | M ≤ f x} ⊆ B ∪ H := by
    intro x hx
    by_cases hu' : M/2 < u x
    · exact Or.inr hu'
    · exact Or.inl ⟨hx, le_of_not_gt hu'⟩
  have hsum : μ.real {x | M ≤ f x} ≤ μ.real B + μ.real H :=
    (measureReal_mono hsubset).trans (measureReal_union_le B H)
  have hbmul := (le_div_iff₀ hMh).1 hBreal
  have hD : μ.real B * (M/2) < θ * M * μ.real univ / 4 := lt_of_le_of_lt hbmul hdist
  have hmark : μ.real B ≤ 2 * (∫ x, |u x-f x| ∂μ) / M := by
    calc
      μ.real B ≤ (∫ x, |u x-f x| ∂μ) / (M/2) := hBreal
      _ = 2 * (∫ x, |u x-f x| ∂μ) / M := by ring
  have hscaled : (∫ x, |u x-f x| ∂μ) / M < θ * μ.real univ / 4 := by
    apply (div_lt_iff₀ hM).2
    nlinarith [hdist]
  have hmarkStrict : 2 * (∫ x, |u x-f x| ∂μ) / M < θ * μ.real univ / 2 := by
    rw [show 2 * (∫ x, |u x-f x| ∂μ) / M =
      2 * ((∫ x, |u x-f x| ∂μ) / M) by ring]
    nlinarith
  have hfinal : θ / 2 * μ.real univ ≤ μ.real H := by
    nlinarith
  exact ⟨hmark, hmarkStrict, hfinal⟩

/-- An averaged right trace supplies an actual good time arbitrarily near the initial time. -/
private theorem averaged_trace_select {s h : ℝ} (hh : 0 < h) (G : Set ℝ)
    (d : ℝ → ℝ≥0∞) (hd : AEMeasurable d (volume.restrict (Ioo s (s+h))))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)), t ∈ G)
    (htrace : Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ t in Ioo s (s+r), d t) (𝓝[>] 0) (𝓝 0)) :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ r t,
      0 < r ∧ r < h ∧ r < δ ∧
      (ENNReal.ofReal r)⁻¹ * (∫⁻ t in Ioo s (s+r), d t) < ENNReal.ofReal ε ∧
      t ∈ G ∧ s < t ∧ t < s+r ∧ d t < ENNReal.ofReal ε := by
  intro δ ε hδ hε
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (ENNReal.ofReal r)⁻¹ * (∫⁻ t in Ioo s (s+r), d t) < ENNReal.ofReal ε :=
    htrace.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε))
  have hevent' := eventually_nhdsWithin_iff.mp hevent
  obtain ⟨R, hR, hRprop⟩ := Metric.eventually_nhds_iff.mp hevent'
  let r := min R (min h δ) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; have := min_le_left R (min h δ); linarith
  have hrh : r < h := by dsimp [r]; have := (min_le_right R (min h δ)).trans (min_le_left h δ); linarith
  have hrδ : r < δ := by dsimp [r]; have := (min_le_right R (min h δ)).trans (min_le_right h δ); linarith
  have havg := hRprop (y := r) (by simpa [Real.dist_eq, abs_of_pos hr] using hrR) hr
  let μ := volume.restrict (Ioo s (s+r))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : μ ≠ 0 := by
    intro heq
    have hz : μ univ = 0 := by rw [heq]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, show s+r-s = r by ring] at hz
    exact (ENNReal.ofReal_ne_zero_iff.mpr hr) hz
  have hsub : Ioo s (s+r) ⊆ Ioo s (s+h) := Ioo_subset_Ioo_right (by linarith)
  have hμle : μ ≤ volume.restrict (Ioo s (s+h)) := Measure.restrict_mono hsub le_rfl
  have hgood : ∀ᵐ t ∂μ, t ∈ Ioo s (s+r) ∧ t ∈ G :=
    (ae_restrict_mem measurableSet_Ioo).and (hG.filter_mono (ae_mono hμle))
  have hnull : μ {t | ¬(t ∈ Ioo s (s+r) ∧ t ∈ G)} = 0 := ae_iff.mp hgood
  obtain ⟨t, ht, hdt⟩ := exists_notMem_null_le_laverage hμ (hd.mono_measure hμle) hnull
  have ht' : t ∈ Ioo s (s+r) ∧ t ∈ G := by simpa only [mem_ofPred_eq, not_not] using ht
  have hmass : μ univ = ENNReal.ofReal r := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, show s+r-s = r by ring]
  have hdt' : d t < ENNReal.ofReal ε := by
    apply lt_of_le_of_lt hdt
    simpa only [laverage_eq, hmass, ENNReal.div_eq_inv_mul] using havg
  exact ⟨r, t, hr, hrh, hrδ, havg, ht'.2, ht'.1.1, by linarith [ht'.1.2], hdt'⟩

/-- Choose decreasing good times with both a fixed error bound and vanishing discrepancy. -/
private theorem averaged_trace_sequence {s h c : ℝ} (hh : 0 < h) (hc : 0 < c)
    (G : Set ℝ) (d : ℝ → ℝ≥0∞)
    (hd : AEMeasurable d (volume.restrict (Ioo s (s+h))))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)), t ∈ G)
    (htrace : Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ t in Ioo s (s+r), d t) (𝓝[>] 0) (𝓝 0)) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ i, t i ∈ G ∧ s < t i ∧ t i < s+h ∧ d (t i) < ENNReal.ofReal c) ∧
      Tendsto (fun i => d (t i)) atTop (𝓝 0) ∧
      (∃ r : ℕ → ℝ, ∀ i, 0 < r i ∧ r i < h ∧ r i < 1 / ((i : ℝ)+1) ∧
        (0 < i → r i < t (i-1)-s) ∧
        (ENNReal.ofReal (r i))⁻¹ * (∫⁻ t in Ioo s (s+r i), d t) < ENNReal.ofReal c ∧
        t i ∈ G ∧ s < t i ∧ t i < s+r i ∧ d (t i) < ENNReal.ofReal c ∧
          d (t i) < ENNReal.ofReal (1 / ((i : ℝ)+1))) ∧
      AEMeasurable d (volume.restrict (Ioo s (s+h))) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ρ < h ∧
        ∀ᵐ τ ∂volume.restrict (Ioo s (s+ρ)), d τ < ∞) := by
  classical
  let X := {t : ℝ // s < t}
  have hstep (i : ℕ) (t : X) : ∃ z : ℝ × X,
      0 < z.1 ∧ z.1 < h ∧ z.1 < 1 / ((i : ℝ)+1) ∧
      z.1 < t.val-s ∧
      (ENNReal.ofReal z.1)⁻¹ * (∫⁻ τ in Ioo s (s+z.1), d τ) < ENNReal.ofReal c ∧
      z.2.val ∈ G ∧ s < z.2.val ∧ z.2.val < s+z.1 ∧
      d z.2.val < ENNReal.ofReal c ∧ d z.2.val < ENNReal.ofReal (1 / ((i : ℝ)+1)) := by
    have hi : 0 < 1 / ((i : ℝ)+1) := by positivity
    let δ := min (t.val - s) (min h (1 / ((i : ℝ)+1)))
    let ε := min c (1 / ((i : ℝ)+1))
    have hδ : 0 < δ := by dsimp [δ]; exact lt_min (sub_pos.mpr t.property) (lt_min hh hi)
    have hε : 0 < ε := by dsimp [ε]; exact lt_min hc hi
    obtain ⟨r,z,hr,hrh,hrδ,havg,hzG,hzs,hzr,hzε⟩ :=
      averaged_trace_select hh G d hd hG htrace δ ε hδ hε
    refine ⟨(r,⟨z,hzs⟩), hr, hrh, ?_, ?_, ?_, hzG, hzs, ?_, ?_, ?_⟩
    · have hx := (min_le_right (t.val-s) (min h (1/((i:ℝ)+1)))).trans
        (min_le_right h (1/((i:ℝ)+1)))
      dsimp [δ] at hrδ
      linarith
    · have hx := min_le_left (t.val-s) (min h (1/((i:ℝ)+1)))
      dsimp [δ] at hrδ
      linarith
    · exact lt_of_lt_of_le havg (ENNReal.ofReal_mono (min_le_left c _))
    · exact hzr
    · exact lt_of_lt_of_le hzε (ENNReal.ofReal_mono (min_le_left c _))
    · exact lt_of_lt_of_le hzε (ENNReal.ofReal_mono (min_le_right c _))
  let step : ℕ → X → ℝ × X := fun i t => Classical.choose (hstep i t)
  have hstep_spec (i : ℕ) (t : X) := Classical.choose_spec (hstep i t)
  have hstep_eq (i : ℕ) (x : X) : step i x = Classical.choose (hstep i x) := rfl
  let v : ℕ → X := Nat.rec ⟨s+h, by linarith⟩ (fun i t => (step i t).2)
  let r : ℕ → ℝ := fun i => (step i (v i)).1
  let t : ℕ → ℝ := fun i => (v (i+1)).val
  have hv (i : ℕ) : (v (i+1)).val ∈ G ∧ (v (i+1)).val < (v i).val ∧
      (v (i+1)).val < s+h ∧ (v (i+1)).val-s < 1/((i:ℝ)+1) ∧
      d (v (i+1)).val < ENNReal.ofReal c ∧
      d (v (i+1)).val < ENNReal.ofReal (1/((i:ℝ)+1)) := by
    have hs := hstep_spec i (v i)
    rw [← hstep_eq i (v i)] at hs
    rcases hs with ⟨_,hrh,hsmall,hrprev,_,hG,hleft,hinside,hdc,hdi⟩
    exact ⟨hG, by linarith [hinside, hrprev], by linarith [hinside, hrh],
      by linarith [hinside, hsmall], hdc, hdi⟩
  have hanti : StrictAnti t := by
    apply strictAnti_nat_of_succ_lt
    intro i
    exact (hv (i+1)).2.1
  have hz : Tendsto (fun i : ℕ => t i-s) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => sub_nonneg.mpr (v (i+1)).property.le)
      (fun i => (hv i).2.2.2.1.le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto t atTop (𝓝 s) := by
    have hh' := (show Tendsto (fun _ : ℕ => s) atTop (𝓝 s) from tendsto_const_nhds).add hz
    simpa only [add_sub_cancel, add_zero] using hh'
  have hdlim : Tendsto (fun i => d (t i)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    have hzero : Tendsto (fun i : ℕ => ENNReal.ofReal (1/((i:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0))
    filter_upwards [hzero.eventually (eventually_lt_nhds hε)] with i hi
    exact ((hv i).2.2.2.2.2.le).trans hi.le
  have hradius : ∀ i, 0 < r i ∧ r i < h ∧ r i < 1 / ((i : ℝ)+1) ∧
      (0 < i → r i < t (i-1)-s) ∧
      (ENNReal.ofReal (r i))⁻¹ * (∫⁻ τ in Ioo s (s+r i), d τ) < ENNReal.ofReal c ∧
      t i ∈ G ∧ s < t i ∧ t i < s+r i ∧ d (t i) < ENNReal.ofReal c ∧
        d (t i) < ENNReal.ofReal (1 / ((i : ℝ)+1)) := by
    intro i
    have hs := hstep_spec i (v i)
    rw [← hstep_eq i (v i)] at hs
    rcases hs with ⟨hpos,hh',hsmall,hprev,havg,hG,hleft,hinside,hdc,hdi⟩
    have hti : t i = (step i (v i)).2.val := by
      change (v (i+1)).val = (step i (v i)).2.val
      rfl
    have hri : r i = (step i (v i)).1 := rfl
    have hprev' : 0 < i → r i < t (i-1)-s := by
      intro hi
      have htm : i-1+1 = i := by omega
      have htime : t (i-1) = (v i).val := by
        change (v (i-1+1)).val = (v i).val
        rw [htm]
      change (step i (v i)).1 < t (i-1)-s
      rw [htime]
      exact hprev
    refine ⟨?_, ?_, ?_, hprev', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hri] using hpos
    · simpa [hri] using hh'
    · simpa [hri] using hsmall
    · simpa [hri] using havg
    · simpa [hti] using hG
    · simpa [hti] using hleft
    · simpa [hti] using hinside
    · simpa [hti] using hdc
    · simpa [hti] using hdi
  refine ⟨t,hanti,ht,?_,hdlim,?_,hd,?_⟩
  · intro i
    exact ⟨(hv i).1, (v (i+1)).property, (hv i).2.2.1, (hv i).2.2.2.2.1⟩
  · exact ⟨r,hradius⟩
  · rcases hradius 0 with ⟨hr0,_,_,_,havg0,_,_,_,_,_⟩
    let μ0 := volume.restrict (Ioo s (s+r 0))
    have hLfinite : (∫⁻ τ in Ioo s (s+r 0), d τ) < ∞ := by
      by_contra hnot
      have hLtop : (∫⁻ τ in Ioo s (s+r 0), d τ) = ∞ := top_unique (le_of_not_gt hnot)
      have hcoef : (ENNReal.ofReal (r 0))⁻¹ ≠ 0 := by
        apply ENNReal.inv_ne_zero.mpr
        exact ENNReal.ofReal_ne_top
      have hbad := havg0
      rw [hLtop, ENNReal.mul_top hcoef] at hbad
      exact (not_lt_of_ge le_top) hbad
    have hr0h : r 0 < h := (hradius 0).2.1
    have hsub0 : Ioo s (s+r 0) ⊆ Ioo s (s+h) := Ioo_subset_Ioo_right (by linarith)
    have hμle0 : μ0 ≤ volume.restrict (Ioo s (s+h)) := Measure.restrict_mono hsub0 le_rfl
    have hd0 : AEMeasurable d μ0 := hd.mono_measure hμle0
    have hrepfinite : (∫⁻ τ, AEMeasurable.mk d hd0 τ ∂μ0) < ∞ := by
      rw [← MeasureTheory.lintegral_congr_ae hd0.ae_eq_mk]
      exact hLfinite
    have haeRep := MeasureTheory.ae_lt_top hd0.measurable_mk (ne_of_lt hrepfinite)
    have haeD : ∀ᵐ τ ∂μ0, d τ < ∞ := by
      filter_upwards [hd0.ae_eq_mk, haeRep] with τ hEq htop
      rw [hEq]
      exact htop
    exact ⟨r 0, hr0, (hradius 0).2.1, haeD⟩

/-- The full source trace lemma, for any finite spatial measure. -/
private theorem good_slices_of_averaged_L1_trace {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s h M θ : ℝ) (G : Set ℝ)
    (u : X × ℝ → ℝ) (f : X → ℝ) (hh : 0 < h) (hM : 0 < M)
    (hθ : 0 < θ) (_hθ1 : θ < 1) (hμ : 0 < μ.real univ)
    (hf : Integrable f μ)
    (hu : AEStronglyMeasurable u (μ.prod (volume.restrict (Ioo s (s+h)))))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)), t ∈ G)
    (hshare : θ * μ.real univ ≤ μ.real {x | M ≤ f x})
    (htrace : Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t) - f x‖ₑ ∂μ)
      (𝓝[>] 0) (𝓝 0)) :
    (let d : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖u (x,t)-f x‖ₑ ∂μ;
      AEMeasurable d (volume.restrict (Ioo s (s+h))) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ρ < h ∧
        ∀ᵐ τ ∂volume.restrict (Ioo s (s+ρ)), d τ < ∞) ∧
      (∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ i, t i ∈ G ∧ s < t i ∧ t i < s+h ∧
        Integrable (fun x => u (x,t i)) μ ∧
        (∫ x, |u (x,t i)-f x| ∂μ) < θ*M*μ.real univ/4 ∧
        (∀ x, M ≤ f x → u (x,t i) ≤ M/2 →
          M/2 ≤ |u (x,t i)-f x|) ∧
        μ.real {x | M ≤ f x ∧ u (x,t i) ≤ M/2} ≤
          2 * (∫ x, |u (x,t i)-f x| ∂μ) / M ∧
        2 * (∫ x, |u (x,t i)-f x| ∂μ) / M < θ*μ.real univ/2 ∧
        θ / 2 * μ.real univ ≤ μ.real {x | M/2 < u (x,t i)}) ∧
      Tendsto (fun i => ∫⁻ x, ‖u (x,t i)-f x‖ₑ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, |u (x,t i)-f x| ∂μ) atTop (𝓝 0) ∧
      (∃ r : ℕ → ℝ, ∀ i, 0 < r i ∧ r i < h ∧ r i < 1 / ((i : ℝ)+1) ∧
        (0 < i → r i < t (i-1)-s) ∧
        (ENNReal.ofReal (r i))⁻¹ * (∫⁻ τ in Ioo s (s+r i), d τ) <
          ENNReal.ofReal (θ*M*μ.real univ/4) ∧
        t i ∈ G ∧ s < t i ∧ t i < s+r i ∧
        d (t i) < ENNReal.ofReal (θ*M*μ.real univ/4)))) ∧
    ((∀ᵐ z ∂μ.prod (volume.restrict (Ioo s (s+h))), 0 ≤ u z) →
      (∀ᵐ x ∂μ, 0 ≤ f x) ∧
      (∫ x, max (-f x) 0 ∂μ) = 0 ∧
      ∃ v : ℕ → ℝ, StrictAnti v ∧ Tendsto v atTop (𝓝 s) ∧
        (∀ i, v i ∈ G ∧ s < v i ∧ v i < s+h ∧
          Integrable (fun x => u (x,v i)) μ ∧
          (∫ x, |u (x,v i)-f x| ∂μ) < θ*M*μ.real univ/4 ∧
          (∀ x, M ≤ f x → u (x,v i) ≤ M/2 →
            M/2 ≤ |u (x,v i)-f x|) ∧
          μ.real {x | M ≤ f x ∧ u (x,v i) ≤ M/2} ≤
            2 * (∫ x, |u (x,v i)-f x| ∂μ) / M ∧
          2 * (∫ x, |u (x,v i)-f x| ∂μ) / M < θ*μ.real univ/2 ∧
          θ / 2 * μ.real univ ≤ μ.real {x | M/2 < u (x,v i)} ∧
          (∀ᵐ x ∂μ, 0 ≤ u (x,v i)) ∧
          (∀ᵐ x ∂μ, max (-f x) 0 ≤ |f x-u (x,v i)|)) ∧
        Tendsto (fun i => ∫⁻ x, ‖u (x,v i)-f x‖ₑ ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x, |u (x,v i)-f x| ∂μ) atTop (𝓝 0)) := by
  let ν := volume.restrict (Ioo s (s+h))
  let d : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖u (x,t)-f x‖ₑ ∂μ
  have hdiff : AEStronglyMeasurable (fun z : X × ℝ => u z-f z.1) (μ.prod ν) :=
    hu.sub hf.aestronglyMeasurable.comp_fst
  have hd : AEMeasurable d ν := hdiff.enorm.lintegral_prod_left'
  have hsm : ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x => u (x,t)-f x) μ := hdiff.prodMk_right
  let S : Set ℝ := {t | t ∈ G ∧ AEStronglyMeasurable (fun x => u (x,t)-f x) μ}
  have hS : ∀ᵐ t ∂ν, t ∈ S := hG.and hsm
  have hc : 0 < θ*M*μ.real univ/4 := by positivity
  have hslice (t : ℝ) (ht : t ∈ S) (hdt : d t < ∞) :
      Integrable (fun x => u (x,t)) μ ∧
      (∫ x, |u (x,t)-f x| ∂μ) = (d t).toReal := by
    have hdi : Integrable (fun x => u (x,t)-f x) μ :=
      ⟨ht.2, hasFiniteIntegral_iff_enorm.mpr hdt⟩
    have hui : Integrable (fun x => u (x,t)) μ := by
      have heq : ((fun x => u (x,t)-f x) + f) = (fun x => u (x,t)) := by
        funext x
        simp only [Pi.add_apply, sub_add_cancel]
      rw [← heq]
      exact hdi.add hf
    refine ⟨hui, ?_⟩
    simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_enorm ht.2
  have hseq := averaged_trace_sequence hh hc S d hd hS htrace
  obtain ⟨t, htanti, httend, htg, htd, hrseq, hdmeas, hdfinite⟩ := hseq
  have hnormt : Tendsto (fun i => ∫ x, |u (x,t i)-f x| ∂μ) atTop (𝓝 0) := by
    have htReal := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp htd
    have heq : (fun i => ∫ x, |u (x,t i)-f x| ∂μ) = (fun i => (d (t i)).toReal) := by
      funext i
      have hi := htg i
      exact (hslice (t i) hi.1 (lt_of_lt_of_le hi.2.2.2 le_top)).2
    rw [heq]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using htReal
  constructor
  · refine ⟨hdmeas, hdfinite, t, htanti, httend, ?_, htd, hnormt, ?_⟩
    · intro i
      have hi := htg i
      have hfinite : d (t i) < ∞ := lt_of_lt_of_le hi.2.2.2 le_top
      have hsi := hslice (t i) hi.1 hfinite
      have hsmall : (d (t i)).toReal < θ*M*μ.real univ/4 := by
        have h := (ENNReal.toReal_lt_toReal hfinite.ne ENNReal.ofReal_ne_top).2 hi.2.2.2
        simpa only [ENNReal.toReal_ofReal hc.le] using h
      have hpoint : ∀ x, M ≤ f x → u (x,t i) ≤ M/2 →
          M/2 ≤ |u (x,t i)-f x| := by
        intro x hfx hux
        have hdiff : M/2 ≤ f x-u (x,t i) := by linarith
        nlinarith [neg_le_abs (u (x,t i)-f x)]
      rcases trace_slice_level_estimate μ f (fun x => u (x,t i)) M θ hM hθ hf hsi.1
        hshare (by rw [hsi.2]; exact hsmall) with ⟨hmark,hmarkStrict,hsharei⟩
      exact ⟨hi.1.1, hi.2.1, hi.2.2.1, hsi.1,
        (by rw [hsi.2]; exact hsmall), hpoint, hmark, hmarkStrict, hsharei⟩
    · rcases hrseq with ⟨r,hrspec⟩
      refine ⟨r, ?_⟩
      intro i
      rcases hrspec i with ⟨hri,hrih,hri1,hprev,havg,hgi,hsi,hinside,hdi,_⟩
      exact ⟨hri,hrih,hri1,hprev,havg,hgi.1,hsi,hinside,hdi⟩
  · intro hnon
    have hnsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ u (x,t) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hnon)
    let S' : Set ℝ := {t | t ∈ S ∧ ∀ᵐ x ∂μ, 0 ≤ u (x,t)}
    have hS' : ∀ᵐ t ∂ν, t ∈ S' := hS.and hnsec
    obtain ⟨v, hva, hvt, hvg, hvd, _, _, _⟩ := averaged_trace_sequence hh hc S' d hd hS' htrace
    have hvi : ∀ i, Integrable (fun x => u (x,v i)) μ := by
      intro i
      have hv := hvg i
      exact (hslice (v i) hv.1.1 (lt_of_lt_of_le hv.2.2.2 le_top)).1
    have hnorm : Tendsto (fun i => ∫ x, |u (x,v i)-f x| ∂μ) atTop (𝓝 0) := by
      have hvreal := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hvd
      have heq : (fun i => ∫ x, |u (x,v i)-f x| ∂μ) = (fun i => (d (v i)).toReal) := by
        funext i
        have hv := hvg i
        exact (hslice (v i) hv.1.1 (lt_of_lt_of_le hv.2.2.2 le_top)).2
      rw [heq]
      simpa only [ENNReal.toReal_zero, Function.comp_def] using hvreal
    have hfnon := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.nonneg_of_tendsto_L1 hf
      (Filter.Eventually.of_forall hvi) (Filter.Eventually.of_forall fun i => (hvg i).1.2) hnorm
    have hzero : (fun x => max (-f x) 0) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hfnon] with x hx
      rw [max_eq_right (neg_nonpos.mpr hx)]
    have hfminus : (∫ x, max (-f x) 0 ∂μ) = 0 := by
      calc
        _ = ∫ x, (0 : ℝ) ∂μ := integral_congr_ae hzero
        _ = 0 := by simp
    refine ⟨hfnon, hfminus, v, hva, hvt, ?_, hvd, hnorm⟩
    intro i
    have hv := hvg i
    have hfinite : d (v i) < ∞ := lt_of_lt_of_le hv.2.2.2 le_top
    have hsi := hslice (v i) hv.1.1 hfinite
    have hsmall : (d (v i)).toReal < θ*M*μ.real univ/4 := by
      have he := (ENNReal.toReal_lt_toReal hfinite.ne ENNReal.ofReal_ne_top).2 hv.2.2.2
      simpa only [ENNReal.toReal_ofReal hc.le] using he
    have hpoint : ∀ᵐ x ∂μ, max (-f x) 0 ≤ |f x-u (x,v i)| := by
      filter_upwards [hv.1.2] with x hux
      by_cases hfx : 0 ≤ f x
      · rw [max_eq_right (neg_nonpos.mpr hfx)]
        exact abs_nonneg _
      · have hfx' : f x < 0 := lt_of_not_ge hfx
        have hdiff : f x-u (x,v i) ≤ 0 := by linarith
        rw [max_eq_left (le_of_lt (neg_pos.mpr hfx')), abs_of_nonpos hdiff]
        linarith
    have hpointM : ∀ x, M ≤ f x → u (x,v i) ≤ M/2 →
        M/2 ≤ |u (x,v i)-f x| := by
      intro x hfx hux
      have hdiff : M/2 ≤ f x-u (x,v i) := by linarith
      nlinarith [neg_le_abs (u (x,v i)-f x)]
    rcases trace_slice_level_estimate μ f (fun x => u (x,v i)) M θ hM hθ hf (hvi i) hshare
      (by rw [hsi.2]; exact hsmall) with ⟨hmark,hmarkStrict,hsharei⟩
    exact ⟨hv.1.1.1, hv.2.1, hv.2.2.1, hvi i,
      (by rw [hsi.2]; exact hsmall), hpointM, hmark, hmarkStrict, hsharei,
      hv.1.2, hpoint⟩

/-- The estimate on a Euclidean set for the given space-time function. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.good_slices_of_averaged_L1_trace_euclidean {n : ℕ} (_hn : 1 ≤ n)
    (E : Set (PParabolic.Space n)) (s h M θ : ℝ) (G : Set ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n → ℝ)
    (hE : MeasurableSet E) (hEpos : 0 < volume E) (hEf : volume E ≠ ∞)
    (hh : 0 < h) (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hf : Integrable f (volume.restrict E))
    (hu : AEStronglyMeasurable u (volume.restrict (E ×ˢ Ioo s (s+h))))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)), t ∈ G)
    (hshare : θ * volume.real E ≤ volume.real (E ∩ {x | M ≤ f x}))
    (htrace : Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t) - f x‖ₑ ∂(volume.restrict E))
      (𝓝[>] 0) (𝓝 0)) :
    (let d : ℝ → ℝ≥0∞ := fun t => PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm (volume.restrict E)
        (fun x => u (x,t)-f x);
      AEMeasurable d (volume.restrict (Ioo s (s+h))) ∧
      Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
        ∫⁻ τ in Ioo s (s+r), d τ) (𝓝[>] 0) (𝓝 0) ∧
      (∀ τ, (Integrable (fun x => u (x,τ)-f x) (volume.restrict E) →
          d τ = ENNReal.ofReal (∫ x, |u (x,τ)-f x| ∂(volume.restrict E))) ∧
        (¬ Integrable (fun x => u (x,τ)-f x) (volume.restrict E) → d τ = ∞)) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ρ < h ∧
        ∀ᵐ τ ∂volume.restrict (Ioo s (s+ρ)), d τ < ∞) ∧
      (∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ i, t i ∈ G ∧ s < t i ∧ t i < s+h ∧
        Integrable (fun x => u (x,t i)) (volume.restrict E) ∧
        (∫ x, |u (x,t i)-f x| ∂(volume.restrict E)) < θ*M*volume.real E/4 ∧
        (d (t i)).toReal =
          (∫ x, |u (x,t i)-f x| ∂(volume.restrict E)) ∧
        (∀ x, M ≤ f x → u (x,t i) ≤ M/2 →
          M/2 ≤ |u (x,t i)-f x|) ∧
        volume.real (E ∩ {x | M ≤ f x ∧ u (x,t i) ≤ M/2}) ≤
          2 * (∫ x, |u (x,t i)-f x| ∂(volume.restrict E)) / M ∧
        volume.real (E ∩ {x | M ≤ f x ∧ u (x,t i) ≤ M/2}) ≤
          2 * (d (t i)).toReal / M ∧
        2 * (∫ x, |u (x,t i)-f x| ∂(volume.restrict E)) / M < θ*volume.real E/2 ∧
        2 * (d (t i)).toReal / M < θ*volume.real E/2 ∧
        θ / 2 * volume.real E ≤ volume.real (E ∩ {x | M/2 < u (x,t i)})) ∧
      Tendsto (fun i => ∫⁻ x, ‖u (x,t i)-f x‖ₑ ∂(volume.restrict E)) atTop (𝓝 0) ∧
      Tendsto (fun i => d (t i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, |u (x,t i)-f x| ∂(volume.restrict E)) atTop (𝓝 0) ∧
      (∃ r : ℕ → ℝ, ∀ i, 0 < r i ∧ r i < h ∧ r i < 1 / ((i : ℝ)+1) ∧
        (0 < i → r i < t (i-1)-s) ∧
        (ENNReal.ofReal (r i))⁻¹ *
          (∫⁻ τ in Ioo s (s+r i), d τ) <
            ENNReal.ofReal (θ*M*volume.real E/4) ∧
        ((∀ τ, τ ∈ G → s < τ → τ < s+r i →
            ENNReal.ofReal (θ*M*volume.real E/4) ≤ d τ) →
          ENNReal.ofReal (θ*M*volume.real E/4) ≤
            (ENNReal.ofReal (r i))⁻¹ * (∫⁻ τ in Ioo s (s+r i), d τ)) ∧
        t i ∈ G ∧ s < t i ∧ t i < s+r i ∧
        d (t i) < ENNReal.ofReal (θ*M*volume.real E/4)))) ∧
    ((∀ᵐ z ∂volume.restrict (E ×ˢ Ioo s (s+h)), 0 ≤ u z) →
      (∀ᵐ t ∂volume.restrict (Ioo s (s+h)),
        ∀ᵐ x ∂volume.restrict E, 0 ≤ u (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo s (s+h)),
        t ∈ G ∧ ∀ᵐ x ∂volume.restrict E, 0 ≤ u (x,t)) ∧
      (∀ᵐ x ∂volume.restrict E, 0 ≤ f x) ∧
      (∫ x, max (-f x) 0 ∂(volume.restrict E)) = 0 ∧
      ∃ v : ℕ → ℝ, StrictAnti v ∧ Tendsto v atTop (𝓝 s) ∧
        (∀ i, v i ∈ G ∧ s < v i ∧ v i < s+h ∧
          Integrable (fun x => u (x,v i)) (volume.restrict E) ∧
          (∫ x, |u (x,v i)-f x| ∂(volume.restrict E)) < θ*M*volume.real E/4 ∧
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm (volume.restrict E)
            (fun x => u (x,v i)-f x)).toReal =
            (∫ x, |u (x,v i)-f x| ∂(volume.restrict E)) ∧
          (∀ x, M ≤ f x → u (x,v i) ≤ M/2 →
            M/2 ≤ |u (x,v i)-f x|) ∧
          volume.real (E ∩ {x | M ≤ f x ∧ u (x,v i) ≤ M/2}) ≤
            2 * (∫ x, |u (x,v i)-f x| ∂(volume.restrict E)) / M ∧
          volume.real (E ∩ {x | M ≤ f x ∧ u (x,v i) ≤ M/2}) ≤
            2 * (PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm (volume.restrict E)
              (fun x => u (x,v i)-f x)).toReal / M ∧
          2 * (∫ x, |u (x,v i)-f x| ∂(volume.restrict E)) / M < θ*volume.real E/2 ∧
          2 * (PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm (volume.restrict E)
            (fun x => u (x,v i)-f x)).toReal / M < θ*volume.real E/2 ∧
          θ / 2 * volume.real E ≤ volume.real (E ∩ {x | M/2 < u (x,v i)}) ∧
          (∀ᵐ x ∂volume.restrict E, 0 ≤ u (x,v i)) ∧
          (∀ᵐ x ∂volume.restrict E, max (-f x) 0 ≤ |f x-u (x,v i)|)) ∧
        Tendsto (fun i => ∫⁻ x, ‖u (x,v i)-f x‖ₑ ∂(volume.restrict E)) atTop (𝓝 0) ∧
        Tendsto (fun i => PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm (volume.restrict E)
          (fun x => u (x,v i)-f x)) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x, |u (x,v i)-f x| ∂(volume.restrict E)) atTop (𝓝 0)) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict E
  let ν : Measure ℝ := volume.restrict (Ioo s (s+h))
  let d : ℝ → ℝ≥0∞ := fun t => PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm μ (fun x => u (x,t)-f x)
  let d0 : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖u (x,t)-f x‖ₑ ∂μ
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hEf
  have hμ : 0 < μ.real univ := by
    change 0 < (μ univ).toReal
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hEpos.ne' hEf
  have hu' : AEStronglyMeasurable u (μ.prod (volume.restrict (Ioo s (s+h)))) := by
    simpa only [μ, Measure.prod_restrict, ← Measure.volume_eq_prod] using hu
  have hdiff : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => u z - f z.1)
      (μ.prod ν) := hu'.sub hf.aestronglyMeasurable.comp_fst
  have hd0 : AEMeasurable d0 ν := hdiff.enorm.lintegral_prod_left'
  have hsm : ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x => u (x,t)-f x) μ :=
    hdiff.prodMk_right
  have hdeq : d =ᵐ[ν] d0 := by
    filter_upwards [hsm] with t ht
    exact Wiener.Resolutivity.Regularity.extendedL1Norm_eq_lintegral μ (fun x => u (x,t)-f x) ht
  have hdExt : AEMeasurable d ν := hd0.congr hdeq.symm
  have hchar (t : ℝ) :
      (Integrable (fun x => u (x,t)-f x) μ →
        d t = ENNReal.ofReal (∫ x, |u (x,t)-f x| ∂μ)) ∧
      (¬ Integrable (fun x => u (x,t)-f x) μ → d t = ∞) := by
    constructor
    · intro hi
      simp [d, PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm, hi]
    · intro hi
      simp [d, PParabolic.Regularity.Internal.Resolutivity.Regularity.extendedL1Norm, hi]
  have hdeqOn (r : ℝ) (hr : r < h) :
      (∫⁻ t in Ioo s (s+r), d t) = (∫⁻ t in Ioo s (s+r), d0 t) := by
    have hsub : Ioo s (s+r) ⊆ Ioo s (s+h) := Ioo_subset_Ioo_right (by linarith)
    have hμle : volume.restrict (Ioo s (s+r)) ≤ ν := Measure.restrict_mono hsub le_rfl
    have hae : d =ᵐ[volume.restrict (Ioo s (s+r))] d0 :=
      hdeq.filter_mono (ae_mono hμle)
    exact lintegral_congr_ae hae
  have htraceD : Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
      ∫⁻ t in Ioo s (s+r), d t) (𝓝[>] 0) (𝓝 0) := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < h :=
      (eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds
    have hEq : (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
        ∫⁻ t in Ioo s (s+r), d t) =ᶠ[𝓝[>] 0]
        fun r => (ENNReal.ofReal r)⁻¹ *
          ∫⁻ t in Ioo s (s+r), d0 t := by
      filter_upwards [hsmall] with r hr
      rw [hdeqOn r hr]
    exact Filter.Tendsto.congr' hEq.symm (by simpa only [d0, μ] using htrace)
  have hsliceEq (t : ℝ) (hint : Integrable (fun x => u (x,t)) μ) :
      d t = d0 t := by
    simpa only [d, d0] using
      Wiener.Resolutivity.Regularity.extendedL1Norm_eq_lintegral μ (fun x => u (x,t)-f x)
        (hint.sub hf).aestronglyMeasurable
  have hsliceNormEq (t : ℝ) (hint : Integrable (fun x => u (x,t)) μ) :
      (d t).toReal = ∫ x, |u (x,t)-f x| ∂μ := by
    have hi : Integrable (fun x => u (x,t)-f x) μ := hint.sub hf
    have hdt := (hchar t).1 hi
    have hnonneg : 0 ≤ (∫ x, |u (x,t)-f x| ∂μ) :=
      integral_nonneg (fun x => abs_nonneg _)
    rw [hdt, ENNReal.toReal_ofReal hnonneg]
  have hshare' : θ * μ.real univ ≤ μ.real {x | M ≤ f x} := by
    simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hshare
  have result := Wiener.Resolutivity.Regularity.good_slices_of_averaged_L1_trace μ s h M θ G u f hh hM hθ hθ1 hμ hf hu' hG hshare' htrace
  refine ⟨?_, ?_⟩
  · rcases result.1 with ⟨hdmeas,hdfinite,t,ha,hl,hg,hd,hreal,hrseq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [μ, ν] using hdExt
    · simpa only [μ] using htraceD
    · simpa only [μ] using hchar
    · rcases hdfinite with ⟨rho,hrho,hrhoh,hae0⟩
      refine ⟨rho,hrho,hrhoh,?_⟩
      have hsub : Ioo s (s+rho) ⊆ Ioo s (s+h) := Ioo_subset_Ioo_right (by linarith)
      have hμle : volume.restrict (Ioo s (s+rho)) ≤ ν := Measure.restrict_mono hsub le_rfl
      have heq : d =ᵐ[volume.restrict (Ioo s (s+rho))] d0 :=
        hdeq.filter_mono (ae_mono hμle)
      filter_upwards [heq, hae0] with τ heqτ hfinite
      change d τ < ∞
      rw [heqτ]
      exact hfinite
    · refine ⟨t, ha, hl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rcases hg i with ⟨hgi,hsi,hih,hint,hsmall,hpoint,hmark,hmarkStrict,hsharei⟩
        have hnorm := hsliceNormEq (t i) hint
        refine ⟨hgi,hsi,hih,hint, ?_, ?_, hpoint, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hsmall
        · simpa only [μ] using hnorm
        · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmark
        · rw [hnorm]
          simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmark
        · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmarkStrict
        · rw [hnorm]
          simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmarkStrict
        · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hsharei
      · simpa only [μ] using hd
      · have heq : (fun i => d (t i)) =ᶠ[atTop] fun i => d0 (t i) := by
          filter_upwards [Filter.Eventually.of_forall (fun i => (hg i).2.2.2.1)] with i hi
          exact hsliceEq (t i) hi
        exact Tendsto.congr' heq.symm hd
      · simpa only [μ] using hreal
      · rcases hrseq with ⟨r,hrspec⟩
        refine ⟨r, ?_⟩
        intro i
        have hs := hrspec i
        have hri := hs.1
        have hrih := hs.2.1
        have hri1 := hs.2.2.1
        have hprev := hs.2.2.2.1
        have havg := hs.2.2.2.2.1
        have hgi := hs.2.2.2.2.2.1
        have hsi := hs.2.2.2.2.2.2.1
        have hinside := hs.2.2.2.2.2.2.2.1
        have hdi := hs.2.2.2.2.2.2.2.2
        have hdiD : d (t i) < ENNReal.ofReal (θ*M*volume.real E/4) := by
          rw [hsliceEq (t i) (hg i).2.2.2.1]
          simpa only [d0, μ, measureReal_restrict_apply' hE,
            univ_inter, inter_comm, inter_univ] using hdi
        refine ⟨hri,hrih,hri1,hprev,?_,?_,hgi,hsi,hinside,hdiD⟩
        · have havg' : (ENNReal.ofReal (r i))⁻¹ *
              (∫⁻ τ in Ioo s (s+r i), d0 τ) <
                ENNReal.ofReal (θ*M*volume.real E/4) := by
            simpa only [d0, μ, measureReal_restrict_apply' hE,
              univ_inter, inter_comm, inter_univ] using havg
          rw [hdeqOn (r i) hrih]
          exact havg'
        · intro hno
          have hbad := hno (t i) hgi hsi hinside
          exact False.elim ((not_lt_of_ge hbad) hdiD)
  · intro hn
    have hn' : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo s (s+h))), 0 ≤ u z := by
      simpa only [μ, Measure.prod_restrict, ← Measure.volume_eq_prod] using hn
    have hnsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ u (x,t) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hn')
    have hnsecG : ∀ᵐ t ∂ν, t ∈ G ∧ ∀ᵐ x ∂μ, 0 ≤ u (x,t) := hG.and hnsec
    obtain ⟨hfnon, hfminus, v, ha, hl, hv, hd, hreal⟩ := result.2 hn'
    refine ⟨?_, ?_, hfnon, ?_, v, ha, hl, ?_, hd, ?_, hreal⟩
    · simpa only [μ, ν] using hnsec
    · simpa only [μ, ν] using hnsecG
    · simpa only [μ] using hfminus
    · intro i
      rcases hv i with ⟨hgi,hsi,hih,hint,hsmall,hpoint,hmark,hmarkStrict,hsharei,hnon,hfpoint⟩
      have hnorm := hsliceNormEq (v i) hint
      refine ⟨hgi,hsi,hih,hint, ?_, ?_, hpoint, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hsmall
      · simpa only [μ] using hnorm
      · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmark
      · rw [hnorm]
        simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmark
      · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmarkStrict
      · rw [hnorm]
        simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hmarkStrict
      · simpa only [μ, measureReal_restrict_apply' hE, univ_inter, inter_comm, inter_univ] using hsharei
      · simpa only [μ] using hnon
      · simpa only [μ] using hfpoint
    · have heq : (fun i => d (v i)) =ᶠ[atTop] fun i => d0 (v i) := by
        filter_upwards [Filter.Eventually.of_forall (fun i => (hv i).2.2.2.1)] with i hi
        exact hsliceEq (v i) hi
      exact Tendsto.congr' heq.symm hd
end Wiener.Resolutivity.Regularity

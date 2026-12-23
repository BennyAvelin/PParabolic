/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Wiener.LocalEnergy.Weak

/-- A sufficiently small average forces a positive measure of small-error times. -/
private theorem small_error_set_positive (e : ℝ → ℝ) (s c h : ℝ)
    (hh : 0 < h) (hi : IntegrableOn e (Ioo s (s+h)))
    (hav : (∫ t in Ioo s (s+h), e t) < c*h) :
    0 < volume (Ioo s (s+h) ∩ {t | e t < c}) := by
  by_contra hn
  have hzero : volume (Ioo s (s+h) ∩ {t | e t < c}) = 0 := by
    exact le_antisymm (not_lt.mp hn) bot_le
  have hnull : volume {t | ¬(t ∈ Ioo s (s+h) → c ≤ e t)} = 0 := by
    have heq : {t | ¬(t ∈ Ioo s (s+h) → c ≤ e t)} =
        Ioo s (s+h) ∩ {t | e t < c} := by
      ext t
      simp [Classical.not_imp, not_le, and_assoc]
    rw [heq]
    exact hzero
  have hlow : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)), c ≤ e t :=
    (ae_restrict_iff' measurableSet_Ioo).2 ((ae_iff).2 hnull)
  have hm := integral_mono_ae (integrable_const c) hi.integrable hlow
  have hconst : (∫ _t in Ioo s (s+h), c) = c*h := by
    simp [integral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hh.le, mul_comm]
  rw [hconst] at hm
  exact (not_lt_of_ge hm) hav

/-- Intersecting a positive measure set in a finite interval with a full-measure
set preserves positivity. -/
private theorem small_error_intersection_good_positive (e : ℝ → ℝ) (s h c : ℝ)
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂volume.restrict (Ioo s (s+1)), P t)
    (hsub : Ioo s (s+h) ⊆ Ioo s (s+1))
    (hgood : 0 < volume (Ioo s (s+h) ∩ {t | e t < c})) :
    0 < volume (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | P t}) := by
  by_contra hn
  have hzero : volume (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | P t}) = 0 :=
    le_antisymm (not_lt.mp hn) bot_le
  have hpnull : volume (Ioo s (s+1) ∩ {t | ¬ P t}) = 0 := by
    have hglobal := (ae_restrict_iff' measurableSet_Ioo).mp hP
    have hp0 := (ae_iff.mp hglobal)
    have heq : {t | ¬(t ∈ Ioo s (s+1) → P t)} = Ioo s (s+1) ∩ {t | ¬P t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Classical.not_imp, Set.mem_inter_iff,
        Set.mem_Ioo, and_assoc]
    rw [heq] at hp0
    exact hp0
  have hbad : volume (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | ¬ P t}) = 0 :=
    measure_mono_null (by
      intro t ht
      exact ⟨hsub ht.1.1, ht.2⟩) hpnull
  have hcover : Ioo s (s+h) ∩ {t | e t < c} ⊆
      (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | P t}) ∪
      (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | ¬ P t}) := by
    intro t ⟨ht,herr⟩
    by_cases hp : P t
    · exact Or.inl ⟨⟨ht,herr⟩,hp⟩
    · exact Or.inr ⟨⟨ht,herr⟩,hp⟩
  have hle0 : volume (Ioo s (s+h) ∩ {t | e t < c}) ≤ 0 := by
    calc
      volume (Ioo s (s+h) ∩ {t | e t < c}) ≤
          volume (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | P t}) +
            volume (Ioo s (s+h) ∩ {t | e t < c} ∩ {t | ¬ P t}) :=
        (measure_mono hcover).trans (measure_union_le _ _)
      _ = 0 := by rw [hzero, hbad]; simp
  exact (ne_of_gt hgood) (le_antisymm hle0 bot_le)

/-- The averaged trace yields arbitrarily early actual good times with small error. -/
private theorem exists_good_time_of_small_average (e : ℝ → ℝ) (s c : ℝ)
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂volume.restrict (Ioo s (s+1)), P t)
    (hi : ∀ h : ℝ, 0 < h → h < 1 → IntegrableOn e (Ioo s (s+h)))
    (hav : ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo s (s+h), e t) < c*h) :
    ∀ a > s, ∃ t ∈ Ioo s (s+1), P t ∧ t < a ∧ e t < c := by
  obtain ⟨δ,hδ,hav⟩ := hav
  intro a ha
  let h := min (δ/2) (min ((a-s)/2) (1/2))
  have hh : 0 < h := lt_min (half_pos hδ) (lt_min (half_pos (sub_pos.mpr ha)) (by norm_num))
  have hδ' : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have h1 : h < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have ha' : s+h < a := by
    have hx := (min_le_right (δ/2) (min ((a-s)/2) (1/2))).trans (min_le_left _ _)
    linarith
  have hsub : Ioo s (s+h) ⊆ Ioo s (s+1) := fun _ ht => ⟨ht.1,ht.2.trans (by linarith)⟩
  have hgood := small_error_set_positive e s c h hh (hi h hh h1) (hav h hh hδ')
  have hfull := small_error_intersection_good_positive e s h c P hP hsub hgood
  have hGoodSub : Ioo s (s+h) ∩ {t | e t < c} ⊆ Ioo s (s+1) :=
    fun _ hx => hsub hx.1
  have hPsmall : ∀ᵐ t ∂volume.restrict
      (Ioo s (s+h) ∩ {t | e t < c}), P t :=
    ae_restrict_of_ae_restrict_of_subset hGoodSub hP
  obtain ⟨t,ht,hPt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ne_of_gt hgood) hPsmall
  have hte : e t < c := ht.2
  have htI : t ∈ Ioo s (s+1) := hsub ht.1
  exact ⟨t,htI,hPt,ht.1.2.trans ha',hte⟩

/-- Markov's estimate for the points initially above the level which fall below half the level. -/
private theorem donor_loss_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u v : X → ℝ) (M : ℝ)
    (hM : 0 < M) (hu : Integrable u μ) (hv : Integrable v μ) :
    μ ({x | M ≤ v x} ∩ {x | u x ≤ M/2}) ≤
      ENNReal.ofReal ((∫ x, |u x-v x| ∂μ)/(M/2)) := by
  let f : X → ℝ := fun x => |u x-v x|
  have hf : Integrable f μ := (hu.sub hv).abs
  have hm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsub : ({x | M ≤ v x} ∩ {x | u x ≤ M/2}) ⊆
      {x | ENNReal.ofReal (M/2) ≤ ENNReal.ofReal (f x)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have ha := neg_le_abs (u x-v x)
    change M ≤ v x ∧ u x ≤ M/2 at hx
    dsimp [f]
    linarith
  have h := (measure_mono hsub).trans (meas_ge_le_lintegral_div hm
    (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hM)) ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall (fun _ => abs_nonneg _)),
    ← ENNReal.ofReal_div_of_pos (half_pos hM)] at h
  exact h

/-- Small L1 error preserves at least half of an initial superlevel set. -/
private theorem donor_mass_of_l1_close {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u v : X → ℝ) (M : ℝ)
    (hM : 0 < M) (hu : Integrable u μ) (hv : Integrable v μ)
    (he : (∫ x, |u x-v x| ∂μ) < M * (μ {x | M ≤ v x}).toReal / 4) :
    μ {x | M ≤ v x}/2 ≤ μ {x | M/2 < u x} := by
  let A : Set X := {x | M ≤ v x}
  let B : Set X := A ∩ {x | u x ≤ M/2}
  let f : X → ℝ := fun x => |u x-v x|
  have hf : Integrable f μ := (hu.sub hv).abs
  have hm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hB : B ⊆ {x | ENNReal.ofReal (M/2) ≤ ENNReal.ofReal (f x)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    dsimp [B,A,f] at hx ⊢
    have hxv : M ≤ v x := hx.1
    have hxu : u x ≤ M/2 := hx.2
    have hab := neg_le_abs (u x-v x)
    linarith
  have hmark := (measure_mono hB).trans (meas_ge_le_lintegral_div hm
    (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hM)) ENNReal.ofReal_ne_top)
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∫ x, f x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall (fun _ => abs_nonneg _))).symm
  rw [hlin, ← ENNReal.ofReal_div_of_pos (half_pos hM)] at hmark
  have hmass : μ A ≠ ⊤ := measure_ne_top μ A
  have hle : μ B ≤ μ A/2 := by
    apply hmark.trans
    have hconv : ENNReal.ofReal ((μ A).toReal / 2) = μ A / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_toReal hmass]
      norm_num
    rw [← hconv]
    apply ENNReal.ofReal_le_ofReal
    dsimp [f,A] at *
    have hv0 : 0 ≤ (μ {x | M ≤ v x}).toReal := ENNReal.toReal_nonneg
    have := he
    apply (div_le_iff₀ (half_pos hM)).2
    nlinarith
  have hcover : A ⊆ {x | M/2 < u x} ∪ B := by
    intro x hx
    by_cases hx' : M/2 < u x
    · exact Or.inl hx'
    · exact Or.inr ⟨hx,le_of_not_gt hx'⟩
  have hsum : μ A ≤ μ {x | M/2 < u x} + μ B :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have hsum' : μ A ≤ μ {x | M/2 < u x} + μ A/2 := hsum.trans (add_le_add le_rfl hle)
  have hh : μ A/2+μ A/2 ≤ μ {x | M/2 < u x}+μ A/2 := by
    simpa only [ENNReal.add_halves] using hsum'
  change μ A/2 ≤ μ {x | M/2 < u x}
  exact ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hmass (by norm_num)) hh

/-- A trace with a positive-level set transfers to a decreasing sequence of good slices. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.positive_trace_good_slices {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s M α : ℝ)
    (hμ : μ univ ≠ 0) (hM : 0 < M) (hα : 0 < α)
    (u : ℝ → X → ℝ) (u0 : X → ℝ) (hu0 : Integrable u0 μ)
    (hjoint : Measurable (Function.uncurry u))
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂volume.restrict (Ioo s (s+1)), P t)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo s (s+1)), Integrable (u t) μ)
    (hi : ∀ h : ℝ, 0 < h → h < 1 →
      IntegrableOn (fun t => ∫ x, |u t x-u0 x| ∂μ) (Ioo s (s+h)))
    (htrace : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo s (s+h), ∫ x, |u t x-u0 x| ∂μ) < ε*h)
    (hdonor : ENNReal.ofReal α * μ univ ≤ μ {x | M ≤ u0 x}) :
    0 < α*M*(μ univ).toReal/4 ∧
    (let u0' : X → ℝ := hu0.aestronglyMeasurable.mk u0
     ∃ δ > 0, (∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo s (s+h), ∫ x, |u t x-u0 x| ∂μ) <
        (α*M*(μ univ).toReal/4)*h) ∧
    (∀ h : ℝ, 0 < h → h < δ →
      0 < volume (Ioo s (s+h) ∩ {t | (∫ x, |u t x-u0 x| ∂μ) < α*M*(μ univ).toReal/4}) ∧
      0 < volume (Ioo s (s+h) ∩ {t | (∫ x, |u t x-u0 x| ∂μ) < α*M*(μ univ).toReal/4} ∩ {t | P t})) ∧
    Measurable u0' ∧ u0 =ᵐ[μ] u0' ∧
    ∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 s) ∧
      (∃ h, 0 < h ∧ h < 1 ∧ t 0 < s+h) ∧
      (∀ j : ℕ, ∃ h, 0 < h ∧ h < min ((1:ℝ)/((j:ℝ)+1)) (t j-s) ∧
        t (j+1) < s+h) ∧
      ∀ j, t j ∈ Ioo s (s+1) ∧ P (t j) ∧
        Integrable (u (t j)) μ ∧
        (∃ hmj : AEMeasurable (u (t j)) μ,
          let u_j' : X → ℝ := hmj.mk (u (t j))
          Measurable u_j' ∧ u (t j) =ᵐ[μ] u_j' ∧
          MeasurableSet ({x | M ≤ u0' x} ∩ {x | u_j' x ≤ M/2}) ∧
          ∀ᵐ x ∂μ, (M ≤ u0' x ∧ u_j' x ≤ M/2) ↔
            (M ≤ u0 x ∧ u (t j) x ≤ M/2)) ∧
        (∫ x, |u (t j) x-u0 x| ∂μ) < α*M*(μ univ).toReal/4 ∧
        (∀ x, M ≤ u0 x → u (t j) x ≤ M/2 →
          M/2 ≤ |u (t j) x-u0 x|) ∧
        μ ({x | M ≤ u0 x} ∩ {x | u (t j) x ≤ M/2}) ≤
          ENNReal.ofReal (2 * (∫ x, |u (t j) x-u0 x| ∂μ)/M) ∧
        μ ({x | M ≤ u0 x} ∩ {x | u (t j) x ≤ M/2}) < ENNReal.ofReal (α/2) * μ univ ∧
        ENNReal.ofReal (α/2) * μ univ ≤ μ {x | M/2 < u (t j) x}) := by
  let A : Set X := {x | M ≤ u0 x}
  have hslice_meas : ∀ t, Measurable (u t) := by
    intro t
    exact hjoint.comp (measurable_const.prodMk measurable_id)
  let e : ℝ → ℝ := fun t => ∫ x, |u t x-u0 x| ∂μ
  let c : ℝ := α*M*(μ univ).toReal/4
  let u0' : X → ℝ := hu0.aestronglyMeasurable.mk u0
  have hu0'_meas : Measurable u0' := hu0.aestronglyMeasurable.measurable_mk
  have hu0'_ae : u0 =ᵐ[μ] u0' := hu0.aestronglyMeasurable.ae_eq_mk
  have hv : 0 < (μ univ).toReal := ENNReal.toReal_pos hμ (measure_ne_top μ univ)
  have hd : α * (μ univ).toReal ≤ (μ A).toReal := by
    have hz := ENNReal.toReal_mono (measure_ne_top μ A) hdonor
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le, A] using hz
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_source : 0 < α*M*(μ univ).toReal/4 := by simpa [c] using hc
  have hnear : ∀ a > s, ∃ t ∈ Ioo s (s+1), (P t ∧ Integrable (u t) μ) ∧ t < a ∧ e t < c :=
    Wiener.LocalEnergy.Weak.exists_good_time_of_small_average e s c (fun t => P t ∧ Integrable (u t) μ)
      (hP.and hslice) hi (htrace c hc)
  let S : Set ℝ := {t | t ∈ Ioo s (s+1) ∧ (P t ∧ Integrable (u t) μ) ∧ e t < c}
  have hglb : IsGLB S s := by
    refine ⟨?_,?_⟩
    · intro a ha
      exact ha.1.1.le
    · intro a ha
      by_contra hn
      obtain ⟨t,htI,htP,hta,hte⟩ := hnear a (lt_of_not_ge hn)
      exact (not_lt_of_ge (ha ⟨htI,htP,hte⟩)) hta
  have hnot : s ∉ S := fun hs => (lt_irrefl s) hs.1.1
  obtain ⟨t,htI,htP,_ht,hte⟩ := hnear (s+1) (by linarith)
  obtain ⟨seq,hanti,_hgt,hlim,hmem⟩ :=
    hglb.exists_seq_strictAnti_tendsto_of_notMem hnot ⟨t,htI,htP,hte⟩
  have hbounded (j : ℕ) : ∀ᶠ k : ℕ in atTop,
      seq k < s + (1:ℝ)/((j:ℝ)+2) := by
    have hpos : 0 < (1:ℝ)/((j:ℝ)+2) := by positivity
    have htarget : s < s + (1:ℝ)/((j:ℝ)+2) := by linarith
    exact hlim.eventually (Iio_mem_nhds htarget)
  have hNexists : ∀ j : ℕ, ∃ N : ℕ, ∀ k, N ≤ k →
      seq k < s + (1:ℝ)/((j:ℝ)+2) := fun j => (eventually_atTop.1 (hbounded j))
  choose N hN using hNexists
  let k : ℕ → ℕ := Nat.rec (N 0) (fun j prev => max (prev+1) (N (j+1)))
  have hk0 : k 0 = N 0 := rfl
  have hksucc (j : ℕ) : k (j+1) = max (k j+1) (N (j+1)) := rfl
  have hkN : ∀ j, N j ≤ k j := by
    intro j
    induction j with
    | zero => exact le_of_eq hk0
    | succ j ih => rw [hksucc]; exact le_max_right _ _
  have hkj : ∀ j, j ≤ k j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [hksucc]
      exact (Nat.succ_le_succ ih).trans (le_max_left _ _)
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ (by
    intro j
    rw [hksucc]
    exact lt_of_lt_of_le (Nat.lt_succ_self (k j)) (le_max_left _ _))
  have hkatop : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact le_trans hj (hkj j)
  let goodSeq : ℕ → ℝ := fun j => seq (k j)
  have hgoodAnti : StrictAnti goodSeq := by
    intro i j hij
    exact hanti (hkmono hij)
  have hgoodLimit : Tendsto goodSeq atTop (𝓝 s) := hlim.comp hkatop
  have hgoodBound : ∀ j, goodSeq j < s + (1:ℝ)/((j:ℝ)+2) := by
    intro j
    exact hN j (k j) (hkN j)
  have hgoodMem : ∀ j, goodSeq j ∈ S := fun j => hmem (k j)
  have hfirst : s < goodSeq 0 := (hgoodMem 0).1.1
  have hfirstBound : goodSeq 0 < s+1/2 := by simpa using hgoodBound 0
  have hbase : ∃ h, 0 < h ∧ h < 1 ∧ goodSeq 0 < s+h := by
    refine ⟨(goodSeq 0-s+1)/2, ?_, ?_, ?_⟩ <;> nlinarith
  have hsteps : ∀ j : ℕ, ∃ h, 0 < h ∧
      h < min ((1:ℝ)/((j:ℝ)+1)) (goodSeq j-s) ∧ goodSeq (j+1) < s+h := by
    intro j
    have hsmall : goodSeq (j+1) < s+(1:ℝ)/((j:ℝ)+3) := by
      have haux := hgoodBound (j+1)
      have heq : ((j+1:ℕ):ℝ)+2 = (j:ℝ)+3 := by push_cast; ring
      rw [heq] at haux
      exact haux
    have hden : (1:ℝ)/((j:ℝ)+3) < (1:ℝ)/((j:ℝ)+1) := by
      have hb : 0 < (j:ℝ)+3 := by positivity
      have ha : 0 < (j:ℝ)+1 := by positivity
      apply (div_lt_iff₀ hb).2
      field_simp [ha.ne']
      nlinarith
    have hnext : s < goodSeq (j+1) := (hgoodMem (j+1)).1.1
    have hprev : s < goodSeq j := (hgoodMem j).1.1
    have hdesc : goodSeq (j+1) < goodSeq j := hgoodAnti (Nat.lt_succ_self j)
    have hlow : goodSeq (j+1)-s < min ((1:ℝ)/((j:ℝ)+1)) (goodSeq j-s) :=
      lt_min (by linarith [hsmall,hden]) (by linarith)
    let h := ((goodSeq (j+1)-s)+min ((1:ℝ)/((j:ℝ)+1)) (goodSeq j-s))/2
    refine ⟨h, ?_, ?_, ?_⟩ <;> dsimp [h] <;> linarith [hlow, hnext]
  obtain ⟨δ0,hδ0,hav0⟩ := htrace c hc
  let δ := min δ0 1
  have hδ : 0 < δ := lt_min hδ0 (by norm_num)
  have hav : ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo s (s+h), e t) < c*h := by
    intro h hh hhδ
    exact hav0 h hh (lt_of_lt_of_le hhδ (min_le_left δ0 1))
  refine ⟨hc_source,δ,hδ,hav,?_ ,hu0'_meas,hu0'_ae,goodSeq,hgoodAnti,hgoodLimit,hbase,hsteps,?_⟩
  · intro h hh hhδ
    have h1 : h < 1 := lt_of_lt_of_le hhδ (min_le_right δ0 1)
    have hsmall := hav h hh hhδ
    have hpos := Wiener.LocalEnergy.Weak.small_error_set_positive e s c h hh (hi h hh h1) hsmall
    have hsubset : Ioo s (s+h) ⊆ Ioo s (s+1) := fun _ hx => ⟨hx.1, by linarith [h1,hx.2]⟩
    have hposG := Wiener.LocalEnergy.Weak.small_error_intersection_good_positive e s h c
      (fun t => P t ∧ Integrable (u t) μ) (hP.and hslice) hsubset hpos
    have hsubG : Ioo s (s+h) ∩ {t | e t < c} ∩ {t | P t ∧ Integrable (u t) μ} ⊆
        Ioo s (s+h) ∩ {t | e t < c} ∩ {t | P t} := by
      intro t ⟨ht,hq⟩
      exact ⟨ht,hq.1⟩
    have hposP := lt_of_lt_of_le hposG (measure_mono hsubG)
    exact ⟨hpos,hposP⟩
  · intro j
    obtain ⟨htI,⟨htP,htint⟩,htsmall⟩ := hgoodMem j
    have hpoint : ∀ x, M ≤ u0 x → u (goodSeq j) x ≤ M/2 →
        M/2 ≤ |u (goodSeq j) x-u0 x| := by
      intro x hu0x hux
      have hgap : M/2 ≤ u0 x-u (goodSeq j) x := by linarith
      calc
        M/2 ≤ u0 x-u (goodSeq j) x := hgap
        _ ≤ |u0 x-u (goodSeq j) x| := le_abs_self _
        _ = |u (goodSeq j) x-u0 x| := by rw [abs_sub_comm]
    have herror : (∫ x, |u (goodSeq j) x-u0 x| ∂μ) < M*(μ A).toReal/4 := by
      have hcomp : c ≤ M*(μ A).toReal/4 := by
        dsimp [c]
        nlinarith
      exact htsmall.trans_le hcomp
    have hhalf := Wiener.LocalEnergy.Weak.donor_mass_of_l1_close μ (u (goodSeq j)) u0 M hM htint hu0 herror
    have hfrac : ENNReal.ofReal (α/2) * μ univ ≤ μ A/2 := by
      have heq : ENNReal.ofReal (α/2) * μ univ = (ENNReal.ofReal α * μ univ)/2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
        norm_num
        simp only [div_eq_mul_inv]
        ac_rfl
      rw [heq]
      exact ENNReal.div_le_div_right hdonor _
    have hslice_aemeasurable : AEMeasurable (u (goodSeq j)) μ :=
      (hslice_meas (goodSeq j)).aemeasurable
    let u_j' : X → ℝ := hslice_aemeasurable.mk (u (goodSeq j))
    have hu_j'_meas : Measurable u_j' := hslice_aemeasurable.measurable_mk
    have hu_j'_ae : u (goodSeq j) =ᵐ[μ] u_j' := hslice_aemeasurable.ae_eq_mk
    have hmeas_loss :
        MeasurableSet ({x | M ≤ u0' x} ∩ {x | u_j' x ≤ M/2}) := by
      exact (measurableSet_Ici.preimage hu0'_meas).inter
        (measurableSet_Iic.preimage hu_j'_meas)
    have hloss_ae : ∀ᵐ x ∂μ,
        (M ≤ u0' x ∧ u_j' x ≤ M/2) ↔
          (M ≤ u0 x ∧ u (goodSeq j) x ≤ M/2) := by
      filter_upwards [hu0'_ae, hu_j'_ae] with x hu0x hujx
      constructor
      · rintro ⟨h0,hj⟩
        exact ⟨by simpa only [hu0x] using h0, by simpa only [hujx] using hj⟩
      · rintro ⟨h0,hj⟩
        exact ⟨by simpa only [← hu0x] using h0, by simpa only [← hujx] using hj⟩
    have hmark0 := Wiener.LocalEnergy.Weak.donor_loss_bound μ (u (goodSeq j)) u0 M hM htint hu0
    have hscale_loss : (∫ x, |u (goodSeq j) x-u0 x| ∂μ)/(M/2) =
        2*(∫ x, |u (goodSeq j) x-u0 x| ∂μ)/M := by field_simp
    rw [hscale_loss] at hmark0
    have hbad : μ ({x | M ≤ u0 x} ∩ {x | u (goodSeq j) x ≤ M/2}) <
        ENNReal.ofReal (α/2) * μ univ := by
      have hmark := hmark0
      have hreal : 2*(∫ x, |u (goodSeq j) x-u0 x| ∂μ) / M < α/2*(μ univ).toReal := by
        apply (div_lt_iff₀ hM).2
        dsimp [e,c] at htsmall
        nlinarith
      have hp : 0 < α/2*(μ univ).toReal := mul_pos (half_pos hα) hv
      have hconv : ENNReal.ofReal (α/2*(μ univ).toReal) = ENNReal.ofReal (α/2) * μ univ := by
        rw [ENNReal.ofReal_mul (half_pos hα).le, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      rw [← hconv]
      exact hmark.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).2 hreal)
    refine ⟨htI,htP,htint,?_,htsmall,hpoint,hmark0,hbad,hfrac.trans hhalf⟩
    refine ⟨hslice_aemeasurable, ?_⟩
    exact ⟨hu_j'_meas,hu_j'_ae,hmeas_loss,hloss_ae⟩

end Wiener.LocalEnergy.Weak

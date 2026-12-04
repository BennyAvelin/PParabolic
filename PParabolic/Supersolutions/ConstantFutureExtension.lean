/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.negativeTimePart {n : ℕ} (Θ : Set (PParabolic.Space n × ℝ)) :
    Set (PParabolic.Space n × ℝ) := Θ ∩ {z | z.2 < 0}

@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension {n : ℕ} (Θ : Set (PParabolic.Space n × ℝ))
    (v : PParabolic.Space n × ℝ → EReal) (m : ℝ) (z : PParabolic.Space n × ℝ) : EReal :=
  if z.2 < 0 then v z else if z.2 = 0 then
    Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z) else (m : EReal)

private theorem constantFutureExtension_joining_bounds {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal))
    (z : PParabolic.Space n × ℝ) (hz : z ∈ Θ) (hzt : z.2 = 0) :
    (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z).NeBot ∧
      (m : EReal) ≤ Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z) ∧
      Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z) ≤ (M : EReal) := by
  have hcl : z ∈ closure (Set.univ ×ˢ Iio (0 : ℝ)) := by
    simp only [closure_prod_eq, closure_univ, closure_Iio, mem_prod, mem_univ,
      mem_Iic, hzt, le_refl, and_self]
  have hn : (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z).NeBot := by
    apply nhdsWithin_neBot.mpr
    intro S hS
    obtain ⟨y, hyS, hyp⟩ := mem_closure_iff_nhds.mp hcl (S ∩ Θ)
      (inter_mem hS (hΘ.mem_nhds hz))
    exact ⟨y, hyS.1, hyS.2, hyp.2⟩
  let : (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z).NeBot := hn
  have hbounds : ∀ᶠ y in 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z,
      (m : EReal) ≤ v y ∧ v y ≤ (M : EReal) :=
    eventually_mem_nhdsWithin.mono (fun y hy => hb y hy)
  refine ⟨hn, ?_, ?_⟩
  · exact Filter.le_limsup_of_frequently_le' ((hbounds.mono fun _ hy => hy.1).frequently)
  · exact Filter.limsup_le_of_le (by isBoundedDefault) (hbounds.mono fun _ hy => hy.2)
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    ∀ z ∈ Θ, (m : EReal) ≤ PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ∧
      PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (max m M : ℝ) := by
  intro z hz
  by_cases hneg : z.2 < 0
  · rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos hneg]
    exact ⟨(hb z ⟨hz, hneg⟩).1,
      (hb z ⟨hz, hneg⟩).2.trans (EReal.coe_le_coe_iff.mpr (le_max_right m M))⟩
  · rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg hneg]
    by_cases hzero : z.2 = 0
    · rw [if_pos hzero]
      have hj := Wiener.Comparison.constantFutureExtension_joining_bounds Θ hΘ v m M hb z hz hzero
      exact ⟨hj.2.1, hj.2.2.trans (EReal.coe_le_coe_iff.mpr (le_max_right m M))⟩
    · rw [if_neg hzero]
      exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr (le_max_left m M)⟩
private theorem constantFutureExtension_limsup_transfer {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) (m : ℝ)
    (ξ : PParabolic.Space n × ℝ) (a : EReal) (hm : (m : EReal) ≤ a)
    (hv : Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ a) :
    Filter.limsup (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) (𝓝[Θ] ξ) ≤ a := by
  apply (Filter.limsup_le_iff).mpr
  intro c hac
  obtain ⟨b, hab, hbc⟩ := exists_between hac
  have hev : ∀ᶠ y in 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ, v y < b :=
    ((Filter.limsup_le_iff).mp hv) b hab
  have hlocal : ∀ᶠ y in 𝓝 ξ, ∀ᶠ w in 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] y, v w < b :=
    eventually_nhds_nhdsWithin.mpr hev
  have hpoint : ∀ᶠ y in 𝓝 ξ, y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ → v y < b :=
    eventually_nhdsWithin_iff.mp hev
  filter_upwards [hlocal.filter_mono nhdsWithin_le_nhds,
    hpoint.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y hy hp hyΘ
  by_cases ht : y.2 < 0
  · rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos ht]
    exact (hp ⟨hyΘ, ht⟩).trans hbc
  · rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg ht]
    split_ifs with hz
    · exact (Filter.limsup_le_of_le (by isBoundedDefault)
        (hy.mono fun _ h => h.le)).trans_lt hbc
    · exact (hm.trans hab.le).trans_lt hbc

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_usc {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    UpperSemicontinuousOn (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) Θ := by
  have husc : UpperSemicontinuousOn v (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) := by
    intro z hz a ha
    have he := hv.1 z hz (-a) (EReal.neg_lt_neg_iff.mpr ha)
    simpa only [EReal.neg_lt_neg_iff] using he
  intro z hz
  by_cases ht : z.2 < 0
  · apply upperSemicontinuousWithinAt_iff_limsup_le.mpr
    rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos ht]
    exact Wiener.Comparison.constantFutureExtension_limsup_transfer Θ v m z (v z)
      (hb z ⟨hz, ht⟩).1 (upperSemicontinuousWithinAt_iff_limsup_le.mp (husc z ⟨hz, ht⟩))
  · by_cases hzero : z.2 = 0
    · apply upperSemicontinuousWithinAt_iff_limsup_le.mpr
      rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg ht, if_pos hzero]
      exact Wiener.Comparison.constantFutureExtension_limsup_transfer Θ v m z _
        (Wiener.Comparison.constantFutureExtension_joining_bounds Θ hΘ v m M hb z hz hzero).2.1 le_rfl
    · have hpos : 0 < z.2 := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hzero)
      intro a ha
      have hvz : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = (m : EReal) := by
        rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg ht, if_neg hzero]
      rw [hvz] at ha
      have he : ∀ᶠ y : PParabolic.Space n × ℝ in 𝓝 z, 0 < y.2 :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds hpos
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
      rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg (not_lt_of_gt hy), if_neg (ne_of_gt hy)]
      exact ha

private theorem constantFutureExtension_boundary {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) (m : ℝ)
    (g : PParabolic.Space n × ℝ → ℝ)
    (hmg : ∀ z ∈ closure Θ, m ≤ g z)
    (hbd : ∀ ξ ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ),
      Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ (g ξ : EReal)) :
    ∀ ξ ∈ frontier Θ,
      Filter.limsup (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) (𝓝[Θ] ξ) ≤ (g ξ : EReal) := by
  intro ξ hξ
  have hξcl : ξ ∈ closure Θ := hξ.1
  apply constantFutureExtension_limsup_transfer Θ v m ξ (g ξ : EReal)
    (EReal.coe_le_coe_iff.mpr (hmg ξ hξcl))
  by_cases hcl : ξ ∈ closure (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
  · apply hbd ξ
    refine ⟨hcl, ?_⟩
    intro hi
    exact hξ.2
      (interior_mono (show PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Θ from inter_subset_left) hi)
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hcl, Filter.limsup_bot]
    exact bot_le

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_negative_lsc_and_finite {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    LowerSemicontinuousOn (fun z => -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z) Θ ∧
    (∀ z ∈ Θ, -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≠ ⊥) ∧
    Θ ⊆ closure {z | z ∈ Θ ∧ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≠ ⊤} := by
  have husc := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_usc p Θ hΘ v m M hv hb
  have hbounds := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ v m M hb
  have htop (z) (hz : z ∈ Θ) : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≠ ⊤ :=
    ne_of_lt ((hbounds z hz).2.trans_lt (EReal.coe_lt_top _))
  have hbot (z) (hz : z ∈ Θ) : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe m).trans_le (hbounds z hz).1)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz a ha
    have ha' : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z < -a := by
      simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr ha
    exact (husc z hz (-a) ha').mono fun y hy => by
      simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hy
  · intro z hz he
    exact htop z hz (EReal.neg_eq_bot_iff.mp he)
  · intro z hz
    exact subset_closure ⟨hz, fun he => hbot z hz (EReal.neg_eq_top_iff.mp he)⟩

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box {n : ℕ} (a b : PParabolic.Space n)
    (s t : ℝ) (hst : s < t) :
    PParabolic.Analysis.Comparison.comparisonBoundary a b s t ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
  intro y hy
  rcases hy with hy | hy
  · exact ⟨hy.1, by rw [mem_singleton_iff.mp hy.2]; exact ⟨le_rfl, hst.le⟩⟩
  · exact ⟨hy.1.1, hy.2⟩

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) (m : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (a b : PParabolic.Space n) (s t : ℝ) (hab : ∀ i, a i < b i) (hst : s < t)
    (ht : t < 0) (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ Θ)
    (h : PParabolic.Space n × ℝ → ℝ) (hc : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hp : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hb : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y) :
    ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y := by
  have htime (y) (hy : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) : y.2 < 0 := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst] at hy
    exact hy.2.2.trans_lt ht
  have hcl : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ :=
    fun y hy => ⟨hbox hy, htime y hy⟩
  have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, (h y : EReal) ≤ -v y := by
    intro y hy
    have he := hb y hy
    rwa [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos (htime y (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))] at he
  intro y hy
  rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos (htime y (subset_closure hy))]
  exact hv.2.2.2 a b s t hab hst hcl h hc hp hbd y hy

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hbnd : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal))
    (a b : PParabolic.Space n) (s t : ℝ) (hst : s < t) (hs : 0 ≤ s)
    (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ Θ)
    (h : PParabolic.Space n × ℝ → ℝ) (hc : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hp : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hb : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y) :
    ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y := by
  have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, h y ≤ -m := by
    intro y hy
    have hlow := (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ v m M hbnd y
      (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))).1
    have he := (hb y hy).trans (EReal.neg_le_neg_iff.mpr hlow)
    exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_neg] using he)
  have hcmp := PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant p a b s t (-m) hst h hc hp hbd
  intro y hy
  have hpos : 0 < y.2 := hs.trans_lt hy.2.1
  rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg (not_lt_of_gt hpos), if_neg (ne_of_gt hpos)]
  simpa only [EReal.coe_neg] using EReal.coe_le_coe_iff.mpr (hcmp y hy)

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hsub : V ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ) (hp : PParabolic.IsPParabolic p U h) :
    PParabolic.IsPParabolic p V h := by
  open LocalEnergy.Weak in
    obtain ⟨hc, hloc, G, hG, heq⟩ := hp
    refine ⟨hc.mono hsub, ⟨?_, ?_⟩, G, ⟨?_, ?_⟩, ?_⟩
    · exact hloc.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    · intro D hD b T hb hc hcl
      exact hloc.2 D hD b T hb hc (hcl.trans hsub)
    · exact hG.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    · intro D hD b T hb hc hcl
      exact hG.2 D hD b T hb hc (hcl.trans hsub)
    · intro φ
      let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨φ.val, φ.property.1, φ.property.2.1,
        φ.property.2.2.trans hsub⟩
      have hV : (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p h G φ.val
          (fun hm => hy (φ.property.2.2 hm))
      have hU : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G ψ.val y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ.val y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p h G φ.val
          (fun hm => hy (hsub (φ.property.2.2 hm)))
      rw [hV, ← hU]
      exact heq ψ

private theorem constantFutureExtension_compare_past {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) (m : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (a b : PParabolic.Space n) (s t : ℝ) (hab : ∀ i, a i < b i) (_hst : s < t)
    (ht : 0 ≤ t) (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ Θ)
    (h : PParabolic.Space n × ℝ → ℝ) (hc : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hp : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hb : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y) :
    ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, y.2 < 0 → (h y : EReal) ≤ -v y := by
  intro y hy hy0
  let c := y.2 / 2
  have hyc : y.2 < c := by dsimp [c]; linarith
  have hc0 : c < 0 := by dsimp [c]; linarith
  have hsc : s < c := hy.2.1.trans hyc
  have hct : c ≤ t := hc0.le.trans ht
  have hsub : PParabolic.Analysis.Comparison.comparisonBox a b s c ⊆ PParabolic.Analysis.Comparison.comparisonBox a b s t :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le hct⟩
  have hsubcl := closure_mono hsub
  have hbdsub : PParabolic.Analysis.Comparison.comparisonBoundary a b s c ⊆ PParabolic.Analysis.Comparison.comparisonBoundary a b s t := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.trans hct⟩
  have hres := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box p Θ v m hv a b s c hab hsc hc0
    (hsubcl.trans hbox) h (hc.mono hsubcl) (PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ _ hsub h hp)
    (fun z hz => hb z (hbdsub hz)) y ⟨hy.1, hy.2.1, hyc⟩
  rwa [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos hy0] at hres

private theorem constantFutureExtension_compare_zero {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) (m : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (a b : PParabolic.Space n) (s t : ℝ) (hab : ∀ i, a i < b i) (hs : s < 0)
    (ht : 0 ≤ t) (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ Θ)
    (h : PParabolic.Space n × ℝ → ℝ) (hc : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hp : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hb : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y)
    (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a b) :
    (h (x, 0) : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m (x, 0) := by
  have hst : s < t := hs.trans_le ht
  have hzcl : (x, (0 : ℝ)) ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact ⟨subset_closure hx, hs.le, ht⟩
  have hsmall : ∀ᶠ y : PParabolic.Space n × ℝ in 𝓝 (x, (0 : ℝ)),
      y.1 ∈ PParabolic.Analysis.Comparison.spatialBox a b ∧ s < y.2 :=
    ((PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioi).mem_nhds ⟨hx, hs⟩
  have hmem : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ∈ 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (x, (0 : ℝ)) := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with y hy hyΘ
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact ⟨subset_closure hy.1, hy.2.le, hyΘ.2.le.trans ht⟩
  have hcont := (hc (x, 0) hzcl).mono_of_mem_nhdsWithin hmem
  have hlim : Tendsto (fun y : PParabolic.Space n × ℝ => (-h y : EReal))
      (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (x, (0 : ℝ))) (𝓝 (-h (x, 0) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hcont.neg
  have horder : ∀ᶠ y in 𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (x, (0 : ℝ)), v y ≤ (-h y : EReal) := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with y hy hyΘ
    have he := constantFutureExtension_compare_past p Θ v m hv a b s t hab hst ht hbox
      h hc hp hb y ⟨hy.1, hy.2, hyΘ.2.trans_le ht⟩ hyΘ.2
    simpa only [neg_neg, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr he
  have hupper : Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] (x, (0 : ℝ))) ≤ (-h (x, 0) : EReal) := by
    apply (Filter.limsup_le_iff).mpr
    intro c hc'
    filter_upwards [horder, hlim.eventually (gt_mem_nhds hc')] with y hy hyc
    exact hy.trans_lt hyc
  rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg (lt_irrefl (0 : ℝ)), if_pos rfl]
  have he := EReal.neg_le_neg_iff.mpr hupper
  simpa only [EReal.coe_neg, neg_neg] using he

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hbnd : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal))
    (a b : PParabolic.Space n) (s t : ℝ) (hab : ∀ i, a i < b i) (hs : s < 0)
    (ht : 0 ≤ t) (hbox : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ Θ)
    (h : PParabolic.Space n × ℝ → ℝ) (hc : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hp : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hb : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y) :
    ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, (h y : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y := by
  have hst : s < t := hs.trans_le ht
  have hlow (y) (hy : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) :
      -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m y ≤ (-m : ℝ) := by
    simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr
      ((PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ v m M hbnd y (hbox hy)).1)
  intro y hy
  by_cases hyneg : y.2 < 0
  · rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos hyneg]
    exact Wiener.Comparison.constantFutureExtension_compare_past p Θ v m hv a b s t hab hst ht hbox h hc hp hb y hy hyneg
  · by_cases hyzero : y.2 = 0
    · have he := Wiener.Comparison.constantFutureExtension_compare_zero p Θ v m hv a b s t hab hs ht hbox h hc hp hb y.1 hy.1
      simpa only [← hyzero] using he
    · have hypos : 0 < y.2 := lt_of_le_of_ne (le_of_not_gt hyneg) (Ne.symm hyzero)
      have htpos : 0 < t := hypos.trans hy.2.2
      have hsub : PParabolic.Analysis.Comparison.comparisonBox a b 0 t ⊆ PParabolic.Analysis.Comparison.comparisonBox a b s t :=
        fun z hz => ⟨hz.1, hs.trans hz.2.1, hz.2.2⟩
      have hsubcl := closure_mono hsub
      have hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b 0 t, h z ≤ -m := by
        intro z hz
        have hzcl := hsubcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b 0 t htpos hz)
        have he : (h z : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z := by
          rcases hz with hz | hz
          · have hz0 : z.2 = 0 := mem_singleton_iff.mp hz.2
            by_cases hx : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox a b
            · have he0 := Wiener.Comparison.constantFutureExtension_compare_zero p Θ v m hv a b s t hab hs ht
                hbox h hc hp hb z.1 hx
              simpa only [← hz0] using he0
            · apply hb z
              apply Or.inr
              refine ⟨⟨hz.1, ?_⟩, ?_⟩
              · rwa [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).interior_eq]
              · exact ⟨by rw [hz0]; exact hs.le, by rw [hz0]; exact ht⟩
          · exact hb z (Or.inr ⟨hz.1, hs.le.trans hz.2.1, hz.2.2⟩)
        exact EReal.coe_le_coe_iff.mp (he.trans (hlow z hzcl))
      have hres := PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant p a b 0 t (-m) htpos h (hc.mono hsubcl)
        (PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ _ hsub h hp) hbd y ⟨hy.1, hypos, hy.2.2⟩
      rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_neg hyneg, if_neg hyzero]
      simpa only [EReal.coe_neg] using EReal.coe_le_coe_iff.mpr hres

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.constant_future_extension_joining_and_boundary {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbounded : Bornology.IsBounded Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    (∀ z ∈ Θ, z.2 = 0 →
      (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z).NeBot ∧
      (m : EReal) ≤ Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z) ∧
      Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] z) ≤ (M : EReal)) ∧
    UpperSemicontinuousOn (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) Θ ∧
    PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) ∧
    (∀ z ∈ Θ, (m : EReal) ≤ PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ∧
      PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (max m M : ℝ)) ∧
    ∀ g : PParabolic.Space n × ℝ → ℝ, ContinuousOn g (closure Θ) →
      (∀ z ∈ closure Θ, m ≤ g z) →
      (∀ ξ ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ),
        Filter.limsup v (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ (g ξ : EReal)) →
      ∀ ξ ∈ frontier Θ,
        Filter.limsup (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) (𝓝[Θ] ξ) ≤ (g ξ : EReal) := by
  have _hbounded := hbounded
  refine ⟨fun z hz ht => Wiener.Comparison.constantFutureExtension_joining_bounds Θ hΘ v m M hb z hz ht,
    PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_usc p Θ hΘ v m M hv hb, ?_,
    PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ v m M hb, ?_⟩
  · have hstruct := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_negative_lsc_and_finite p Θ hΘ v m M hv hb
    refine ⟨hstruct.1, hstruct.2.1, hstruct.2.2, ?_⟩
    intro a b s t hab hst hbox h hc hp hbd
    by_cases ht : t < 0
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box p Θ v m hv a b s t hab hst
        ht hbox h hc hp hbd
    · by_cases hs : 0 ≤ s
      · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box p Θ hΘ v m M hb a b s t hst hs
          hbox h hc hp hbd
      · have hspast : s < 0 := lt_of_not_ge hs
        have htfuture : 0 ≤ t := le_of_not_gt ht
        exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box p Θ hΘ v m M hv hb a b s t hab
          hspast htfuture hbox h hc hp hbd
  · intro g _hg hmg hbd
    exact Wiener.Comparison.constantFutureExtension_boundary Θ v m g hmg hbd
end Wiener.Comparison

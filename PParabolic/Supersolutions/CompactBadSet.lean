/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison
private theorem upperSemicontinuousOn_sub_of_super_sub {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v w : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSuperparabolic p U v) (hw : PParabolic.IsSubparabolic p U w) :
    UpperSemicontinuousOn (fun z => w z - v z) U := by
  have hneg : UpperSemicontinuousOn (fun z => -v z) U :=
    (continuous_neg : Continuous (fun a : EReal => -a)).comp_lowerSemicontinuousOn_antitone hv.1 EReal.neg_strictAnti.antitone
  have hwu : UpperSemicontinuousOn w U := by
    have h := (continuous_neg : Continuous (fun a : EReal => -a)).comp_lowerSemicontinuousOn_antitone hw.1 EReal.neg_strictAnti.antitone
    have he : (fun a : EReal => -a) ∘ (fun z => -w z) = w := by
      funext z
      exact neg_neg (w z)
    rw [he] at h
    exact h
  exact hwu.add' hneg fun z hz => EReal.continuousAt_add
    (Or.inl (by simpa only [ne_eq, ← EReal.neg_eq_bot_iff] using hw.2.1 z hz))
    (Or.inr (by simpa only [ne_eq, EReal.neg_eq_top_iff] using hv.2.1 z hz))

theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_compact_bad_set {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (v w : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v)
    (hw : PParabolic.IsSubparabolic p U w) (T : ℝ)
    (hboundary : ∀ ζ ∈ frontier U, ζ.2 < T →
      ⊥ < Filter.liminf v (𝓝[U] ζ) ∧
      Filter.limsup w (𝓝[U] ζ) < ⊤ ∧
      Filter.limsup w (𝓝[U] ζ) ≤ Filter.liminf v (𝓝[U] ζ))
    (z0 : PParabolic.Space n × ℝ) (hz0 : z0 ∈ U) (ht0 : z0.2 < T)
    (hbad : v z0 < w z0) :
    ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) < w z0-v z0 ∧ ε < T-z0.2 ∧
      UpperSemicontinuousOn (fun z => w z-v z) U ∧
      IsCompact {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z} ∧
      {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z} ⊆ U ∧
      z0 ∈ {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z} := by
  have hus := Wiener.Comparison.upperSemicontinuousOn_sub_of_super_sub p U v w hv hw
  obtain ⟨a, ha0, hagap⟩ := EReal.exists_between_coe_real (EReal.sub_pos.mpr hbad)
  have ha : 0 < a := EReal.coe_lt_coe_iff.mp ha0
  obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min ha (sub_pos.mpr ht0))
  have hεgap : (ε : EReal) < w z0 - v z0 :=
    (EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le hε (min_le_left _ _))).trans hagap
  have hεtime : ε < T-z0.2 := lt_of_lt_of_le hε (min_le_right _ _)
  let F := {z ∈ U | z.2 ≤ T-ε ∧ (ε : EReal) ≤ w z-v z}
  have hFU : F ⊆ U := fun _ hz => hz.1
  have hclosed : IsClosed F := by
    apply isClosed_of_closure_subset
    intro z hz
    have hzU : z ∈ closure U := closure_mono hFU hz
    have hzt : z.2 ≤ T-ε :=
      closure_minimal (fun y (hy : y ∈ F) => hy.2.1)
        (isClosed_le continuous_snd continuous_const) hz
    have hfreq : ∃ᶠ y in 𝓝[U] z, (ε : EReal) ≤ w y-v y := by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.mp hz).mono fun y hy => ⟨hy.2.2, hy.1⟩
    have hlim : (ε : EReal) ≤ Filter.limsup (fun y => w y-v y) (𝓝[U] z) :=
      le_limsup_of_frequently_le' hfreq
    by_cases hzin : z ∈ U
    · exact ⟨hzin, hzt, hlim.trans (upperSemicontinuousWithinAt_iff_limsup_le.mp (hus z hzin))⟩
    · have hfront : z ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hzU, hzin⟩
      obtain ⟨hb, ht, horder⟩ := hboundary z hfront (by linarith only [hzt, hε0])
      have hn : Filter.limsup (fun y => -v y) (𝓝[U] z) ≠ ⊤ := by
        rw [show (fun y => -v y) = -v from rfl, EReal.limsup_neg]
        exact fun he => hb.ne' (EReal.neg_eq_top_iff.mp he)
      have hbound : Filter.limsup (fun y => w y-v y) (𝓝[U] z) ≤ 0 := by
        calc
          _ ≤ Filter.limsup w (𝓝[U] z) + Filter.limsup (fun y => -v y) (𝓝[U] z) :=
            EReal.limsup_add_le (Or.inr hn) (Or.inl ht.ne)
          _ = Filter.limsup w (𝓝[U] z) - Filter.liminf v (𝓝[U] z) := by
            rw [show (fun y => -v y) = -v from rfl, EReal.limsup_neg]; rfl
          _ ≤ 0 := EReal.sub_nonpos.mpr horder
      exact False.elim ((not_le_of_gt (EReal.coe_lt_coe_iff.mpr hε0)) (hlim.trans hbound))
  exact ⟨ε, hε0, hεgap, hεtime, hus,
    Metric.isCompact_of_isClosed_isBounded hclosed (hbU.subset hFU),
    hFU, hz0, by linarith only [hεtime], hεgap.le⟩
end Wiener.Comparison

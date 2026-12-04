/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.Properties
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.Analysis.EssentialLowerLimit
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.pastedMinimum {n : ℕ} (G : Set (PParabolic.Space n × ℝ))
    (v w : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) : EReal :=
  by
    classical
    exact if z ∈ G then min (v z) (w z) else v z

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, he hz ▸ hfin⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

private theorem superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U G : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (hG : IsOpen G) (hGU : G ⊆ U)
    (v w : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSuperparabolic p U v)
    (hw : PParabolic.IsSuperparabolic p G w) (hV : LowerSemicontinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w) U) :
    (∀ z ∈ U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≠ ⊥) ∧
    (∀ z ∈ U, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≤ v z) ∧
    (∀ z ∈ U, v z ≠ ⊤ → PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≠ ⊤) ∧
    U ⊆ closure {z | z ∈ U ∧ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≠ ⊤} ∧
    ∀ (lo hi : PParabolic.Space n) (s t : ℝ), (∀ i, lo i < hi i) → s < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U →
      ∀ h : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, (h z : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z) →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, (h z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G, (h z : EReal) ≤ w z) := by
  classical
  have hVle (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≤ v z := by
    by_cases hzg : z ∈ G
    · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg]
    · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg]
  have hboxCompare :
      ∀ (lo hi : PParabolic.Space n) (s t : ℝ), (∀ i, lo i < hi i) → s < t →
        closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U →
        ∀ h : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h →
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
            (h z : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z) →
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, (h z : EReal) ≤ v z := by
    intro lo hi s t hlohi hst hbox h hcont hpara hbd z hz
    apply hv.2.2.2 lo hi s t hlohi hst hbox h hcont hpara ?_ z hz
    intro y hy
    exact (hbd y hy).trans (hVle y (hbox
      (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)))
  refine ⟨?_, hVle, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzg : z ∈ G
    · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg] using
        (ne_of_gt (lt_min (bot_lt_iff_ne_bot.mpr (hv.2.1 z (hGU hzg)))
          (bot_lt_iff_ne_bot.mpr (hw.2.1 z hzg))))
    · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg] using hv.2.1 z hz
  · intro z hz hvfinite
    exact ne_top_of_le_ne_top hvfinite (hVle z hz)
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, ne_top_of_le_ne_top hfinite (hVle z hz)⟩
  · intro lo hi s t hlohi hst hbox h hcont hpara hbd
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox lo hi s t
    let O : Set (PParabolic.Space n × ℝ) := Q ∩ G
    have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
    have hOopen : IsOpen O := hQopen.inter hG
    have hOU : O ⊆ U := fun z hz => hbox (subset_closure hz.1)
    have hOG : O ⊆ G := inter_subset_right
    have hOQ : O ⊆ Q := inter_subset_left
    have hQcl : IsCompact (closure Q) := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
      exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
    have hObounded : Bornology.IsBounded O := hQcl.isBounded.subset
      (hOQ.trans subset_closure)
    have hQeq : Q = PParabolic.Analysis.Comparison.comparisonBox lo hi s t := rfl
    have hQinside : closure Q ⊆ U := by simpa only [Q] using hbox
    have hWeakSub : PParabolic.IsWeakSubsolution p Q h := by
      rcases hpara.2 with ⟨hB, H, hH, heq⟩
      exact ⟨hB, H, hH, fun φ hφ => (heq φ).le⟩
    have hWeakNegSuper : PParabolic.IsWeakSupersolution p Q (fun z => -h z) :=
      (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p Q (fun z => -h z)).mpr (by
        simpa only [neg_neg] using hWeakSub)
    have hlower : ∀ z ∈ Q, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict V, m ≤ -h y := by
      intro z hz
      have hAt : ContinuousAt h z := (hcont z (subset_closure hz)).continuousAt
        (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
      let m : ℝ := -h z - 1
      have hev : {y : PParabolic.Space n × ℝ | dist (h y) (h z) < 1} ∈ 𝓝 z := by
        have hh := hAt.eventually (Metric.ball_mem_nhds (h z)
          (by norm_num : (0 : ℝ) < 1))
        exact hh
      obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, m, ?_⟩
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      have hynear : dist (h y) (h z) < 1 := hrsub hy
      have hyabs : |h y - h z| < 1 := by simpa only [Real.dist_eq] using hynear
      have hylower := (abs_lt.mp hyabs).2
      dsimp [m]
      linarith
    obtain ⟨r, hrrep, hrSuper⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source hn p Q hQopen (fun z => -h z) hWeakNegSuper hlower
    have hNegEq : EqOn r (fun z => -(h z : EReal)) Q := by
      intro z hz
      have hAt : ContinuousAt (fun y => -h y) z :=
        (hcont z (subset_closure hz)).neg.continuousAt
          (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
      rw [hrrep ⟨z, hz⟩]
      simpa only [EReal.coe_neg] using
        (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
          Q hQopen (fun y => -h y) ⟨z, hz⟩ hAt)
    have hNegSuper : PParabolic.IsSuperparabolic p Q (fun z => -(h z : EReal)) :=
      Wiener.Comparison.superparabolic_congr_on hrSuper hNegEq
    have hNegSuperO := Wiener.Comparison.superparabolic_restrict_open hNegSuper hOopen hOQ
    have hSubO : PParabolic.IsSubparabolic p O (fun z => (h z : EReal)) := by
      change PParabolic.IsSuperparabolic p O (fun z => -((h z : EReal)))
      simpa only [neg_neg] using hNegSuperO
    have hWsuperO : PParabolic.IsSuperparabolic p O w :=
      Wiener.Comparison.superparabolic_restrict_open hw hOopen hOG
    have hCastUSC : UpperSemicontinuousOn (fun z => (h z : EReal)) (closure Q) :=
      (continuous_coe_real_ereal.comp_continuousOn hcont).upperSemicontinuousOn
    have hBoundary : ∀ ζ ∈ frontier O, ζ.2 < t →
        ⊥ < Filter.liminf w (𝓝[O] ζ) ∧
        Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) < ⊤ ∧
        Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ Filter.liminf w (𝓝[O] ζ) := by
      intro ζ hζ hζt
      have hζQcl : ζ ∈ closure Q := (closure_mono hOQ) hζ.1
      have hζU : ζ ∈ U := hQinside hζQcl
      have hζprod : ζ ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s t := by
        simpa only [Q, PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] using hζQcl
      have htime : s ≤ ζ.2 ∧ ζ.2 ≤ t := by
        exact hζprod.2
      have hnotO : ζ ∉ O := by
        rw [hOopen.frontier_eq] at hζ
        exact hζ.2
      have hQboundary : ζ ∉ Q → ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
        intro hζnotQ
        rw [PParabolic.Analysis.Comparison.comparisonBoundary]
        rcases eq_or_lt_of_le htime.1 with hEq | hgt
        · left
          exact ⟨hζprod.1, by simp [hEq]⟩
        · have hxnot : ζ.1 ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := by
            intro hx
            apply hζnotQ
            change ζ.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ ζ.2 ∈ Ioo s t
            exact ⟨hx, hgt, hζt⟩
          right
          have hxfront : ζ.1 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
            rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]
            exact ⟨hζprod.1, hxnot⟩
          exact ⟨hxfront, htime.1, htime.2⟩
      have hVat : (h ζ : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ := by
        by_cases hζG : ζ ∈ G
        · by_cases hζQ : ζ ∈ Q
          · exact False.elim (hnotO ⟨hζQ, hζG⟩)
          · have hbdryV := hbd ζ (hQboundary hζQ)
            simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hbdryV
        · by_cases hζQ : ζ ∈ Q
          · have hQcomp := hboxCompare lo hi s t hlohi hst hbox h hcont hpara hbd
            have hle := hQcomp ζ hζQ
            simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hle
          · have hbdryV := hbd ζ (hQboundary hζQ)
            simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hbdryV
      have hWlower : (h ζ : EReal) ≤ Filter.liminf w (𝓝[O] ζ) := by
        apply le_of_forall_lt
        intro c hc
        obtain ⟨r0, hcr0, hr0h⟩ := EReal.exists_between_coe_real hc
        have hev : ∀ᶠ y in 𝓝[O] ζ, (r0 : EReal) ≤ w y := by
          by_cases hζG : ζ ∈ G
          · have hζQ : ζ ∉ Q := by
              intro hzq
              exact hnotO ⟨hzq, hζG⟩
            have hζval : (h ζ : EReal) ≤ w ζ := by
              have hmin : (h ζ : EReal) ≤ min (v ζ) (w ζ) := by
                simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hVat
              exact hmin.trans (min_le_right _ _)
            have hcw : (r0 : EReal) < w ζ := hr0h.trans_le hζval
            have hGevent : ∀ᶠ y in 𝓝[G] ζ, (r0 : EReal) < w y :=
              lowerSemicontinuousWithinAt_iff.mp (hw.1 ζ hζG) (r0 : EReal) hcw
            have hOevent := hGevent.filter_mono (nhdsWithin_mono ζ hOG)
            exact hOevent.mono fun y hy => hy.le
          · have hUevent : ∀ᶠ y in 𝓝[U] ζ,
                (r0 : EReal) < PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w y :=
              lowerSemicontinuousWithinAt_iff.mp (hV ζ hζU) (r0 : EReal)
                (hr0h.trans_le hVat)
            have hOevent := hUevent.filter_mono (nhdsWithin_mono ζ hOU)
            filter_upwards [hOevent, eventually_mem_nhdsWithin] with y hy hyO
            have hmin : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w y ≤ w y := by
              simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hOG hyO]
            exact lt_of_lt_of_le hy hmin |>.le
        exact hcr0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
      have hlimsup : Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤
          (h ζ : EReal) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp
          ((hCastUSC ζ hζQcl).mono (hOQ.trans subset_closure))
      exact ⟨(EReal.bot_lt_coe (h ζ)).trans_le hWlower,
        hlimsup.trans_lt (EReal.coe_lt_top (h ζ)), hlimsup.trans hWlower⟩
    have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp O hOopen hObounded
      w (fun z => (h z : EReal)) hWsuperO hSubO t hBoundary
    have hQcmp : ∀ z ∈ Q ∩ G, (h z : EReal) ≤ w z := by
      intro z hz
      exact hcmp z hz hz.1.2.2
    exact ⟨hboxCompare lo hi s t hlohi hst hbox h hcont hpara hbd, hQcmp⟩

end Wiener.Comparison

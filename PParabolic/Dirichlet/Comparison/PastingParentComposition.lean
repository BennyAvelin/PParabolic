/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.ParabolicPastingComparison
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

/-- For superparabolic `v` and `w` on `U` and `G` whose pasted minimum is lower
semicontinuous, a continuous p-parabolic function below that minimum on a box
boundary is below `w` on the box intersected with `G`; the corresponding
negative-sign statement holds for subparabolic functions. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.pasting_parent_comparison_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U G : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hG : IsOpen G) (hGU : G ⊆ U) :
    (∀ (v w : PParabolic.Space n × ℝ → EReal), PParabolic.IsSuperparabolic p U v →
      PParabolic.IsSuperparabolic p G w →
      LowerSemicontinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w) U →
      ∀ (lo hi : PParabolic.Space n) (s t : ℝ), (∀ i, lo i < hi i) → s < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U →
      ∀ (h : PParabolic.Space n × ℝ → ℝ),
        ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          (h z : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z) →
        (∀ ζ ∈ frontier (PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G), ζ.2 < t →
          ((ζ ∈ G →
              ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t ∧
              w ζ ≤ Filter.liminf w (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) ∧
              (h ζ : EReal) ≤ w ζ) ∧
           (ζ ∉ G →
              PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ ≤
                Filter.liminf w (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) ∧
              PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ = v ζ ∧
              (h ζ : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ) ∧
           (⊥ < Filter.liminf w (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) ∧
            Filter.limsup (fun z => (h z : EReal))
              (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) < ⊤ ∧
            Filter.limsup (fun z => (h z : EReal))
              (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) ≤
                Filter.liminf w (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) ∧
            ⊥ < Filter.limsup (fun z => (h z : EReal))
              (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) ∧
            Filter.limsup (fun z => (h z : EReal))
              (𝓝[PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G] ζ) = (h ζ : EReal)))) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t ∩ G, (h z : EReal) ≤ w z) ∧
        (∀ z ∈ G, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≤ w z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t,
          (h z : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z)) ∧
    (∀ (f g : PParabolic.Space n × ℝ → EReal), PParabolic.IsSubparabolic p U f →
      PParabolic.IsSubparabolic p G g →
      LowerSemicontinuousOn
        (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun z => -f z) (fun z => -g z)) U →
      PParabolic.IsSubparabolic p U
        (fun z => -PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun y => -f y) (fun y => -g y) z)) := by
  classical
  constructor
  · intro v w hv hw hV lo hi s t hlohi hst hbox h hcont hpara hbd
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox lo hi s t
    let O : Set (PParabolic.Space n × ℝ) := Q ∩ G
    have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
    have hOopen : IsOpen O := hQopen.inter hG
    have hOQ : O ⊆ Q := inter_subset_left
    have hOG : O ⊆ G := inter_subset_right
    have hOU : O ⊆ U := fun z hz => hbox (subset_closure hz.1)
    have hstep := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step hn p hp U G hU hG hGU v w hv hw hV
    have hQcmp : ∀ z ∈ Q, (h z : EReal) ≤ v z :=
      (hstep.2.2.2.2 lo hi s t hlohi hst hbox h hcont hpara hbd).1
    have hQcl : closure Q ⊆ U := hbox
    have hCastUSC : UpperSemicontinuousOn (fun z => (h z : EReal)) (closure Q) :=
      (continuous_coe_real_ereal.comp_continuousOn hcont).upperSemicontinuousOn
    have hBoundary : ∀ ζ ∈ frontier O, ζ.2 < t →
        ((ζ ∈ G → ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t ∧
            w ζ ≤ Filter.liminf w (𝓝[O] ζ) ∧ (h ζ : EReal) ≤ w ζ) ∧
         (ζ ∉ G → PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ ≤ Filter.liminf w (𝓝[O] ζ) ∧
            PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ = v ζ ∧
            (h ζ : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ) ∧
         (⊥ < Filter.liminf w (𝓝[O] ζ) ∧
          Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) < ⊤ ∧
          Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ Filter.liminf w (𝓝[O] ζ) ∧
          ⊥ < Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ∧
          Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) = (h ζ : EReal))) := by
      intro ζ hζ hζt
      have hζQcl : ζ ∈ closure Q := (closure_mono hOQ) hζ.1
      have hζU : ζ ∈ U := hQcl hζQcl
      have hζprod : ζ ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s t := by
        simpa only [Q, PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] using hζQcl
      have htime : s ≤ ζ.2 ∧ ζ.2 ≤ t := hζprod.2
      have hnotO : ζ ∉ O := by
        rw [hOopen.frontier_eq] at hζ
        exact hζ.2
      have hQboundary (hζnotQ : ζ ∉ Q) : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
        rw [PParabolic.Analysis.Comparison.comparisonBoundary]
        rcases eq_or_lt_of_le htime.1 with hEq | hgt
        · exact Or.inl ⟨hζprod.1, by simp [hEq]⟩
        · have hxnot : ζ.1 ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := by
            intro hx
            apply hζnotQ
            change ζ.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ ζ.2 ∈ Ioo s t
            exact ⟨hx, hgt, hζt⟩
          have hxfront : ζ.1 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
            rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]
            exact ⟨hζprod.1, hxnot⟩
          exact Or.inr ⟨hxfront, htime.1, htime.2⟩
      have hVat : (h ζ : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ := by
        by_cases hζG : ζ ∈ G
        · by_cases hζQ : ζ ∈ Q
          · exact False.elim (hnotO ⟨hζQ, hζG⟩)
          · exact hbd ζ (hQboundary hζQ)
        · by_cases hζQ : ζ ∈ Q
          · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hQcmp ζ hζQ
          · exact hbd ζ (hQboundary hζQ)
      have hWlower : (h ζ : EReal) ≤ Filter.liminf w (𝓝[O] ζ) := by
        apply le_of_forall_lt
        intro c hc
        obtain ⟨r0, hcr0, hr0h⟩ := EReal.exists_between_coe_real hc
        have hev : ∀ᶠ y in 𝓝[O] ζ, (r0 : EReal) ≤ w y := by
          by_cases hζG : ζ ∈ G
          · have hζQ : ζ ∉ Q := by
              intro hζq
              exact hnotO ⟨hζq, hζG⟩
            have hmin : (h ζ : EReal) ≤ min (v ζ) (w ζ) := by
              simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hVat
            have hζw : (h ζ : EReal) ≤ w ζ := hmin.trans (min_le_right _ _)
            have hcw : (r0 : EReal) < w ζ := hr0h.trans_le hζw
            have hGevent : ∀ᶠ y in 𝓝[G] ζ, (r0 : EReal) < w y :=
              lowerSemicontinuousWithinAt_iff.mp (hw.1 ζ hζG) (r0 : EReal) hcw
            have hOevent := hGevent.filter_mono (nhdsWithin_mono ζ hOG)
            exact hOevent.mono fun _ hy => hy.le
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
      have hO_ne : (𝓝[O] ζ).NeBot := by
        apply nhdsWithin_neBot.mpr
        intro S hS
        obtain ⟨y, hyS, hyO⟩ := mem_closure_iff_nhds.mp hζ.1 S hS
        exact ⟨y, hyS, hyO⟩
      let : (𝓝[O] ζ).NeBot := hO_ne
      have hHcontE : ContinuousOn (fun z => (h z : EReal)) (closure Q) :=
        continuous_coe_real_ereal.comp_continuousOn hcont
      have hHlimit : Tendsto (fun z => (h z : EReal)) (𝓝[O] ζ)
          (𝓝 (h ζ : EReal)) :=
        (hHcontE ζ hζQcl).mono_left (nhdsWithin_mono ζ (hOQ.trans subset_closure))
      have hlimsupEq : Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) =
          (h ζ : EReal) := hHlimit.limsup_eq
      have hbotlim : ⊥ < Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) := by
        rw [hlimsupEq]
        exact EReal.bot_lt_coe (h ζ)
      have hGboundary : ζ ∈ G → ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
        intro hζG
        apply hQboundary
        intro hζQ
        exact hnotO ⟨hζQ, hζG⟩
      have hHleW : ζ ∈ G → (h ζ : EReal) ≤ w ζ := by
        intro hζG
        have hmin : (h ζ : EReal) ≤ min (v ζ) (w ζ) := by
          simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using hVat
        exact hmin.trans (min_le_right _ _)
      have hWvalueLower : ζ ∈ G → w ζ ≤ Filter.liminf w (𝓝[O] ζ) := by
        intro hζG
        apply le_of_forall_lt
        intro c hc
        obtain ⟨r0, hcr0, hr0w⟩ := EReal.exists_between_coe_real hc
        have hGevent : ∀ᶠ y in 𝓝[G] ζ, (r0 : EReal) < w y :=
          lowerSemicontinuousWithinAt_iff.mp (hw.1 ζ hζG) (r0 : EReal) hr0w
        have hOevent := hGevent.filter_mono (nhdsWithin_mono ζ hOG)
        exact hcr0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
          (hOevent.mono fun _ hy => hy.le))
      have hVvalueLower : ζ ∉ G →
          PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ ≤ Filter.liminf w (𝓝[O] ζ) := by
        intro _hζnotG
        apply le_of_forall_lt
        intro c hc
        obtain ⟨r0, hcr0, hr0V⟩ := EReal.exists_between_coe_real hc
        have hUevent : ∀ᶠ y in 𝓝[U] ζ,
            (r0 : EReal) < PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w y :=
          lowerSemicontinuousWithinAt_iff.mp (hV ζ hζU) (r0 : EReal) hr0V
        have hOevent := hUevent.filter_mono (nhdsWithin_mono ζ hOU)
        have hev : ∀ᶠ y in 𝓝[O] ζ, (r0 : EReal) ≤ w y := by
          filter_upwards [hOevent, eventually_mem_nhdsWithin] with y hy hyO
          have hmin : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w y ≤ w y := by
            simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hOG hyO]
          exact (lt_of_lt_of_le hy hmin).le
        exact hcr0.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
      have hVeq : ζ ∉ G → PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w ζ = v ζ := by
        intro hζnotG
        simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζnotG]
      exact ⟨(fun hζG => ⟨hGboundary hζG, hWvalueLower hζG, hHleW hζG⟩),
        (fun hζnotG => ⟨hVvalueLower hζnotG, hVeq hζnotG, hVat⟩),
        ⟨(EReal.bot_lt_coe (h ζ)).trans_le hWlower,
         hlimsup.trans_lt (EReal.coe_lt_top (h ζ)), hlimsup.trans hWlower,
         hbotlim, hlimsupEq⟩⟩
    have hWcmp := PParabolic.Dirichlet.Internal.Comparison.pasting_e1_use_site_source hn p hp U G hU hG hGU v w hv hw hV
      lo hi s t hlohi hst hbox h hcont hpara hbd
    have hVleW : ∀ z ∈ G, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z ≤ w z := by
      intro z hz
      simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hz]
    have hVcmp : ∀ z ∈ Q, (h z : EReal) ≤ PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w z := by
      intro z hz
      by_cases hzg : z ∈ G
      · simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzg]
        exact le_min (hQcmp z hz) (hWcmp z ⟨hz, hzg⟩)
      · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg] using hQcmp z hz
    exact ⟨hBoundary, hWcmp, hVleW, hVcmp⟩
  · intro f g hf hg hmin
    have hdualStep := PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_comparison_step hn p hp U G hU hG hGU
      (fun z => -f z) (fun z => -g z) hf hg hmin
    have hdualSuper : PParabolic.IsSuperparabolic p U
        (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun z => -f z) (fun z => -g z)) := by
      refine ⟨hmin, hdualStep.1, hdualStep.2.2.2.1, ?_⟩
      intro a b s t hab hst hcl k hkcont hkpara hkbd z hz
      have hcomp := hdualStep.2.2.2.2 a b s t hab hst hcl k hkcont hkpara hkbd
      by_cases hzg : z ∈ G
      · simp only [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, if_pos hzg]
        exact le_min (hcomp.1 z hz) (hcomp.2 z ⟨hz, hzg⟩)
      · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzg] using hcomp.1 z hz
    change PParabolic.IsSuperparabolic p U
      (fun z => -(-PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun y => -f y) (fun y => -g y) z))
    simpa only [neg_neg] using hdualSuper


end Wiener.Comparison

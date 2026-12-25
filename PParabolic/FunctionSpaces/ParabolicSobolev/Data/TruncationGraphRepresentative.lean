/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Homogeneous truncation estimate for a general parameter. -/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TruncatedFieldGradient
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.CutoffAdmissibility
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener

/-- A finite hinge presentation of a continuous piecewise-affine function that
vanishes at zero. The `breakpointDerivative` field records any finite values
at the finitely many corners. -/
private def hinge (c t : ℝ) : ℝ := max (t - c) 0 - max (-c) 0

private def affineAway (β : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ∀ a b : ℝ, a < b → (∀ c ∈ S, c ∉ Ioo a b) →
    ∃ m k : ℝ, ∀ t ∈ Icc a b, β t = m * t + k

private theorem affineAway_empty_rep {β : ℝ → ℝ}
    (h0 : β 0 = 0) (hp : affineAway β ∅) :
    ∃ m : ℝ, ∀ t : ℝ, β t = m * t := by
  let m := β 1
  refine ⟨m, ?_⟩
  intro t
  let a := min t 0 - 1
  let b := max t 1 + 1
  have hab : a < b := by
    dsimp [a, b]
    have h1 : min t 0 ≤ 0 := min_le_right t 0
    have h2 : max t 1 ≥ 1 := le_max_right t 1
    linarith
  obtain ⟨m', k', hline⟩ := hp a b hab (by simp)
  have h0mem : (0 : ℝ) ∈ Icc a b := by
    constructor
    · dsimp [a]
      linarith [min_le_right t 0]
    · dsimp [b]
      linarith [le_max_right t 1]
  have h1mem : (1 : ℝ) ∈ Icc a b := by
    constructor
    · dsimp [a]
      linarith [min_le_right t 0]
    · dsimp [b]
      linarith [le_max_right t 1]
  have htmem : t ∈ Icc a b := by
    constructor
    · dsimp [a]
      linarith [min_le_left t 0]
    · dsimp [b]
      linarith [le_max_left t 1]
  have hk : k' = 0 := by
    have := hline 0 h0mem
    rw [h0] at this
    simp at this
    exact this.symm
  have hm : m' = m := by
    have := hline 1 h1mem
    dsimp [m] at *
    rw [hk] at this
    simp at this
    exact this.symm
  rw [hline t htmem, hm, hk]
  simp [m]

private theorem exists_radius_avoiding_finset (c : ℝ) (s : Finset ℝ)
    (hcs : ∀ d ∈ s, d ≠ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ∈ s, δ ≤ |d - c| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert d s hd ih =>
      have hdc : d ≠ c := hcs d (by simp)
      have hrest : ∀ e ∈ s, e ≠ c := by
        intro e he
        exact hcs e (by simp [he])
      obtain ⟨δ, hδ, hδs⟩ := ih hrest
      let ρ := min δ (|d - c| / 2)
      refine ⟨ρ, ?_, ?_⟩
      · dsimp [ρ]
        apply lt_min hδ
        have : 0 < |d - c| := abs_pos.mpr (sub_ne_zero.mpr hdc)
        linarith
      · intro e he
        simp only [Finset.mem_insert] at he
        rcases he with he | he
        · subst e
          dsimp [ρ]
          have : 0 ≤ |d - c| := abs_nonneg _
          linarith [min_le_right δ (|d - c| / 2)]
        · dsimp [ρ]
          exact (min_le_left δ (|d - c| / 2)).trans (hδs e he)

private theorem affineAway_sub_hinge {β : ℝ → ℝ} {s : Finset ℝ}
    {c : ℝ} (hc : c ∉ s) (hβ : affineAway β (insert c s)) :
    ∃ j : ℝ, affineAway (fun t => β t - j * hinge c t) s := by
  have hcs : ∀ d ∈ s, d ≠ c := by
    intro d hd hdc
    subst d
    exact hc hd
  obtain ⟨δ, hδ, hδs⟩ := exists_radius_avoiding_finset c s hcs
  have hleftLocal : ∀ d ∈ insert c s, d ∉ Ioo (c - δ) c := by
    intro d hd hdi
    simp only [Finset.mem_insert] at hd
    rcases hd with hdc | hd
    · have hcc : c < c := by simpa [hdc] using hdi.2
      exact lt_irrefl c hcc
    · have hdist := hδs d hd
      rw [abs_of_neg (sub_neg.mpr hdi.2)] at hdist
      have hneg : -(d - c) = c - d := by ring
      rw [hneg] at hdist
      linarith [hdi.1]
  have hrightLocal : ∀ d ∈ insert c s, d ∉ Ioo c (c + δ) := by
    intro d hd hdi
    simp only [Finset.mem_insert] at hd
    rcases hd with hdc | hd
    · have hcc : c < c := by simpa [hdc] using hdi.1
      exact lt_irrefl c hcc
    · have hdist := hδs d hd
      rw [abs_of_pos (sub_pos.mpr hdi.1)] at hdist
      linarith [hdi.2]
  obtain ⟨mL, kL, hL⟩ := hβ (c - δ) c (by linarith) hleftLocal
  obtain ⟨mR, kR, hR⟩ := hβ c (c + δ) (by linarith) hrightLocal
  let J := mR - mL
  refine ⟨J, ?_⟩
  intro a b hab hs
  by_cases hcin : c ∈ Ioo a b
  · have hac : a < c := hcin.1
    have hcb : c < b := hcin.2
    have hleftBreak : ∀ d ∈ insert c s, d ∉ Ioo a c := by
      intro d hd hdi
      simp only [Finset.mem_insert] at hd
      rcases hd with hdc | hd
      · have hcc : c < c := by simpa [hdc] using hdi.2
        exact lt_irrefl c hcc
      · exact hs d hd ⟨hdi.1, hdi.2.trans hcb⟩
    have hrightBreak : ∀ d ∈ insert c s, d ∉ Ioo c b := by
      intro d hd hdi
      simp only [Finset.mem_insert] at hd
      rcases hd with hdc | hd
      · have hcc : c < c := by simpa [hdc] using hdi.1
        exact lt_irrefl c hcc
      · exact hs d hd ⟨hac.trans hdi.1, hdi.2⟩
    obtain ⟨m1, k1, h1⟩ := hβ a c hac hleftBreak
    obtain ⟨m2, k2, h2⟩ := hβ c b hcb hrightBreak
    let y := (max a (c - δ) + c) / 2
    have hybase : max a (c - δ) < c :=
      max_lt_iff.mpr ⟨hac, by linarith⟩
    have hyL : y ∈ Icc (c - δ) c := by
      constructor
      · dsimp [y]
        have : c - δ ≤ max a (c - δ) := le_max_right a (c - δ)
        linarith
      · dsimp [y]
        linarith
    have hy1 : y ∈ Icc a c := by
      constructor
      · dsimp [y]
        have : a ≤ max a (c - δ) := le_max_left a (c - δ)
        linarith
      · dsimp [y]
        linarith
    have hyc : y ≠ c := by dsimp [y]; linarith
    have hcL : c ∈ Icc (c - δ) c := by constructor <;> linarith
    have hc1 : c ∈ Icc a c := by constructor <;> linarith
    have heqY : m1 * y + k1 = mL * y + kL := by
      calc m1 * y + k1 = β y := (h1 y hy1).symm
        _ = mL * y + kL := hL y hyL
    have heqC : m1 * c + k1 = mL * c + kL := by
      calc m1 * c + k1 = β c := (h1 c hc1).symm
        _ = mL * c + kL := hL c hcL
    have hprodL : (m1 - mL) * (y - c) = 0 := by
      linear_combination heqY - heqC
    have hm1 : m1 = mL := by
      rcases mul_eq_zero.mp hprodL with h | h
      · linarith
      · exact False.elim ((sub_ne_zero.mpr hyc) h)
    let z := (c + min b (c + δ)) / 2
    have hzbase : c < min b (c + δ) :=
      lt_min_iff.mpr ⟨hcb, by linarith⟩
    have hzR : z ∈ Icc c (c + δ) := by
      constructor
      · dsimp [z]; linarith
      · dsimp [z]
        have : min b (c + δ) ≤ c + δ := min_le_right b (c + δ)
        linarith
    have hz2 : z ∈ Icc c b := by
      constructor
      · dsimp [z]; linarith
      · dsimp [z]
        have : min b (c + δ) ≤ b := min_le_left b (c + δ)
        linarith
    have hzc : z ≠ c := by dsimp [z]; linarith
    have hcR : c ∈ Icc c (c + δ) := by constructor <;> linarith
    have hc2 : c ∈ Icc c b := by constructor <;> linarith
    have heqZ : m2 * z + k2 = mR * z + kR := by
      calc m2 * z + k2 = β z := (h2 z hz2).symm
        _ = mR * z + kR := hR z hzR
    have heqC' : m2 * c + k2 = mR * c + kR := by
      calc m2 * c + k2 = β c := (h2 c hc2).symm
        _ = mR * c + kR := hR c hcR
    have hprodR : (m2 - mR) * (z - c) = 0 := by
      linear_combination heqZ - heqC'
    have hm2 : m2 = mR := by
      rcases mul_eq_zero.mp hprodR with h | h
      · linarith
      · exact False.elim ((sub_ne_zero.mpr hzc) h)
    have hLtc : ∀ x ∈ Icc a c, hinge c x = -max (-c) 0 := by
      intro x hx
      simp [hinge, max_eq_right (sub_nonpos.mpr hx.2)]
    have hRtc : ∀ x ∈ Icc c b, hinge c x = (x - c) - max (-c) 0 := by
      intro x hx
      simp [hinge, max_eq_left (sub_nonneg.mpr hx.1)]
    have hK1 : k1 = β c - m1 * c := by
      have hEq := h1 c hc1
      linarith
    have hK2 : k2 = β c - mR * c := by
      have hEq := h2 c hc2
      rw [hm2] at hEq
      linarith
    refine ⟨mL, β c - mL * c + J * max (-c) 0, ?_⟩
    intro t ht
    by_cases htc : t ≤ c
    · have htac : t ∈ Icc a c := ⟨ht.1, htc⟩
      change β t - J * hinge c t = _
      rw [h1 t htac, hLtc t htac]
      dsimp [J]
      rw [hK1, hm1]
      ring
    · have hct : c ≤ t := le_of_not_ge htc
      have htcb : t ∈ Icc c b := ⟨hct, ht.2⟩
      change β t - J * hinge c t = _
      rw [h2 t htcb, hRtc t htcb]
      dsimp [J]
      rw [hm2, hK2]
      ring
  · have hcin' : ¬ (a < c ∧ c < b) := by simpa [Ioo] using hcin
    obtain ⟨m, k, hline⟩ := hβ a b hab (by
      intro d hd
      simp only [Finset.mem_insert] at hd
      rcases hd with hdc | hd
      · simpa [hdc] using hcin
      · exact hs d hd)
    rcases not_and_or.mp hcin' with hca | hcb
    · have hca' : c ≤ a := le_of_not_gt hca
      refine ⟨m - J, k + J * c + J * max (-c) 0, ?_⟩
      intro x hx
      change β x - J * hinge c x = _
      have hhinge : hinge c x = (x - c) - max (-c) 0 := by
        simp [hinge, max_eq_left (sub_nonneg.mpr (hca'.trans hx.1))]
      rw [hline x hx, hhinge]
      ring

    · have hcb' : b ≤ c := le_of_not_gt hcb
      refine ⟨m, k + J * max (-c) 0, ?_⟩
      intro x hx
      change β x - J * hinge c x = _
      have hhinge : hinge c x = -max (-c) 0 := by
        simp [hinge, max_eq_right (sub_nonpos.mpr (hx.2.trans hcb'))]
      rw [hline x hx, hhinge]
      ring

private theorem exists_hinge_representation {β : ℝ → ℝ} (S : Finset ℝ)
    (h0 : β 0 = 0) (hβ : affineAway β S) :
    ∃ m : ℝ, ∃ jump : ℝ → ℝ, ∀ t : ℝ,
      β t = m * t + ∑ c ∈ S, jump c * hinge c t := by
  classical
  revert β h0 hβ
  induction S using Finset.induction_on with
  | empty =>
      intro β h0 hβ
      obtain ⟨m, hm⟩ := affineAway_empty_rep h0 hβ
      refine ⟨m, fun _ => 0, ?_⟩
      intro t
      simpa using hm t
  | @insert c S hc ih =>
      intro β h0 hβ
      obtain ⟨j, hγpiece⟩ := affineAway_sub_hinge hc hβ
      let γ : ℝ → ℝ := fun t => β t - j * hinge c t
      have hγ0 : γ 0 = 0 := by
        simp [γ, hinge, h0]
      obtain ⟨m, jump, hγrep⟩ := ih hγ0 hγpiece
      let newJump : ℝ → ℝ := fun d => if d = c then j else jump d
      have hsum (t : ℝ) :
          (∑ d ∈ insert c S, newJump d * hinge d t) =
            j * hinge c t + ∑ d ∈ S, jump d * hinge d t := by
        rw [Finset.sum_insert hc]
        simp only [newJump, if_pos rfl]
        congr 1
        apply Finset.sum_congr rfl
        intro d hd
        have hdc : d ≠ c := by
          intro h
          subst d
          exact hc hd
        simp [hdc]
      refine ⟨m, newJump, ?_⟩
      intro t
      have hγ := hγrep t
      dsimp [γ] at hγ
      calc
        β t = (β t - j * hinge c t) + j * hinge c t := by ring
        _ = (m * t + ∑ d ∈ S, jump d * hinge d t) + j * hinge c t := by rw [hγ]
        _ = m * t + ∑ d ∈ insert c S, newJump d * hinge d t := by
          rw [hsum]
          ring

private theorem hasDerivAt_hinge {c t : ℝ} (ht : t ≠ c) :
    HasDerivAt (hinge c) (if c < t then 1 else 0) t := by
  by_cases hct : c < t
  · have hlocal : ∀ᶠ x in 𝓝 t, c < x := eventually_gt_nhds hct
    have heq : ∀ᶠ x in 𝓝 t, hinge c x = x - c - max (-c) 0 := by
      filter_upwards [hlocal] with x hx
      simp [hinge, max_eq_left (sub_nonneg.mpr (le_of_lt hx))]
    have hderiv : HasDerivAt (fun x : ℝ => x - c - max (-c) 0) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const c).sub_const (max (-c) 0)
    simpa [hct] using hderiv.congr_of_eventuallyEq heq
  · have htc : t < c := lt_of_le_of_ne (le_of_not_gt hct) ht
    have hlocal : ∀ᶠ x in 𝓝 t, x < c := eventually_lt_nhds htc
    have heq : ∀ᶠ x in 𝓝 t, hinge c x = -max (-c) 0 := by
      filter_upwards [hlocal] with x hx
      simp [hinge, max_eq_right (sub_nonpos.mpr hx.le)]
    have hderiv : HasDerivAt (fun _ : ℝ => -max (-c) 0) 0 t :=
      hasDerivAt_const t _
    simpa [hct] using hderiv.congr_of_eventuallyEq heq

private theorem hasDerivAt_hinge_representation {S : Finset ℝ}
    (m : ℝ) (jump : ℝ → ℝ) {t : ℝ} (hnot : t ∉ S) :
    HasDerivAt (fun x => m * x + ∑ c ∈ S, jump c * hinge c x)
      (m + ∑ c ∈ S, if c < t then jump c else 0) t := by
  classical
  have hsum : HasDerivAt (fun x => ∑ c ∈ S, jump c * hinge c x)
      (∑ c ∈ S, jump c * (if c < t then 1 else 0)) t := by
    induction S using Finset.induction_on with
    | empty => simp; exact hasDerivAt_const t 0
    | @insert c S hc ih =>
        have hct : c ≠ t := by
          intro h
          apply hnot
          simp [h]
        have hnotS : t ∉ S := by
          intro htS
          apply hnot
          simp [htS]
        have hterm := (hasDerivAt_hinge (Ne.symm hct)).const_mul (jump c)
        have hrest := ih hnotS
        have heq : (fun x => ∑ d ∈ insert c S, jump d * hinge d x) =ᶠ[𝓝 t]
            (fun x => jump c * hinge c x + ∑ d ∈ S, jump d * hinge d x) := by
          filter_upwards [] with x
          rw [Finset.sum_insert hc]
        have hsum' := (hterm.add hrest).congr_of_eventuallyEq heq
        simpa only [Finset.sum_insert hc] using hsum'
  have hlinear : HasDerivAt (fun x : ℝ => m * x) m t := by
    simpa using (hasDerivAt_id t).const_mul m
  have heq : (fun x => m * x + ∑ c ∈ S, jump c * hinge c x) =ᶠ[𝓝 t]
      ((fun x : ℝ => m * x) + fun x => ∑ c ∈ S, jump c * hinge c x) := by
    filter_upwards [] with x
    rfl
  have h := (hlinear.add hsum).congr_of_eventuallyEq heq
  have hcoeff : (∑ c ∈ S, if c < t then jump c else 0) =
      ∑ c ∈ S, jump c * (if c < t then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hct : c < t <;> simp [hct]
  rw [hcoeff]
  exact h

private theorem deriv_eq_hinge_representation {β : ℝ → ℝ} {S : Finset ℝ}
    (m : ℝ) (jump : ℝ → ℝ) (hrep : ∀ t, β t =
      m * t + ∑ c ∈ S, jump c * hinge c t) {t : ℝ} (ht : t ∉ S) :
    deriv β t = m + ∑ c ∈ S, if c < t then jump c else 0 := by
  have hfun : β = fun x => m * x + ∑ c ∈ S, jump c * hinge c x :=
    funext hrep
  rw [hfun]
  exact (hasDerivAt_hinge_representation m jump ht).deriv

private structure HingePresentation where
  slope : ℝ
  breakpoints : Finset ℝ
  jump : ℝ → ℝ
  breakpointDerivative : ℝ → ℝ

namespace HingePresentation

private def value (β : HingePresentation) (t : ℝ) : ℝ :=
  β.slope * t + ∑ d ∈ β.breakpoints,
    β.jump d * PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart d t

private def baseDerivative (β : HingePresentation) (t : ℝ) : ℝ :=
  β.slope + ∑ d ∈ β.breakpoints, if d < t then β.jump d else 0

private def derivative (β : HingePresentation) (t : ℝ) : ℝ :=
  β.baseDerivative t + ∑ d ∈ β.breakpoints,
    (β.breakpointDerivative d - β.baseDerivative d) * if t = d then 1 else 0

private theorem value_zero (β : HingePresentation) : β.value 0 = 0 := by
  simp [value, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart]

private theorem continuous_value (β : HingePresentation) : Continuous β.value := by
  have hc (c : ℝ) : Continuous (fun t =>
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t) := by
    unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart
    fun_prop
  have hsum (s : Finset ℝ) : Continuous (fun t =>
      ∑ d ∈ s, β.jump d * PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart d t) :=
    continuous_finsetSum s (fun d hd => continuous_const.mul (hc d))
  unfold value
  exact (continuous_const.mul continuous_id).add (hsum β.breakpoints)

private theorem measurable_derivative (β : HingePresentation) : Measurable β.derivative := by
  have hstep (c : ℝ) : Measurable (fun t : ℝ => if c < t then β.jump c else 0) := by
    exact measurable_const.ite measurableSet_Ioi measurable_const
  have hbase (s : Finset ℝ) : Measurable (fun t =>
      β.slope + ∑ d ∈ s, if d < t then β.jump d else 0) := by
    exact measurable_const.add (Finset.measurable_sum s (fun d hd => hstep d))
  have hcorr (s : Finset ℝ) : Measurable (fun t =>
      ∑ d ∈ s, (β.breakpointDerivative d - β.baseDerivative d) *
        (if t = d then 1 else 0)) := by
    have hterm (c : ℝ) : Measurable (fun t : ℝ =>
        (β.breakpointDerivative c - β.baseDerivative c) * (if t = c then 1 else 0)) := by
      exact measurable_const.mul
        (measurable_const.ite (measurableSet_singleton c) measurable_const)
    exact Finset.measurable_sum s (fun d hd => hterm d)
  unfold derivative
  exact (hbase β.breakpoints).add (hcorr β.breakpoints)

private theorem derivative_eq_base_of_not_mem (β : HingePresentation) {t : ℝ}
    (ht : t ∉ β.breakpoints) : β.derivative t = β.baseDerivative t := by
  unfold derivative
  have hzero : ∀ c ∈ β.breakpoints,
      (β.breakpointDerivative c - β.baseDerivative c) * (if t = c then 1 else 0) = 0 := by
    intro c hc
    have htc : t ≠ c := by
      intro h
      apply ht
      simpa [h] using hc
    simp [htc]
  simp_rw [Finset.sum_eq_zero hzero, add_zero]

private theorem derivative_eq_at (β : HingePresentation) {t : ℝ}
    (ht : t ∈ β.breakpoints) : β.derivative t = β.breakpointDerivative t := by
  classical
  unfold derivative
  have hsum : ∑ d ∈ β.breakpoints,
      (β.breakpointDerivative d - β.baseDerivative d) * (if t = d then 1 else 0) =
      β.breakpointDerivative t - β.baseDerivative t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro c hc hct
      simp [Ne.symm hct]
    · intro hnot
      exact False.elim (hnot ht)
  rw [hsum]
  ring

end HingePresentation

private def homtrunc_A4_exponent (p : PParabolic.Exponent) : PParabolic.Exponent :=
  ⟨min p.val 2, by exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩

private def homtrunc_A4_valueSum {n : ℕ} (p : PParabolic.Exponent)
    (β : HingePresentation) (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (s : Finset ℝ) : PParabolic.Space n → ℝ := fun x =>
  β.slope * z.val.fst x + ∑ d ∈ s,
    β.jump d * PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart d (z.val.fst x)

private def homtrunc_A4_gradientSum {n : ℕ} (p : PParabolic.Exponent)
    (β : HingePresentation) (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (s : Finset ℝ) : PParabolic.Space n → PParabolic.Space n := fun x i =>
  β.slope * z.val.snd x i + ∑ d ∈ s,
    β.jump d * (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient d (z.val.fst : PParabolic.Space n → ℝ)
      (fun y => z.val.snd y) x).toVec i

private theorem homtrunc_A4_local_witness {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D) (hDo : IsOpen D)
    (β : HingePresentation) (s : Finset ℝ) :
    ∃ w : PParabolic.FunctionSpaces.W1pFunction D (homtrunc_A4_exponent p).q,
      w.toFun = homtrunc_A4_valueSum p β z s ∧
      w.grad = homtrunc_A4_gradientSum p β z s := by
  classical
  let q : PParabolic.Exponent := homtrunc_A4_exponent p
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hA1 := PParabolic.FunctionSpaces.Internal.homtrunc_A1 p z D hDb hDo
  have hq2 : q.q ≤ (2 : ℝ≥0∞) := by
    change ENNReal.ofReal (min p.val 2) ≤ (2 : ℝ≥0∞)
    exact ENNReal.ofReal_le_natCast.mpr (min_le_right p.val 2)
  have hqp : q.q ≤ p.q := by
    change ENNReal.ofReal (min p.val 2) ≤ ENNReal.ofReal p.val
    exact ENNReal.ofReal_le_ofReal (min_le_left p.val 2)
  induction s using Finset.induction_on with
  | empty =>
      let w : PParabolic.FunctionSpaces.W1pFunction D q.q :=
        { toFun := fun x => β.slope • z.val.fst x
          grad := fun x i => β.slope • z.val.snd x i
          memLp := hA1.1.const_smul (𝕜 := ℝ) β.slope
          gradMemLp := fun i =>
            (hA1.2.1.eval_piLp i).const_smul (𝕜 := ℝ) β.slope
          hasWeakGradient := by
            simpa only [Pi.smul_apply, smul_eq_mul] using
              PParabolic.FunctionSpaces.Internal.weakGradient_smul β.slope hA1.2.2 }
      refine ⟨w, ?_, ?_⟩
      · funext x
        simp [w, homtrunc_A4_valueSum, smul_eq_mul]
      · funext x i
        simp [w, homtrunc_A4_gradientSum, smul_eq_mul]
  | @insert c s hc ih =>
      rcases ih with ⟨w, hw, hgrad⟩
      have h3 := PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c
      let term : PParabolic.FunctionSpaces.W1pFunction D q.q :=
        { toFun := fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (z.val.fst x)
          grad := fun x i =>
            (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (z.val.fst : PParabolic.Space n → ℝ)
              (fun y => z.val.snd y) x).toVec i
          memLp := (h3.1.restrict D).mono_exponent hq2
          gradMemLp := fun i => by
            have hg := ((h3.2.1.restrict D).mono_exponent hqp).eval_piLp i
            simpa only [PParabolic.HilbertVec.toVec] using hg
          hasWeakGradient :=
            PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (Set.subset_univ D) h3.2.2.1 }
      let scaled : PParabolic.FunctionSpaces.W1pFunction D q.q :=
        { toFun := fun x => β.jump c • term.toFun x
          grad := fun x i => β.jump c • term.grad x i
          memLp := term.memLp.const_smul (𝕜 := ℝ) (β.jump c)
          gradMemLp := fun i =>
            (term.gradMemLp i).const_smul (𝕜 := ℝ) (β.jump c)
          hasWeakGradient := by
            simpa only [Pi.smul_apply, smul_eq_mul] using
              PParabolic.FunctionSpaces.Internal.weakGradient_smul (β.jump c) term.hasWeakGradient }
      let v : PParabolic.FunctionSpaces.W1pFunction D q.q :=
        { toFun := fun x => w.toFun x + scaled.toFun x
          grad := fun x i => w.grad x i + scaled.grad x i
          memLp := w.memLp.add scaled.memLp
          gradMemLp := fun i => (w.gradMemLp i).add (scaled.gradMemLp i)
          hasWeakGradient := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hDo q
            w.memLp scaled.memLp w.gradMemLp scaled.gradMemLp
            w.hasWeakGradient scaled.hasWeakGradient }
      refine ⟨v, ?_, ?_⟩
      · funext x
        change w.toFun x + β.jump c •
          PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (z.val.fst x) = _
        rw [hw]
        simp [homtrunc_A4_valueSum, Finset.sum_insert, hc, smul_eq_mul]
        ring
      · funext x i
        change w.grad x i + β.jump c *
          (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (z.val.fst : PParabolic.Space n → ℝ)
            (fun y => z.val.snd y) x).toVec i = _
        rw [hgrad]
        simp [homtrunc_A4_gradientSum, Finset.sum_insert, hc]
        ring

private def homtrunc_A4_baseGradient {n : ℕ} (p : PParabolic.Exponent)
    (β : HingePresentation) (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) :
    PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
  β.slope • z.val.snd x + ∑ d ∈ β.breakpoints,
    β.jump d • (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient d (z.val.fst : PParabolic.Space n → ℝ)
      (fun y => z.val.snd y) x)

private theorem homtrunc_A4_value_memLp {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (β : HingePresentation) :
    MemLp (fun x => β.value (z.val.fst x)) 2 volume := by
  classical
  have hsum (s : Finset ℝ) :
      MemLp (fun x => ∑ d ∈ s, β.jump d *
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart d (z.val.fst x)) 2 volume := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
        have hterm := (PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c).1.const_smul (𝕜 := ℝ) (β.jump c)
        convert hterm.add ih using 1
        ext x
        simp [Finset.sum_insert, hc, Pi.smul_apply, smul_eq_mul]
  have hbase : MemLp (fun x => β.slope * z.val.fst x) 2 volume :=
    (Lp.memLp z.val.fst).const_smul (𝕜 := ℝ) β.slope
  convert hbase.add (hsum β.breakpoints) using 1
  ext x
  simp [HingePresentation.value]

private theorem homtrunc_A4_baseGradient_memLp {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (β : HingePresentation) :
    MemLp (homtrunc_A4_baseGradient p β z) p.q volume := by
  classical
  have hsum (s : Finset ℝ) :
      MemLp (fun x => ∑ d ∈ s, β.jump d •
        (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient d (z.val.fst : PParabolic.Space n → ℝ)
          (fun y => z.val.snd y) x)) p.q volume := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
        have hterm :=
          (PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c).2.1.const_smul (𝕜 := ℝ) (β.jump c)
        simp only [Finset.sum_insert hc]
        exact hterm.add ih
  have hbase : MemLp (fun x => β.slope • z.val.snd x) p.q volume :=
    (Lp.memLp z.val.snd).const_smul (𝕜 := ℝ) β.slope
  change MemLp ((fun x => β.slope • z.val.snd x) +
      (fun x => ∑ d ∈ β.breakpoints, β.jump d •
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient d (z.val.fst : PParabolic.Space n → ℝ)
          (fun y => z.val.snd y) x)) p.q volume
  exact hbase.add (hsum β.breakpoints)

private theorem homtrunc_A4_valueSum_eq_value {n : ℕ} (p : PParabolic.Exponent)
    (β : HingePresentation) (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) :
    homtrunc_A4_valueSum p β z β.breakpoints =
      fun x => β.value (z.val.fst x) := by
  rfl

private theorem homtrunc_A4_gradientBase_eq_scalar {n : ℕ} (p : PParabolic.Exponent)
    (β : HingePresentation) (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (x : PParabolic.Space n) :
    homtrunc_A4_baseGradient p β z x =
      β.baseDerivative (z.val.fst x) • z.val.snd x := by
  classical
  unfold homtrunc_A4_baseGradient HingePresentation.baseDerivative
  rw [add_smul]
  rw [Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hlt : d < z.val.fst x
  · simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hlt]
  · simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hlt]

private theorem homtrunc_A4_cutoff {n : ℕ} {K : Set (PParabolic.Space n)} (hK : IsCompact K) :
    ∃ D : Set (PParabolic.Space n), IsOpen D ∧ Bornology.IsBounded D ∧ K ⊆ D := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : PParabolic.Space n)
  let D : Set (PParabolic.Space n) := Metric.ball 0 (R + 1)
  refine ⟨D, Metric.isOpen_ball, Metric.isBounded_ball, ?_⟩
  exact hR.trans (Metric.ball_subset_ball (by linarith))

private theorem homtrunc_A4_global {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (β : HingePresentation) :
    AEStronglyMeasurable (fun x => β.value (z.val.fst x)) volume ∧
    AEStronglyMeasurable (fun x => β.derivative (z.val.fst x)) volume ∧
    MemLp (fun x => β.value (z.val.fst x)) 2 volume ∧
    MemLp (fun x => β.derivative (z.val.fst x) • z.val.snd x) p.q volume ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => β.value (z.val.fst x))
      (fun x => (β.derivative (z.val.fst x) • z.val.snd x).toVec) := by
  classical
  have hu : AEStronglyMeasurable (z.val.fst : PParabolic.Space n → ℝ) :=
    (Lp.memLp z.val.fst).aestronglyMeasurable
  have hvalueMeas : AEStronglyMeasurable (fun x => β.value (z.val.fst x)) volume :=
    β.continuous_value.comp_aestronglyMeasurable hu
  have hderivAemeas : AEMeasurable (fun x => β.derivative (z.val.fst x)) volume :=
    β.measurable_derivative.comp_aemeasurable hu.aemeasurable
  have hderivMeas : AEStronglyMeasurable (fun x => β.derivative (z.val.fst x)) volume :=
    hderivAemeas.aestronglyMeasurable
  have hvalueLp := homtrunc_A4_value_memLp p z β
  have hbaseLp := homtrunc_A4_baseGradient_memLp p z β
  have hlevelzero : ∀ᵐ x ∂volume, ∀ c : β.breakpoints,
      z.val.fst x = c.val → z.val.snd x = 0 := by
    rw [ae_all_iff]
    intro c
    exact (PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c.val).2.2.2
  have hderivBase :
      (fun x => β.derivative (z.val.fst x) • z.val.snd x) =ᵐ[volume]
        (fun x => β.baseDerivative (z.val.fst x) • z.val.snd x) := by
    filter_upwards [hlevelzero] with x hx
    by_cases hm : z.val.fst x ∈ β.breakpoints
    · have hG : z.val.snd x = 0 := hx ⟨z.val.fst x, hm⟩ rfl
      simp [hG]
    · rw [β.derivative_eq_base_of_not_mem hm]
  have hbaseEq (x : PParabolic.Space n) :
      β.baseDerivative (z.val.fst x) • z.val.snd x =
        homtrunc_A4_baseGradient p β z x :=
    (homtrunc_A4_gradientBase_eq_scalar p β z x).symm
  have hfinalEq :
      (fun x => β.derivative (z.val.fst x) • z.val.snd x) =ᵐ[volume]
        homtrunc_A4_baseGradient p β z := by
    exact hderivBase.trans (Filter.Eventually.of_forall hbaseEq)
  have hgradientLp := MemLp.ae_eq hfinalEq.symm hbaseLp
  refine ⟨hvalueMeas, hderivMeas, hvalueLp, hgradientLp, ?_⟩
  intro i φ hφ hcφ _
  let K : Set (PParabolic.Space n) := tsupport φ
  have hK : IsCompact K := hcφ.isCompact
  obtain ⟨D, hDo, hDb, hKD⟩ := homtrunc_A4_cutoff hK
  obtain ⟨w, hw, hgrad⟩ := homtrunc_A4_local_witness p z D hDb hDo β β.breakpoints
  have hlocal : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => β.value (z.val.fst x))
      (fun x => (β.derivative (z.val.fst x) • z.val.snd x).toVec) := by
    have hbaseLocal : PParabolic.FunctionSpaces.HasWeakGradientOn D w.toFun w.grad := w.hasWeakGradient
    apply PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae
    · exact Filter.Eventually.of_forall (fun x => congrFun (hw.trans
        (homtrunc_A4_valueSum_eq_value p β z)) x)
    · intro j
      have hae : homtrunc_A4_baseGradient p β z =ᵐ[
          volume.restrict D] (fun x => β.derivative (z.val.fst x) • z.val.snd x) :=
        hfinalEq.symm.filter_mono
          (ae_mono (Measure.restrict_le_self (s := D)))
      filter_upwards [hae] with x hx
      have hcoord := congrArg (fun g : PParabolic.HilbertVec n => g.toVec j) hx
      have hbasecoord : (homtrunc_A4_baseGradient p β z x).toVec j =
          homtrunc_A4_gradientSum p β z β.breakpoints x j := by
        simp [homtrunc_A4_baseGradient, homtrunc_A4_gradientSum,
          PParabolic.HilbertVec.toVec, Pi.smul_apply, smul_eq_mul]
      calc
        w.grad x j = homtrunc_A4_gradientSum p β z β.breakpoints x j :=
          congrFun (congrFun hgrad x) j
        _ = (homtrunc_A4_baseGradient p β z x).toVec j := hbasecoord.symm
        _ = (β.derivative (z.val.fst x) • z.val.snd x).toVec j := hcoord
    · exact hbaseLocal
  have hφout (x : PParabolic.Space n) (hx : x ∈ (Set.univ : Set (PParabolic.Space n)) \ D) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hKD hm))
  have hDφout (x : PParabolic.Space n) (hx : x ∈ (Set.univ : Set (PParabolic.Space n)) \ D) :
      (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    have hnot : x ∉ tsupport (fun y : PParabolic.Space n => (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      intro hm
      exact hx.2 (hKD ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) (f := φ)) hm))
    change (fun y : PParabolic.Space n => (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) x = 0
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y : PParabolic.Space n => (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) hnot
  have hleftOut : ∀ x ∈ (Set.univ : Set (PParabolic.Space n)) \ D,
      β.value (z.val.fst x) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [hDφout x hx, mul_zero]
  have hrightOut : ∀ x ∈ (Set.univ : Set (PParabolic.Space n)) \ D,
      (β.derivative (z.val.fst x) • z.val.snd x).toVec i * φ x = 0 := by
    intro x hx
    rw [hφout x hx, mul_zero]
  have hleftTransfer :
      (∫ x in D, β.value (z.val.fst x) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
        ∫ x in Set.univ, β.value (z.val.fst x) *
          (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := by
    have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) (s := D) (t := Set.univ) MeasurableSet.univ
      (subset_univ D) hleftOut
    simpa only [setIntegral_univ] using h.symm
  have hrightTransfer :
      (∫ x in D, (β.derivative (z.val.fst x) • z.val.snd x).toVec i * φ x ∂volume) =
        ∫ x in Set.univ, (β.derivative (z.val.fst x) • z.val.snd x).toVec i * φ x ∂volume := by
    have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) (s := D) (t := Set.univ) MeasurableSet.univ
      (subset_univ D) hrightOut
    simpa only [setIntegral_univ] using h.symm
  calc
    _ = ∫ x in D, β.value (z.val.fst x) * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume :=
      hleftTransfer.symm
    _ = -∫ x in D, (β.derivative (z.val.fst x) • z.val.snd x).toVec i * φ x ∂volume :=
      hlocal i φ hφ hcφ hKD
    _ = -∫ x in Set.univ,
        (β.derivative (z.val.fst x) • z.val.snd x).toVec i * φ x ∂volume := by
      rw [hrightTransfer]

private def homtrunc_A4_clip (ε : ℝ) : HingePresentation where
  slope := 0
  breakpoints := ({-ε, ε} : Finset ℝ)
  jump := fun d => if d = -ε then ε⁻¹ else -(ε⁻¹)
  breakpointDerivative := fun _ => 0

private theorem homtrunc_A4_clip_value (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    (homtrunc_A4_clip ε).value t = max (-1) (min 1 (t / ε)) := by
  have hne : -ε ≠ ε := by linarith
  have hne' : ε ≠ -ε := by linarith
  by_cases hlo : t ≤ -ε
  · have hfirst : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-ε) t = -ε := by
      simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
        max_eq_right (show t + ε ≤ 0 by linarith),
        max_eq_left (show 0 ≤ ε by linarith)]
    have hsecond : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart ε t = 0 := by
      simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
        max_eq_right (show t - ε ≤ 0 by linarith),
        max_eq_right (show -ε ≤ 0 by linarith)]
    have hratio : t / ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith)
    have hclip : max (-1) (min 1 (t / ε)) = -1 := by
      rw [min_eq_right (by linarith : t / ε ≤ 1), max_eq_left hratio]
    simp [HingePresentation.value, homtrunc_A4_clip, hne, hne',
      hfirst, hsecond, hclip]
    field_simp [ne_of_gt hε]
  · have hlow : -ε < t := lt_of_not_ge hlo
    by_cases hhi : ε ≤ t
    · have hfirst : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-ε) t = t := by
        simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
          max_eq_left (show 0 ≤ t + ε by linarith),
          max_eq_left (show 0 ≤ ε by linarith)]
      have hsecond : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart ε t = t - ε := by
        simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
          max_eq_left (show 0 ≤ t - ε by linarith),
          max_eq_right (show -ε ≤ 0 by linarith)]
      have hratio : 1 ≤ t / ε := (le_div_iff₀ hε).2 (by linarith)
      have hclip : max (-1) (min 1 (t / ε)) = 1 := by
        rw [min_eq_left hratio, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      simp [HingePresentation.value, homtrunc_A4_clip, hne, hne',
        hfirst, hsecond, hclip]
      field_simp [ne_of_gt hε]
      ring_nf
    · have hhigh : t < ε := lt_of_not_ge hhi
      have hfirst : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-ε) t = t := by
        simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
          max_eq_left (show 0 ≤ t + ε by linarith),
          max_eq_left (show 0 ≤ ε by linarith)]
      have hsecond : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart ε t = 0 := by
        simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
          max_eq_right (show t - ε ≤ 0 by linarith),
          max_eq_right (show -ε ≤ 0 by linarith)]
      have hratio_lo : -1 < t / ε := by
        rw [lt_div_iff₀ hε]
        linarith
      have hratio_hi : t / ε < 1 := by
        rw [div_lt_iff₀ hε]
        linarith
      have hclip : max (-1) (min 1 (t / ε)) = t / ε := by
        rw [min_eq_right hratio_hi.le, max_eq_right hratio_lo.le]
      simp [HingePresentation.value, homtrunc_A4_clip, hne, hne',
        hfirst, hsecond, hclip]
      rw [div_eq_mul_inv, mul_comm]

private theorem homtrunc_A4_clip_derivative (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    (homtrunc_A4_clip ε).derivative t =
      if |t| < ε then ε⁻¹ else 0 := by
  have hne : -ε ≠ ε := by linarith
  have hne' : ε ≠ -ε := by linarith
  by_cases hminus : t = -ε
  · subst t
    have hmem : -ε ∈ (homtrunc_A4_clip ε).breakpoints := by
      change -ε ∈ ({-ε, ε} : Finset ℝ)
      simp
    rw [(homtrunc_A4_clip ε).derivative_eq_at hmem]
    simp [homtrunc_A4_clip, abs_of_neg (by linarith : -ε < 0)]
  · by_cases hplus : t = ε
    · subst t
      have hmem : ε ∈ (homtrunc_A4_clip ε).breakpoints := by
        change ε ∈ ({-ε, ε} : Finset ℝ)
        simp [show ε ≠ -ε by linarith]
      rw [(homtrunc_A4_clip ε).derivative_eq_at hmem]
      simp [homtrunc_A4_clip, abs_of_pos hε]
    · by_cases hlo : t < -ε
      · have hmem : t ∉ (homtrunc_A4_clip ε).breakpoints := by
          change t ∉ ({-ε, ε} : Finset ℝ)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          intro h
          rcases h with h | h
          · exact hminus h
          · exact hplus h
        rw [(homtrunc_A4_clip ε).derivative_eq_base_of_not_mem hmem]
        have hn1 : ¬ -ε < t := not_lt_of_ge (le_of_lt hlo)
        have htε : t < ε := by linarith
        have hn2 : ¬ ε < t := not_lt_of_ge (le_of_lt htε)
        have hbase : (homtrunc_A4_clip ε).baseDerivative t = 0 := by
          simp [HingePresentation.baseDerivative, homtrunc_A4_clip,
            hne, hn1, hn2]
        have habs : |t| ≥ ε := by rw [abs_of_nonpos (by linarith)]; linarith
        simp [hbase, not_lt_of_ge habs]
      · by_cases hhi : ε < t
        · have hmem : t ∉ (homtrunc_A4_clip ε).breakpoints := by
            change t ∉ ({-ε, ε} : Finset ℝ)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            intro h
            rcases h with h | h
            · exact hminus h
            · exact hplus h
          rw [(homtrunc_A4_clip ε).derivative_eq_base_of_not_mem hmem]
          have h1 : -ε < t := by linarith
          have hbase : (homtrunc_A4_clip ε).baseDerivative t = 0 := by
            simp [HingePresentation.baseDerivative, homtrunc_A4_clip,
              hne, hne', hhi, h1]
          have habs : |t| ≥ ε := by rw [abs_of_nonneg (by linarith)]; linarith
          simp [hbase, not_lt_of_ge habs]
        · have hmidlo : -ε < t :=
            lt_of_le_of_ne (le_of_not_gt hlo) (Ne.symm hminus)
          have hmidhi : t < ε := lt_of_le_of_ne (le_of_not_gt hhi) hplus
          have hmem : t ∉ (homtrunc_A4_clip ε).breakpoints := by
            change t ∉ ({-ε, ε} : Finset ℝ)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            intro h
            rcases h with h | h
            · exact hminus h
            · exact hplus h
          have habs : |t| < ε := abs_lt.2 ⟨hmidlo, hmidhi⟩
          rw [(homtrunc_A4_clip ε).derivative_eq_base_of_not_mem hmem]
          have hn2 : ¬ ε < t := not_lt_of_ge (le_of_lt hmidhi)
          have hbase : (homtrunc_A4_clip ε).baseDerivative t = ε⁻¹ := by
            simp [HingePresentation.baseDerivative, homtrunc_A4_clip,
              hne, hmidlo, hn2]
          simp [hbase, habs]

private theorem homtrunc_A4_make_graph {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (hv : MemLp v 2 volume) (hg : MemLp g p.q volume)
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ v (fun x => (g x).toVec)) :
    ∃ w : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] v ∧
      (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume] g := by
  let vLp : Lp ℝ 2 volume := hv.toLp v
  let gLp : Lp (PParabolic.HilbertVec n) p.q volume := hg.toLp g
  have hvUniv : (vLp : PParabolic.Space n → ℝ) =ᵐ[volume.restrict Set.univ] v :=
    hv.coeFn_toLp.filter_mono
      (ae_mono (Measure.restrict_le_self (s := Set.univ)))
  have hgUniv : (gLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      volume.restrict Set.univ] g :=
    hg.coeFn_toLp.filter_mono
      (ae_mono (Measure.restrict_le_self (s := Set.univ)))
  refine ⟨⟨WithLp.toLp 1 (vLp, gLp), ?_⟩, ?_, ?_⟩
  · apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hvUniv.symm)
    intro i
    filter_upwards [hgUniv] with x hx
    exact (congrArg (fun q : PParabolic.HilbertVec n => q.toVec i) hx).symm
  · exact hv.coeFn_toLp
  · exact hg.coeFn_toLp

/-- Finite centered hinges give the global homogeneous Sobolev chain rule.
The corner values of the derivative are arbitrary; the weak gradient is
independent of them because the supplied gradient vanishes on every level set.
The theorem also gives both strict-mask formulas. -/
private theorem homtrunc_A4_presented {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (β : HingePresentation) :
    AEStronglyMeasurable (fun x => β.value (z.val.fst x)) volume ∧
    AEStronglyMeasurable (fun x => β.derivative (z.val.fst x)) volume ∧
    (∃ w : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
        (fun x => β.value (z.val.fst x)) ∧
      (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
        (fun x => β.derivative (z.val.fst x) • z.val.snd x)) ∧
    (∀ z₁ z₂ : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      (z₁.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] z₂.val.fst →
      (z₁.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume] z₂.val.snd →
      (fun x => β.value (z₁.val.fst x)) =ᵐ[volume]
        (fun x => β.value (z₂.val.fst x)) ∧
      (fun x => β.derivative (z₁.val.fst x) • z₁.val.snd x) =ᵐ[volume]
        (fun x => β.derivative (z₂.val.fst x) • z₂.val.snd x)) ∧
    (∀ κ₁ κ₂ : ℝ → ℝ,
      (fun x => ({β with breakpointDerivative := κ₁}).value (z.val.fst x)) =ᵐ[volume]
        (fun x => ({β with breakpointDerivative := κ₂}).value (z.val.fst x)) ∧
      (fun x => ({β with breakpointDerivative := κ₁}).derivative (z.val.fst x) •
        z.val.snd x) =ᵐ[volume]
        (fun x => ({β with breakpointDerivative := κ₂}).derivative (z.val.fst x) •
          z.val.snd x)) ∧
    (∀ c : ℝ, 0 ≤ c →
      MemLp (fun x => max (z.val.fst x - c) 0) 2 volume ∧
      MemLp (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (z.val.fst : PParabolic.Space n → ℝ)
        (fun x => z.val.snd x)) p.q volume ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => max (z.val.fst x - c) 0)
        (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
          (z.val.fst : PParabolic.Space n → ℝ) (fun y => z.val.snd y) x).toVec)) ∧
    (∀ ε : ℝ, 0 < ε →
      MemLp (fun x => max (-1) (min 1 (z.val.fst x / ε))) 2 volume ∧
      MemLp (fun x => ε⁻¹ •
        ({y | |z.val.fst y| < ε}.indicator z.val.snd) x) p.q volume ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
        (fun x => max (-1) (min 1 (z.val.fst x / ε)))
        (fun x => (ε⁻¹ • ({y | |z.val.fst y| < ε}.indicator z.val.snd) x).toVec)) := by
  classical
  have hglobal := homtrunc_A4_global p z β
  have hlevels : ∀ᵐ x ∂volume, ∀ c : β.breakpoints,
      z.val.fst x = c.val → z.val.snd x = 0 := by
    rw [ae_all_iff]
    intro c
    exact (PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c.val).2.2.2
  obtain ⟨w, hwval, hwgrad⟩ := homtrunc_A4_make_graph p
    (fun x => β.value (z.val.fst x))
    (fun x => β.derivative (z.val.fst x) • z.val.snd x)
    hglobal.2.2.1 hglobal.2.2.2.1 hglobal.2.2.2.2
  refine ⟨hglobal.1, hglobal.2.1, ⟨w, hwval, hwgrad⟩, ?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ hu hG
    refine ⟨?_, ?_⟩
    · filter_upwards [hu] with x hx
      exact congrArg β.value hx
    · filter_upwards [hu, hG] with x hx hGx
      calc
        β.derivative (z₁.val.fst x) • z₁.val.snd x =
            β.derivative (z₂.val.fst x) • z₁.val.snd x := by rw [hx]
        _ = β.derivative (z₂.val.fst x) • z₂.val.snd x := by rw [hGx]
  · intro κ₁ κ₂
    let β₁ : HingePresentation := {β with breakpointDerivative := κ₁}
    let β₂ : HingePresentation := {β with breakpointDerivative := κ₂}
    refine ⟨Filter.Eventually.of_forall (fun _ => rfl), ?_⟩
    filter_upwards [hlevels] with x hx
    by_cases hm : z.val.fst x ∈ β.breakpoints
    · have hG : z.val.snd x = 0 := hx ⟨z.val.fst x, hm⟩ rfl
      simp [hG]
    · rw [β₁.derivative_eq_base_of_not_mem hm,
        β₂.derivative_eq_base_of_not_mem hm]
      rfl
  · intro c hc
    have hpos := PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c
    have heq (x : PParabolic.Space n) :
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (z.val.fst x) =
          max (z.val.fst x - c) 0 := by
      simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
        max_eq_right (show -c ≤ 0 by linarith)]
    refine ⟨(memLp_congr_ae (Filter.Eventually.of_forall heq)).mp hpos.1,
      hpos.2.1, ?_⟩
    apply PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae
    · exact Filter.Eventually.of_forall (fun x => heq x)
    · intro i
      exact Filter.Eventually.of_forall (fun _ => rfl)
    · exact hpos.2.2.1
  · intro ε hε
    let βε : HingePresentation := homtrunc_A4_clip ε
    have hclipValue : (fun x => βε.value (z.val.fst x)) =ᵐ[volume]
        (fun x => max (-1) (min 1 (z.val.fst x / ε))) :=
      Filter.Eventually.of_forall (fun x => homtrunc_A4_clip_value ε hε (z.val.fst x))
    have hclipValueUniv : (fun x => βε.value (z.val.fst x)) =ᵐ[
        volume.restrict Set.univ]
        (fun x => max (-1) (min 1 (z.val.fst x / ε))) :=
      hclipValue.filter_mono
        (ae_mono (Measure.restrict_le_self (s := Set.univ)))
    have hclipGlobal := homtrunc_A4_global p z βε
    have hclipGrad :
        (fun x => βε.derivative (z.val.fst x) • z.val.snd x) =ᵐ[volume]
          (fun x => ε⁻¹ •
            ({y | |z.val.fst y| < ε}.indicator z.val.snd) x) := by
      filter_upwards [Filter.Eventually.of_forall
        (fun x => homtrunc_A4_clip_derivative ε hε (z.val.fst x))] with x hx
      have hderiv : βε.derivative (z.val.fst x) =
          if |z.val.fst x| < ε then ε⁻¹ else 0 := by
        simpa [βε] using hx
      rw [hderiv]
      by_cases hmask : |z.val.fst x| < ε <;> simp [hmask]
    have hclipGradUniv :
        (fun x => βε.derivative (z.val.fst x) • z.val.snd x) =ᵐ[
          volume.restrict Set.univ]
          (fun x => ε⁻¹ •
            ({y | |z.val.fst y| < ε}.indicator z.val.snd) x) :=
      hclipGrad.filter_mono
        (ae_mono (Measure.restrict_le_self (s := Set.univ)))
    refine ⟨(memLp_congr_ae hclipValue).mp hclipGlobal.2.2.1,
      (memLp_congr_ae hclipGrad).mp hclipGlobal.2.2.2.1, ?_⟩
    apply PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae
    · exact hclipValueUniv
    · intro i
      filter_upwards [hclipGradUniv] with x hx
      exact congrArg (fun g : PParabolic.HilbertVec n => g.toVec i) hx
    · exact hclipGlobal.2.2.2.2

/-- Every continuous finite piecewise-affine function vanishing at zero has a finite
centered-hinge representation. The off-breakpoint derivative agrees with the source
derivative, and the composition formula and both strict-mask identities hold. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.homtrunc_A4 {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (β : ℝ → ℝ)
    (_hβcontinuous : Continuous β) (hβzero : β 0 = 0)
    (hβpiece : ∃ S : Finset ℝ, ∀ a b : ℝ, a < b →
      (∀ c ∈ S, c ∉ Ioo a b) →
      ∃ m k : ℝ, ∀ t ∈ Icc a b, β t = m * t + k)
    (κ : ℝ → ℝ) :
    ∃ S : Finset ℝ, ∃ m : ℝ, ∃ jump : ℝ → ℝ,
      (∀ t : ℝ, β t = m * t + ∑ c ∈ S,
        jump c * PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t) ∧
      (∀ t : ℝ, t ∉ S → deriv β t =
        m + ∑ c ∈ S, if c < t then jump c else 0) ∧
      AEStronglyMeasurable (fun x => β (z.val.fst x)) volume ∧
      AEStronglyMeasurable (fun x =>
        (if z.val.fst x ∈ S then κ (z.val.fst x) else deriv β (z.val.fst x))) volume ∧
      (∃ w : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
        (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] (fun x => β (z.val.fst x)) ∧
        (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
          (fun x => (if z.val.fst x ∈ S then κ (z.val.fst x)
            else deriv β (z.val.fst x)) • z.val.snd x)) ∧
      (∀ z₁ z₂ : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
        (z₁.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] z₂.val.fst →
        (z₁.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume] z₂.val.snd →
        (fun x => β (z₁.val.fst x)) =ᵐ[volume] (fun x => β (z₂.val.fst x)) ∧
        (fun x => (if z₁.val.fst x ∈ S then κ (z₁.val.fst x)
          else deriv β (z₁.val.fst x)) • z₁.val.snd x) =ᵐ[volume]
          (fun x => (if z₂.val.fst x ∈ S then κ (z₂.val.fst x)
            else deriv β (z₂.val.fst x)) • z₂.val.snd x)) ∧
      (∀ κ₁ κ₂ : ℝ → ℝ,
        (fun x => (if z.val.fst x ∈ S then κ₁ (z.val.fst x)
          else deriv β (z.val.fst x)) • z.val.snd x) =ᵐ[volume]
        (fun x => (if z.val.fst x ∈ S then κ₂ (z.val.fst x)
          else deriv β (z.val.fst x)) • z.val.snd x)) ∧
      (∀ c : ℝ, ∀ᵐ x ∂volume, z.val.fst x = c → z.val.snd x = 0) ∧
      (∀ c : ℝ, 0 ≤ c →
        MemLp (fun x => max (z.val.fst x - c) 0) 2 volume ∧
        MemLp (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (z.val.fst : PParabolic.Space n → ℝ)
          (fun x => z.val.snd x)) p.q volume ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => max (z.val.fst x - c) 0)
          (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
            (z.val.fst : PParabolic.Space n → ℝ) (fun y => z.val.snd y) x).toVec)) ∧
      (∀ ε : ℝ, 0 < ε →
        MemLp (fun x => max (-1) (min 1 (z.val.fst x / ε))) 2 volume ∧
        MemLp (fun x => ε⁻¹ •
          ({y | |z.val.fst y| < ε}.indicator z.val.snd) x) p.q volume ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
          (fun x => max (-1) (min 1 (z.val.fst x / ε)))
          (fun x => (ε⁻¹ • ({y | |z.val.fst y| < ε}.indicator z.val.snd) x).toVec)) := by
  classical
  obtain ⟨S, hβpiece⟩ := hβpiece
  have hpiece : Wiener.affineAway β S := by simpa [Wiener.affineAway] using hβpiece
  obtain ⟨m, jump, hrep⟩ := Wiener.exists_hinge_representation S hβzero hpiece
  have hrep' : ∀ t : ℝ, β t = m * t + ∑ c ∈ S,
      jump c * PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t := by
    intro t
    simpa [Wiener.hinge, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart] using hrep t
  have hderiv : ∀ t : ℝ, t ∉ S → deriv β t =
      m + ∑ c ∈ S, if c < t then jump c else 0 := by
    intro t ht
    simpa [Wiener.hinge, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart] using
      Wiener.deriv_eq_hinge_representation m jump hrep ht
  let P : HingePresentation :=
    { slope := m, breakpoints := S, jump := jump, breakpointDerivative := κ }
  have hPvalue : ∀ t : ℝ, (Wiener.HingePresentation.value (β := P) t) = β t := by
    intro t
    simpa [P, Wiener.HingePresentation.value] using (hrep' t).symm
  have hPderiv : ∀ t : ℝ, (Wiener.HingePresentation.derivative (β := P) t) =
      (if t ∈ S then κ t else deriv β t) := by
    intro t
    by_cases ht : t ∈ S
    · rw [if_pos ht]
      exact (Wiener.HingePresentation.derivative_eq_at (β := P) ht)
    · rw [if_neg ht, (Wiener.HingePresentation.derivative_eq_base_of_not_mem (β := P) ht)]
      rw [hderiv t ht]
      rfl
  have hlevelsSubtype : ∀ᵐ x ∂volume, ∀ c : S,
      z.val.fst x = c.val → z.val.snd x = 0 := by
    rw [ae_all_iff]
    intro c
    exact (PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c.val).2.2.2
  have hlevels : ∀ c : ℝ, ∀ᵐ x ∂volume,
      z.val.fst x = c → z.val.snd x = 0 := by
    intro c
    exact (PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z c).2.2.2
  obtain ⟨hvalueMeas, hderivMeas, hgraph, _, _, hpositive, hclipped⟩ :=
    Wiener.homtrunc_A4_presented p z P
  have hvalueAE : (fun x => (Wiener.HingePresentation.value (β := P) (z.val.fst x))) =ᵐ[volume]
      (fun x => β (z.val.fst x)) :=
    Filter.Eventually.of_forall (fun x => hPvalue (z.val.fst x))
  have hderivAE : (fun x => (Wiener.HingePresentation.derivative (β := P) (z.val.fst x))) =ᵐ[volume]
      (fun x => if z.val.fst x ∈ S then κ (z.val.fst x)
        else deriv β (z.val.fst x)) :=
    Filter.Eventually.of_forall (fun x => hPderiv (z.val.fst x))
  have hgradAE : (fun x => (Wiener.HingePresentation.derivative (β := P) (z.val.fst x)) • z.val.snd x) =ᵐ[volume]
      (fun x => (if z.val.fst x ∈ S then κ (z.val.fst x)
        else deriv β (z.val.fst x)) • z.val.snd x) := by
    filter_upwards [hderivAE] with x hx
    rw [hx]
  refine ⟨S, m, jump, hrep', hderiv, hvalueMeas.congr hvalueAE,
    hderivMeas.congr hderivAE, ?_, ?_, ?_, hlevels, hpositive, hclipped⟩
  · rcases hgraph with ⟨w, hwvalue, hwgrad⟩
    exact ⟨w, hwvalue.trans hvalueAE, hwgrad.trans hgradAE⟩
  · intro z₁ z₂ hu hG
    refine ⟨?_, ?_⟩
    · filter_upwards [hu] with x hx
      exact congrArg β hx
    · filter_upwards [hu, hG] with x hu hG
      rw [hu, hG]
  · intro κ₁ κ₂
    filter_upwards [hlevelsSubtype] with x hx
    by_cases hm : z.val.fst x ∈ S
    · have hG : z.val.snd x = 0 := hx ⟨z.val.fst x, hm⟩ rfl
      simp [hm, hG]
    · simp [hm]

end Wiener

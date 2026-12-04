/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
public import PParabolic.Perron.Perron
public import PParabolic.Perron.LowerPerronPast
import PParabolic.Analysis.TestFunctions.PositiveSmoothOrder
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener Wiener.Comparison
open scoped Topology ENNReal

private theorem exists_irregularity_cutoff {n : ℕ}
    (W : Set (PParabolic.Space n × ℝ)) (hW : IsOpen W)
    (hzeroW : ((0:PParabolic.Space n),(0:ℝ)) ∈ W) :
    ∃ χ : PParabolic.Space n × ℝ → ℝ, Continuous χ ∧ tsupport χ ⊆ W ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ᶠ y in 𝓝 ((0:PParabolic.Space n),(0:ℝ)), χ y = 1) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hzeroW)
  have hr2 : 0 < r/2 := by positivity
  have hK : IsCompact (Metric.closedBall ((0:PParabolic.Space n),(0:ℝ)) (r/2)) := isCompact_closedBall _ _
  have hKW : Metric.closedBall ((0:PParabolic.Space n),(0:ℝ)) (r/2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hball
  obtain ⟨χ,hχ,_hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hW hKW
  refine ⟨χ,hχ.continuous,hsχ,hχ01,?_⟩
  apply hχone.filter_mono (nhds_le_nhdsSet ?_)
  simp only [Metric.mem_closedBall, dist_self]
  exact hr2.le

private theorem perron_literal_duality {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (g : ContinuousMap (frontier Θ) ℝ) :
    ∀ y, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g y = -PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ (-g) y := by
  classical
  have hLU (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g) :
      (fun z => -v z) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g) := by
    rcases hv with ⟨hv,⟨c,hc⟩,hb⟩
    refine ⟨hv,⟨-c,?_⟩,?_⟩
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      change (-g ζ : ℝ) ≤ Filter.liminf (fun z => -v z) (𝓝[Θ] (ζ : PParabolic.Space n × ℝ))
      rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hb ζ)
  have hUL (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g)) :
      (fun z => -v z) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g := by
    rcases hv with ⟨hv,⟨c,hc⟩,hb⟩
    refine ⟨?_,⟨-c,?_⟩,?_⟩
    · change PParabolic.IsSuperparabolic p Θ (fun z => - -v z)
      simpa only [neg_neg] using hv
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      change Filter.limsup (fun z => -v z) (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤ (g ζ : EReal)
      rw [show (fun z => -v z) = -v from rfl, EReal.limsup_neg]
      have hh := EReal.neg_le_neg_iff.mpr (hb ζ)
      simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using hh
  intro y
  change (⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, v.1 y) =
    -(⨅ v : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g), v.1 y)
  apply le_antisymm
  · apply iSup_le
    intro v
    have hv : (⨅ w : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g), w.1 y) ≤ -v.1 y :=
      iInf_le (fun w : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g) => w.1 y) ⟨fun z => -v.1 z,hLU v.1 v.2⟩
    have hh := EReal.neg_le_neg_iff.mpr hv
    simpa only [neg_neg] using hh
  · have hh : -(⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, v.1 y) ≤
        (⨅ w : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g), w.1 y) := by
      apply le_iInf
      intro w
      have hw : -w.1 y ≤ (⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, v.1 y) :=
        le_iSup (fun v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g => v.1 y) ⟨fun z => -w.1 z,hUL w.1 w.2⟩
      have ht := EReal.neg_le_neg_iff.mpr hw
      simpa only [neg_neg] using ht
    have ht := EReal.neg_le_neg_iff.mpr hh
    simpa only [neg_neg] using ht

private theorem superparabolic_restrict_past {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → EReal}
    (hf : PParabolic.IsSuperparabolic p U f) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V f := by
  refine ⟨hf.1.mono hVU, fun z hz => hf.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hf.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    exact hf.2.2.2 a b s t hab hst (hcl.trans hVU) h hcont hpara hbd z hz

private theorem perron_competitor_past_below {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (U : PParabolic.Space n × ℝ → EReal) (hU : PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) U)
    (hUnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (0:EReal) ≤ U z)
    (h : ℝ) (hh : 0 < h) (W : Set (PParabolic.Space n × ℝ))
    (hboundary : ∀ ξ ∈ frontier Θ, ξ ∈ W → ξ.2 < 0 →
      (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ))
    (χ : PParabolic.Space n × ℝ → ℝ) (hsχ : tsupport χ ⊆ W)
    (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (g : ContinuousMap (frontier Θ) ℝ) (hg : ∀ ξ, g ξ = h*χ ξ.1)
    (V : PParabolic.Space n × ℝ → EReal) (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g) :
    (∀ ξ ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ξ.2 < 0 →
      Filter.limsup V (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤
        Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ)) ∧
    ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, V y ≤ U y := by
  let D := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  have hDopen : IsOpen D := hΘ.inter (isOpen_lt continuous_snd continuous_const)
  have hDbdd : Bornology.IsBounded D := hΘbdd.subset inter_subset_left
  have hVsub : PParabolic.IsSubparabolic p D V := by
    exact superparabolic_restrict_past hV.1 hDopen inter_subset_left
  have hbd : ∀ ξ ∈ frontier D, ξ.2 < 0 →
      ⊥ < Filter.liminf U (𝓝[D] ξ) ∧ Filter.limsup V (𝓝[D] ξ) < ⊤ ∧
      Filter.limsup V (𝓝[D] ξ) ≤ Filter.liminf U (𝓝[D] ξ) := by
    intro ξ hξ hξt
    have hξΘ : ξ ∈ frontier Θ := by
      have hc : ξ ∈ closure Θ := (closure_mono (show D ⊆ Θ from inter_subset_left))
        (frontier_subset_closure hξ)
      have hnD : ξ ∉ D := by
        have hx : ξ ∈ closure D \ D := by rw [← hDopen.frontier_eq]; exact hξ
        exact hx.2
      have hnΘ : ξ ∉ Θ := fun h => hnD ⟨h,hξt⟩
      rw [hΘ.frontier_eq]
      exact ⟨hc,hnΘ⟩
    have hlimV : Filter.limsup V (𝓝[D] ξ) ≤ (g ⟨ξ,hξΘ⟩ : EReal) := by
      apply (Filter.limsup_le_iff).2
      intro c hc
      exact (((Filter.limsup_le_iff).1 (hV.2.2 ⟨ξ,hξΘ⟩)) c hc).filter_mono
        (nhdsWithin_mono ξ (show D ⊆ Θ from inter_subset_left))
    have hU0 : (0:EReal) ≤ Filter.liminf U (𝓝[D] ξ) :=
      Filter.le_liminf_of_le (h := Filter.eventually_of_mem self_mem_nhdsWithin hUnonneg)
    have hg0 : 0 ≤ g ⟨ξ,hξΘ⟩ := by rw [hg]; exact mul_nonneg hh.le (hχ01 ξ).1
    have hgh : g ⟨ξ,hξΘ⟩ ≤ h := by
      rw [hg]; nlinarith only [hh,(hχ01 ξ).2]
    have hgU : (g ⟨ξ,hξΘ⟩ : EReal) ≤ Filter.liminf U (𝓝[D] ξ) := by
      by_cases hw : ξ ∈ W
      · exact (EReal.coe_le_coe_iff.mpr hgh).trans (hboundary ξ hξΘ hw hξt)
      · have hc : χ ξ = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hw (hsχ hx))
        have hgzero : g ⟨ξ,hξΘ⟩ = 0 := by rw [hg,hc,mul_zero]
        rw [hgzero]; exact hU0
    obtain ⟨c,hc⟩ := hV.2.1
    have hVU : Filter.limsup V (𝓝[D] ξ) ≤ (c:EReal) :=
      Filter.limsup_le_of_le (h := Filter.eventually_of_mem self_mem_nhdsWithin
        (fun y hy => hc y hy.1))
    exact ⟨(EReal.bot_lt_coe 0).trans_le hU0,
      hVU.trans_lt (EReal.coe_lt_top c),hlimV.trans hgU⟩
  refine ⟨fun ξ hξ ht => (hbd ξ hξ ht).2.2,?_⟩
  intro y hy
  exact PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp D hDopen hDbdd U V hU hVsub 0 hbd y hy hy.2

/-- Assuming `U` is a nonnegative bounded superparabolic majorant, satisfies
the boundary lower bound `h` on `W` (`hboundary`), and `z` approaches the
origin with `limsup U (z j) < h` (`hdeficit`), there are a cutoff and boundary
data with the listed Perron bounds. -/
private theorem perron_irregularity_from_past_majorant {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (hzero : ((0:PParabolic.Space n), (0:ℝ)) ∈ frontier Θ)
    (U : PParabolic.Space n × ℝ → EReal)
    (hU : PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) U)
    (hUnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (0:EReal) ≤ U z)
    (_hUbdd : ∃ M : ℝ, ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, U z ≤ (M:EReal))
    (h : ℝ) (hh : 0 < h) (W : Set (PParabolic.Space n × ℝ)) (hW : IsOpen W)
    (hzeroW : ((0:PParabolic.Space n), (0:ℝ)) ∈ W)
    (hboundary : ∀ ξ ∈ frontier Θ, ξ ∈ W → ξ.2 < 0 →
      (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ))
    (z : ℕ → PParabolic.Space n × ℝ) (hz : ∀ j, z j ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
    (hzlim : Tendsto z atTop (𝓝 ((0:PParabolic.Space n),(0:ℝ))))
    (hdeficit : Filter.limsup (fun j => U (z j)) atTop < (h:EReal)) :
    ∃ (χ : PParabolic.Space n × ℝ → ℝ) (g : ContinuousMap (frontier Θ) ℝ),
      Continuous χ ∧ tsupport χ ⊆ W ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ᶠ y in 𝓝 ((0:PParabolic.Space n),(0:ℝ)), χ y = 1) ∧
      (∀ ξ : frontier Θ, g ξ = h*χ ξ.1) ∧
      (∀ ξ : frontier Θ, 0 ≤ g ξ ∧ g ξ ≤ h) ∧
      (∀ᶠ y in 𝓝 ((0:PParabolic.Space n),(0:ℝ)), ∀ hy : y ∈ frontier Θ, g ⟨y,hy⟩ = h) ∧
      g ⟨((0:PParabolic.Space n),(0:ℝ)),hzero⟩ = h ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g →
        (∀ (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier Θ), ξ.2 < 0 →
          Filter.limsup V (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ (g ⟨ξ,hξ⟩ : EReal) ∧
          (0 < g ⟨ξ,hξ⟩ →
            (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ)) ∧
          (g ⟨ξ,hξ⟩ = 0 →
            (0:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ))) ∧
        (∀ ξ ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ξ.2 < 0 →
          Filter.limsup V (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤
            Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ)) ∧
        ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, V y ≤ U y) ∧
      (∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g y ≤ U y) ∧
      Filter.limsup (fun j => PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g (z j)) atTop < (h:EReal) ∧
      (∀ y, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g y = -PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ (-g) y) ∧
      ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨((0:PParabolic.Space n),(0:ℝ)),hzero⟩ := by
  obtain ⟨χ,hχ,hsχ,hχ01,hχone⟩ := exists_irregularity_cutoff W hW hzeroW
  let g : ContinuousMap (frontier Θ) ℝ :=
    ⟨fun ξ => h*χ ξ.1, continuous_const.mul (hχ.comp continuous_subtype_val)⟩
  have hg : ∀ ξ : frontier Θ, g ξ = h*χ ξ.1 := fun _ => rfl
  have hg01 : ∀ ξ : frontier Θ, 0 ≤ g ξ ∧ g ξ ≤ h := by
    intro ξ
    rw [hg]
    exact ⟨mul_nonneg hh.le (hχ01 ξ.1).1, by nlinarith [(hχ01 ξ.1).2]⟩
  have hgzero : g ⟨((0:PParabolic.Space n),(0:ℝ)),hzero⟩ = h := by
    have hχzero : χ ((0:PParabolic.Space n),(0:ℝ)) = 1 := hχone.self_of_nhds
    simp only [hg,hχzero,mul_one]
  have hlocal : ∀ᶠ y in 𝓝 ((0:PParabolic.Space n),(0:ℝ)), ∀ hy : y ∈ frontier Θ, g ⟨y,hy⟩ = h := by
    filter_upwards [hχone] with y hy hyΘ
    simp only [hg,hy,mul_one]
  have hcomp : ∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g →
      (∀ (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier Θ), ξ.2 < 0 →
        Filter.limsup V (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ (g ⟨ξ,hξ⟩ : EReal) ∧
        (0 < g ⟨ξ,hξ⟩ → (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ)) ∧
        (g ⟨ξ,hξ⟩ = 0 → (0:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ))) ∧
      (∀ ξ ∈ frontier (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ), ξ.2 < 0 →
        Filter.limsup V (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤
          Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ)) ∧
      ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, V y ≤ U y := by
    intro V hV
    refine ⟨?_,perron_competitor_past_below hn p hp Θ hΘ hΘbdd U hU hUnonneg h hh W hboundary χ hsχ hχ01 g hg V hV⟩
    intro ξ hξ hξt
    have hlim : Filter.limsup V (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) ≤ (g ⟨ξ,hξ⟩ : EReal) := by
      apply (Filter.limsup_le_iff).2
      intro c hc
      exact (((Filter.limsup_le_iff).1 (hV.2.2 ⟨ξ,hξ⟩)) c hc).filter_mono
        (nhdsWithin_mono ξ (show PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Θ from inter_subset_left))
    have hU0 : (0:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) :=
      Filter.le_liminf_of_le (h := Filter.eventually_of_mem self_mem_nhdsWithin hUnonneg)
    refine ⟨hlim,?_,fun _ => hU0⟩
    intro hgpos
    have hχne : χ ξ ≠ 0 := by
      intro hχzero
      have : g ⟨ξ,hξ⟩ = 0 := by rw [hg,hχzero,mul_zero]
      linarith
    exact hboundary ξ hξ (hsχ (subset_tsupport χ hχne)) hξt
  have henv : ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g y ≤ U y := by
    intro y hy
    change (⨆ V : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, V.1 y) ≤ U y
    exact iSup_le (fun V => (hcomp V.1 V.2).2.2 y hy)
  have hseq : Filter.limsup (fun j => PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g (z j)) atTop < (h:EReal) :=
    (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun j => henv (z j) (hz j))).trans_lt hdeficit
  have hdual := perron_literal_duality hn p Θ g
  refine ⟨χ,g,hχ,hsχ,hχ01,hχone,hg,hg01,hlocal,hgzero,hcomp,henv,hseq,hdual,?_⟩
  intro hreg
  have hzn : Tendsto z atTop (𝓝[Θ] ((0:PParabolic.Space n),(0:ℝ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzlim,Filter.Eventually.of_forall (fun j => (hz j).1)⟩
  have hu : Tendsto (fun j => PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ (-g) (z j)) atTop
      (𝓝 ((-h:ℝ):EReal)) := by
    have ht := (hreg (-g)).comp hzn
    simpa only [ContinuousMap.neg_apply,hgzero,Function.comp_def] using ht
  have hl : Filter.limsup (fun j => PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g (z j)) atTop = (h:EReal) := by
    have heq : (fun j => PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g (z j)) =
        -(fun j => PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ (-g) (z j)) := by
      funext j; exact hdual (z j)
    rw [heq,EReal.limsup_neg,hu.liminf_eq]
    simp only [EReal.coe_neg,neg_neg]
  rw [hl] at hseq
  exact lt_irrefl _ hseq

/-- Assuming a nonnegative bounded superparabolic majorant satisfies the
boundary lower bound (`hboundary`) and a sequence approaching the origin has
limsup below `h` (`hdeficit`), the Perron point is irregular. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_irregularity_parent {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (hzero : ((0:PParabolic.Space n), (0:ℝ)) ∈ frontier Θ)
    (U : PParabolic.Space n × ℝ → EReal)
    (hU : PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) U)
    (hUnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (0:EReal) ≤ U z)
    (hUbdd : ∃ M : ℝ, ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, U z ≤ (M:EReal))
    (h : ℝ) (hh : 0 < h) (W : Set (PParabolic.Space n × ℝ)) (hW : IsOpen W)
    (hzeroW : ((0:PParabolic.Space n), (0:ℝ)) ∈ W)
    (hboundary : ∀ ξ ∈ frontier Θ, ξ ∈ W → ξ.2 < 0 →
      (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ))
    (z : ℕ → PParabolic.Space n × ℝ) (hz : ∀ j, z j ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
    (hzlim : Tendsto z atTop (𝓝 ((0:PParabolic.Space n),(0:ℝ))))
    (hdeficit : Filter.limsup (fun j => U (z j)) atTop < (h:EReal)) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨((0:PParabolic.Space n),(0:ℝ)),hzero⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hirr⟩ :=
    Wiener.PotentialTheory.perron_irregularity_from_past_majorant hn p hp Θ hΘ hΘbdd hzero U hU hUnonneg hUbdd h hh W hW hzeroW hboundary z hz hzlim hdeficit
  exact hirr
end Wiener.PotentialTheory
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

private theorem superparabolic_restrict_open_eus1 {n : ℕ} {p : PParabolic.Exponent}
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

private theorem superparabolic_congr_on_eus1 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {f g : PParabolic.Space n × ℝ → EReal}
    (hf : PParabolic.IsSuperparabolic p U f) (hfg : EqOn f g U) :
    PParabolic.IsSuperparabolic p U g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hf.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hfg hy
  · intro z hz
    rw [← hfg hz]
    exact hf.2.1 z hz
  · apply hf.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, htop⟩
    exact ⟨hz, (hfg hz).symm ▸ htop⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← hfg (hcl (subset_closure hz))]
    apply hf.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [hfg (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

/-- Assuming `hv` is subparabolic on the negative-time part of `Θ` and `hbd`
orders the constant extension below the continuous p-parabolic function on the
box boundary, the same ordering holds inside the box at negative times. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.constant_future_extension_past_e1_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (_hbounded : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,
      (m : EReal) ≤ v z ∧ v z ≤ (M : EReal))
    (lo hi : PParabolic.Space n) (s t : ℝ) (_hlohi : ∀ i, lo i < hi i)
    (hst : s < 0) (ht : 0 < t)
    (hQΘ : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ Θ)
    (hQcompact : IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)))
    (H : PParabolic.Space n × ℝ → ℝ)
    (hHcont : ContinuousOn H (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)))
    (hHpara : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) H)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
      PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (H z : EReal)) :
    ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, z.2 < 0 → v z ≤ (H z : EReal) := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox lo hi s t
  let O : Set (PParabolic.Space n × ℝ) := Q ∩ {z | z.2 < 0}
  have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hOopen : IsOpen O := hQopen.inter (isOpen_lt continuous_snd continuous_const)
  have hOQ : O ⊆ Q := inter_subset_left
  have hOΘ : O ⊆ Θ := hOQ.trans (subset_closure.trans hQΘ)
  have hOneg : O ⊆ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := by
    intro z hz
    exact ⟨hOΘ hz, hz.2⟩
  have hvO : PParabolic.IsSubparabolic p O v := by
    change PParabolic.IsSuperparabolic p O (fun z => -v z)
    exact Wiener.Comparison.superparabolic_restrict_open_eus1 hv hOopen hOneg
  have hOcompact : IsCompact (closure O) :=
    hQcompact.of_isClosed_subset isClosed_closure (closure_mono hOQ)
  have hObounded : Bornology.IsBounded O := hOcompact.isBounded.subset subset_closure
  have hHparO : PParabolic.IsPParabolic p O H :=
    PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p Q O hOQ H hHpara
  have hWeakSuper : PParabolic.IsWeakSupersolution p O H := by
    rcases hHparO.2 with ⟨hlocal, G, hG, heq⟩
    exact ⟨hlocal, G, hG, fun φ hφ => by rw [heq φ]⟩
  have hlower : ∀ z ∈ O, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ c : ℝ, ∀ᵐ y ∂(volume.restrict O).restrict V, c ≤ H y := by
    intro z hz
    have hAt : ContinuousAt H z :=
      (hHcont z (subset_closure (hOQ hz))).continuousAt
        (mem_of_superset (hQopen.mem_nhds (hOQ hz)) subset_closure)
    let c : ℝ := H z - 1
    have hev : {y : PParabolic.Space n × ℝ | dist (H y) (H z) < 1} ∈ 𝓝 z := by
      exact hAt.eventually (Metric.ball_mem_nhds (H z) (by norm_num))
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, c, ?_⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    have hynear : dist (H y) (H z) < 1 := hrsub hy
    have hyabs : |H y - H z| < 1 := by simpa only [Real.dist_eq] using hynear
    have hylower := (abs_lt.mp hyabs).1
    dsimp [c]
    linarith
  obtain ⟨r, hrrep, hrSuper⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source hn p O hOopen H hWeakSuper hlower
  have hEq : EqOn r (fun z => (H z : EReal)) O := by
    intro z hz
    have hAt : ContinuousAt H z :=
      (hHcont z (subset_closure (hOQ hz))).continuousAt
        (mem_of_superset (hQopen.mem_nhds (hOQ hz)) subset_closure)
    rw [hrrep ⟨z, hz⟩]
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      O hOopen H ⟨z, hz⟩ hAt
  have hSuperH : PParabolic.IsSuperparabolic p O (fun z => (H z : EReal)) :=
    Wiener.Comparison.superparabolic_congr_on_eus1 hrSuper hEq
  have hBoundary : ∀ ζ ∈ frontier O, ζ.2 < 0 →
      ⊥ < Filter.liminf (fun z => (H z : EReal)) (𝓝[O] ζ) ∧
      Filter.limsup v (𝓝[O] ζ) < ⊤ ∧
      Filter.limsup v (𝓝[O] ζ) ≤
        Filter.liminf (fun z => (H z : EReal)) (𝓝[O] ζ) := by
    intro ζ hζ hζt
    have hζclO : ζ ∈ closure O := hζ.1
    have hζclQ : ζ ∈ closure Q := closure_mono hOQ hζclO
    have hζΘ : ζ ∈ Θ := hQΘ hζclQ
    have hζneg : ζ ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := ⟨hζΘ, hζt⟩
    have hζnotO : ζ ∉ O := by
      rw [(hOopen.frontier_eq)] at hζ
      exact hζ.2
    have hζQnot : ζ ∉ Q := by
      intro hζQ
      exact hζnotO ⟨hζQ, hζt⟩
    have hζprod : ζ ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s t := by
      simpa only [Q, PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi (lt_trans hst ht)] using hζclQ
    have htimes : s ≤ ζ.2 ∧ ζ.2 ≤ t := hζprod.2
    have hζboxBd : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
      rw [PParabolic.Analysis.Comparison.comparisonBoundary]
      rcases eq_or_lt_of_le htimes.1 with hEq | hgt
      · left
        exact ⟨hζprod.1, by simp [hEq]⟩
      · right
        have hxnot : ζ.1 ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := by
          intro hx
          apply hζQnot
          change ζ.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ ζ.2 ∈ Ioo s t
          exact ⟨hx, hgt, lt_trans hζt ht⟩
        have hxfront : ζ.1 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
          rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]
          exact ⟨hζprod.1, hxnot⟩
        exact ⟨hxfront, htimes.1, htimes.2⟩
    have hζvH : v ζ ≤ (H ζ : EReal) := by
      have hext : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m ζ = v ζ := by
        simp [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, hζt]
      rw [← hext]
      exact hbd ζ hζboxBd
    have hHcontE : ContinuousOn (fun z => (H z : EReal)) (closure Q) :=
      continuous_coe_real_ereal.comp_continuousOn hHcont
    have hO_ne : (𝓝[O] ζ).NeBot := by
      apply nhdsWithin_neBot.mpr
      intro S hS
      obtain ⟨y, hyS, hyO⟩ := mem_closure_iff_nhds.mp hζclO S hS
      exact ⟨y, hyS, hyO⟩
    let : (𝓝[O] ζ).NeBot := hO_ne
    have hHfilter : Tendsto (fun z => (H z : EReal)) (𝓝[O] ζ)
        (𝓝 (H ζ : EReal)) :=
      (hHcontE ζ hζclQ).mono_left
        (nhdsWithin_mono ζ (hOQ.trans subset_closure))
    have hlimH : Filter.liminf (fun z => (H z : EReal)) (𝓝[O] ζ) =
        (H ζ : EReal) := hHfilter.liminf_eq
    have hUpper : UpperSemicontinuousWithinAt v O ζ := by
      have hUSC : UpperSemicontinuousOn v (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) := by
        intro z hz a ha
        have he := hv.1 z hz (-a) (EReal.neg_lt_neg_iff.mpr ha)
        simpa only [EReal.neg_lt_neg_iff] using he
      exact (hUSC ζ hζneg).mono hOneg
    have hlimv : Filter.limsup v (𝓝[O] ζ) ≤ v ζ :=
      upperSemicontinuousWithinAt_iff_limsup_le.mp hUpper
    have hlimvH : Filter.limsup v (𝓝[O] ζ) ≤
        Filter.liminf (fun z => (H z : EReal)) (𝓝[O] ζ) := by
      rw [hlimH]
      exact hlimv.trans hζvH
    exact ⟨by rw [hlimH]; exact EReal.bot_lt_coe (H ζ),
      lt_of_le_of_lt hlimvH (by rw [hlimH]; exact EReal.coe_lt_top (H ζ)), hlimvH⟩
  have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp O hOopen hObounded
    (fun z => (H z : EReal)) v hSuperH hvO 0 hBoundary
  intro z hz hzt
  have hzO : z ∈ O := ⟨hz, hzt⟩
  exact hcmp z hzO hzt

end Wiener.Comparison

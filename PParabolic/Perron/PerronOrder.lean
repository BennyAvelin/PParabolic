/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Perron.Perron.BoundedOpenComparison
public import PParabolic.Perron.Perron
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener
open scoped Topology ENNReal

private theorem perron_bounded_open_frontier_nonempty {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUbdd : Bornology.IsBounded U) : (frontier U).Nonempty := by
  classical
  by_contra hfront
  have hfrontEq : frontier U = ∅ := Set.not_nonempty_iff_eq_empty.mp hfront
  have hclosureU : closure U = U := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzU
      have hzfront : z ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hz, hzU⟩
      rw [hfrontEq] at hzfront
      exact hzfront
    · exact subset_closure
  have hUcompact : IsCompact U := by
    rw [← hclosureU]
    exact hUbdd.isCompact_closure
  obtain ⟨z₀, hz₀, hzmax⟩ := hUcompact.exists_isMaxOn hUne continuous_snd.continuousOn
  have hlineOpen : IsOpen ((fun t : ℝ => (z₀.1, t)) ⁻¹' U) :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hzline : z₀.2 ∈ (fun t : ℝ => (z₀.1, t)) ⁻¹' U := hz₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hlineOpen.mem_nhds hzline)
  have hstep : z₀.2 + r / 2 ∈ Metric.ball z₀.2 r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hyU : (z₀.1, z₀.2 + r / 2) ∈ U := hball hstep
  have hmaxY := hzmax hyU
  change z₀.2 + r / 2 ≤ z₀.2 at hmaxY
  linarith

/-- If a lower Perron competitor lies below an upper competitor on the
boundary of a bounded open set, it lies below it throughout the set. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_order_suffComparison_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ)
    (V W : PParabolic.Space n × ℝ → EReal)
    (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f)
    (hW : W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f) :
    ∀ z ∈ U, V z ≤ W z := by
  intro z hz
  obtain ⟨hVsub, hVbound, hVboundary⟩ := hV
  obtain ⟨hWsuper, hWbound, hWboundary⟩ := hW
  exact PParabolic.Perron.Internal.Resolutivity.Perron.d1_comparison_on_bounded_open_set (by omega) p U hU
    ⟨z, hz⟩ hbU W V hWsuper hVsub hWbound hVbound
    (fun ζ hζ => (hVboundary ⟨ζ, hζ⟩).trans (hWboundary ⟨ζ, hζ⟩)) z hz

/-- The Perron envelopes have the stated extrema, constant competitors, boundary
ordering, and finite bounds. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_order_proof_step_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ) :
    ∃ m M : ℝ,
      IsCompact (frontier U) ∧ (frontier U).Nonempty ∧
      (∃ ζ : frontier U, f ζ = m) ∧ (∀ ζ : frontier U, m ≤ f ζ) ∧
      (∃ ζ : frontier U, f ζ = M) ∧ (∀ ζ : frontier U, f ζ ≤ M) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f ∧
      (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f →
        ∀ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f →
          ∀ ζ : frontier U,
            ⊥ < Filter.liminf W (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ∧
            Filter.limsup V (𝓝[U] (ζ : PParabolic.Space n × ℝ)) < ⊤) ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f →
        ∀ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f →
          ∀ ζ : frontier U,
            Filter.limsup V (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal) ∧
            (f ζ : EReal) ≤ Filter.liminf W (𝓝[U] (ζ : PParabolic.Space n × ℝ))) ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f →
        ∀ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f → ∀ z ∈ U, V z ≤ W z) ∧
      (∀ z ∈ U,
        (m : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ∧
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ∧
        PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≤ (M : EReal)) := by
  classical
  have hfrontCompact : IsCompact (frontier U) := by
    rw [hU.frontier_eq]
    exact hUbdd.isCompact_closure.diff hU
  have hfrontNonempty := Wiener.PotentialTheory.perron_bounded_open_frontier_nonempty U hU hUne hUbdd
  obtain ⟨ζ₀, hζ₀⟩ := (show (frontier U).Nonempty from hfrontNonempty)
  let : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hfrontCompact
  let : Nonempty (frontier U) := ⟨⟨ζ₀, hζ₀⟩⟩
  obtain ⟨ζmin, hζmin, hmin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨ζmax, hζmax, hmax⟩ := isCompact_univ.exists_isMaxOn
    Set.univ_nonempty f.continuous.continuousOn
  let m : ℝ := f ζmin
  let M : ℝ := f ζmax
  have hmle (ζ : frontier U) : m ≤ f ζ := by
    exact hmin (Set.mem_univ ζ)
  have hfle (ζ : frontier U) : f ζ ≤ M := by
    exact hmax (Set.mem_univ ζ)
  have hmClass : (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f := by
    change PParabolic.IsSubparabolic p U (fun _ => (m : EReal)) ∧
      (∃ c : ℝ, ∀ z ∈ U, (m : EReal) ≤ (c : EReal)) ∧
      ∀ ζ : frontier U, Filter.limsup (fun _ : PParabolic.Space n × ℝ => (m : EReal))
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)
    refine ⟨?_, ⟨m, fun _ _ => le_rfl⟩, ?_⟩
    · change PParabolic.IsSuperparabolic p U (fun z => -((m : EReal)))
      simpa using PParabolic.IsSuperparabolic.const p U hU (-m)
    · intro ζ
      let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
      rw [Filter.limsup_const]
      exact EReal.coe_le_coe_iff.mpr (hmle ζ)
  have hMClass : (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f := by
    change PParabolic.IsSuperparabolic p U (fun _ => (M : EReal)) ∧
      (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ (M : EReal)) ∧
      ∀ ζ : frontier U, Filter.liminf (fun _ : PParabolic.Space n × ℝ => (M : EReal))
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)
    refine ⟨PParabolic.IsSuperparabolic.const p U hU M,
      ⟨M, fun _ _ => le_rfl⟩, ?_⟩
    intro ζ
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [Filter.liminf_const]
    exact EReal.coe_le_coe_iff.mpr (hfle ζ)
  have hfiniteE1 : ∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f →
      ∀ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f →
        ∀ ζ : frontier U,
          ⊥ < Filter.liminf W (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ∧
          Filter.limsup V (𝓝[U] (ζ : PParabolic.Space n × ℝ)) < ⊤ := by
    intro V hV W hW ζ
    change PParabolic.IsSubparabolic p U V ∧
        (∃ c : ℝ, ∀ z ∈ U, V z ≤ (c : EReal)) ∧
        ∀ ξ : frontier U,
          Filter.limsup V (𝓝[U] (ξ : PParabolic.Space n × ℝ)) ≤ (f ξ : EReal) at hV
    change PParabolic.IsSuperparabolic p U W ∧
        (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ W z) ∧
        ∀ ξ : frontier U,
          Filter.liminf W (𝓝[U] (ξ : PParabolic.Space n × ℝ)) ≥ (f ξ : EReal) at hW
    obtain ⟨_, ⟨cV, hVbound⟩, _⟩ := hV
    obtain ⟨_, ⟨cW, hWbound⟩, _⟩ := hW
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    have hWboundEvent : ∀ᶠ y in 𝓝[U] (ζ : PParabolic.Space n × ℝ), (cW : EReal) ≤ W y :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => hWbound y hy)
    have hVboundEvent : ∀ᶠ y in 𝓝[U] (ζ : PParabolic.Space n × ℝ), V y ≤ (cV : EReal) :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => hVbound y hy)
    have hWlower : (cW : EReal) ≤
        Filter.liminf W (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      Filter.le_liminf_of_le (h := hWboundEvent)
    have hVupper : Filter.limsup V (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (cV : EReal) :=
      Filter.limsup_le_of_le (h := hVboundEvent)
    exact ⟨(EReal.bot_lt_coe cW).trans_le hWlower,
      lt_of_le_of_lt hVupper (EReal.coe_lt_top cV)⟩
  have hpair : ∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f →
      ∀ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f → ∀ z ∈ U, V z ≤ W z := by
    intro V hV W hW z hz
    exact PParabolic.Perron.Internal.PotentialTheory.perron_order_suffComparison_use_source hn p hp U hU hUbdd f V W hV hW z hz
  have henv (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (m : EReal) ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ∧
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ∧
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≤ (M : EReal) := by
    constructor
    · change (m : EReal) ≤
        (⨆ V : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f, V.1 z)
      exact le_iSup_of_le ⟨fun _ => (m : EReal), hmClass⟩ (by simp)
    constructor
    · change (⨆ V : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f, V.1 z) ≤
        (⨅ W : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f, W.1 z)
      apply iSup_le
      intro V
      apply le_iInf
      intro W
      exact hpair V.1 V.2 W.1 W.2 z hz
    · change (⨅ W : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f, W.1 z) ≤ (M : EReal)
      exact iInf_le (fun W' : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f => W'.1 z)
        ⟨fun _ => (M : EReal), hMClass⟩
  refine ⟨m, M, hfrontCompact, hfrontNonempty,
    ⟨ζmin, rfl⟩, hmle, ⟨ζmax, rfl⟩, hfle, hmClass, hMClass,
    hfiniteE1, ?_, hpair, ?_⟩
  · intro V hV W hW ζ
    exact ⟨(hV.2.2 ζ), hW.2.2 ζ⟩
  · intro z hz
    exact henv z hz

/-- Perron order and finiteness for the literal source envelopes. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_order_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ) :
    (∃ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f) ∧
    (∃ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f) ∧
    (∀ z ∈ U,
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≠ ⊥ ∧
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≠ ⊤ ∧
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≠ ⊥ ∧
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≠ ⊤) ∧
    (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f →
      ∀ W, W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f → ∀ z ∈ U,
        V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ∧
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ∧
        PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≤ W z) := by
  obtain ⟨m, M, _hfrontCompact, _hfrontNonempty, _hmattained, _hmle,
      _hMattained, _hMle, hmClass, hMClass, _hfiniteE1, _hboundary, hpair, henv⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_proof_step_source hn p hp U hUne hU hUbdd f
  have hfinite (z : PParabolic.Space n × ℝ) (hz : z ∈ U) := henv z hz
  refine ⟨⟨_, hmClass⟩, ⟨_, hMClass⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨hml, hmid, hMu⟩ := hfinite z hz
    have hlowBot : PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe m).trans_le hml)
    have hlowTop : PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top M) (hmid.trans hMu)
    have hupBot : PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe m).trans_le (hml.trans hmid))
    have hupTop : PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top M) hMu
    exact ⟨hlowBot, hlowTop, hupBot, hupTop⟩
  · intro V hV W hW z hz
    have hVenv : V z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z := by
      change V z ≤ (⨆ V' : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f, V'.1 z)
      exact le_iSup_of_le ⟨V, hV⟩ le_rfl
    have henvW : PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≤ W z := by
      change (⨅ W' : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f, W'.1 z) ≤ W z
      exact iInf_le (fun W' : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f => W'.1 z) ⟨W, hW⟩
    exact ⟨hVenv, henv z hz |>.2.1, henvW⟩

end Wiener.PotentialTheory

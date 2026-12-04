/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Supersolutions.Classes
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.UpperCompetitorBounds
import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
open Filter Set Wiener
open scoped Topology

namespace Wiener.PotentialTheory

private theorem bounded_open_frontier_nonempty {n : ℕ}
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

private theorem upperPerron_minimum_member {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ))
    (v w : PParabolic.Space n × ℝ → EReal)
    (hv : v ∈ PParabolic.upperPerronClass p U f)
    (hw : w ∈ PParabolic.upperPerronClass p U f) :
    (fun z => min (v z) (w z)) ∈ PParabolic.upperPerronClass p U f := by
  rcases hv with ⟨hvS, ⟨a, ha⟩, hvbd⟩
  rcases hw with ⟨hwS, ⟨b, hb⟩, hwbd⟩
  refine ⟨hvS.min hwS, ⟨min a b, ?_⟩, ?_⟩
  · intro z hz
    exact le_min
      ((EReal.coe_le_coe_iff.mpr (min_le_left a b)).trans (ha z hz))
      ((EReal.coe_le_coe_iff.mpr (min_le_right a b)).trans (hb z hz))
  · intro ζ
    apply (Filter.le_liminf_iff).2
    intro q hq
    have hvE := (Filter.le_liminf_iff).1 (hvbd ζ) q hq
    have hwE := (Filter.le_liminf_iff).1 (hwbd ζ) q hq
    filter_upwards [hvE, hwE] with z hzv hzw
    exact lt_min hzv hzw

private theorem upperPerron_fold_minimum_member {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ))
    (v : PParabolic.Space n × ℝ → EReal) (vs : List (PParabolic.Space n × ℝ → EReal))
    (hv : v ∈ PParabolic.upperPerronClass p U f)
    (hvs : ∀ w ∈ vs, w ∈ PParabolic.upperPerronClass p U f) :
    vs.foldl (fun a b z => min (a z) (b z)) v ∈ PParabolic.upperPerronClass p U f := by
  induction vs generalizing v hv with
  | nil => simpa using hv
  | cons w ws ih =>
    have hw : w ∈ PParabolic.upperPerronClass p U f := hvs w (by simp)
    have hrest : ∀ y ∈ ws, y ∈ PParabolic.upperPerronClass p U f := by
      intro y hy
      exact hvs y (by simp [hy])
    simpa only [List.foldl_cons] using
      ih (fun z => min (v z) (w z))
        (upperPerron_minimum_member p U f v w hv hw) hrest

private theorem upperPerron_member_explicit_properties {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ))
    (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.upperPerronClass p U f) :
    LowerSemicontinuousOn v U ∧
    (∀ z ∈ U, v z ≠ ⊥) ∧
    U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
    (∀ (a b : PParabolic.Space n) (s t : ℝ), (∀ i, a i < b i) → s < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U →
      ∀ h : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
        PParabolic.IsPParabolic p
          (PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
          (h z : EReal) ≤ v z) →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t,
          (h z : EReal) ≤ v z) ∧
    (∀ ζ : frontier U,
      Filter.liminf (fun z : PParabolic.Space n × ℝ => v z)
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) := by
  rcases hv with ⟨hvS, _hbound, hvbd⟩
  exact ⟨hvS.1, hvS.2.1, hvS.2.2.1, hvS.2.2.2, hvbd⟩

/-- The source proof step for finite upper-class minima and truncation by the
boundary maximum, with the literal envelope infimum retained. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.upper_perron_finite_minima_source {n : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty)
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (f : C(frontier U, ℝ)):
    ∃ m M : ℝ,
      (∃ ζ : frontier U, f ζ = m) ∧
      (∀ ζ : frontier U, m ≤ f ζ) ∧
      (∃ ζ : frontier U, f ζ = M) ∧
      (∀ ζ : frontier U, f ζ ≤ M) ∧
      (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.upperPerronClass p U f ∧
      (∀ v : PParabolic.upperPerronClass p U f, ∀ z ∈ U, (m : EReal) ≤ v.1 z) ∧
      (∀ v : PParabolic.Space n × ℝ → EReal, v ∈ PParabolic.upperPerronClass p U f →
        ∀ w : PParabolic.Space n × ℝ → EReal, w ∈ PParabolic.upperPerronClass p U f →
          (fun z => min (v z) (w z)) ∈ PParabolic.upperPerronClass p U f ∧
          U ⊆ closure
            ({z | z ∈ U ∧ v z ≠ ⊤} ∪ {z | z ∈ U ∧ w z ≠ ⊤}) ∧
          (∀ a b : ℝ,
            (∀ z ∈ U, (a : EReal) ≤ v z) →
            (∀ z ∈ U, (b : EReal) ≤ w z) →
            ∀ z ∈ U, ((min a b : ℝ) : EReal) ≤ min (v z) (w z)) ∧
          LowerSemicontinuousOn (fun z => min (v z) (w z)) U ∧
          (∀ z ∈ U, min (v z) (w z) ≠ ⊥) ∧
          U ⊆ closure {z | z ∈ U ∧ min (v z) (w z) ≠ ⊤} ∧
          (∀ (a b : PParabolic.Space n) (s t : ℝ), (∀ i, a i < b i) → s < t →
            closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U →
            ∀ h : PParabolic.Space n × ℝ → ℝ,
              ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
              PParabolic.IsPParabolic p
                (PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
              (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
                (h z : EReal) ≤ min (v z) (w z)) →
              ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t,
                (h z : EReal) ≤ min (v z) (w z)) ∧
          (∀ ζ : frontier U,
            Filter.liminf (fun z : PParabolic.Space n × ℝ => min (v z) (w z))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal))) ∧
      (∀ v : PParabolic.Space n × ℝ → EReal, v ∈ PParabolic.upperPerronClass p U f →
        ∀ vs : List (PParabolic.Space n × ℝ → EReal),
          (∀ w ∈ vs, w ∈ PParabolic.upperPerronClass p U f) →
          vs.foldl (fun a b z => min (a z) (b z)) v ∈ PParabolic.upperPerronClass p U f ∧
          LowerSemicontinuousOn
            (vs.foldl (fun a b z => min (a z) (b z)) v) U ∧
          (∀ z ∈ U,
            vs.foldl (fun a b z => min (a z) (b z)) v z ≠ ⊥) ∧
          U ⊆ closure {z | z ∈ U ∧
            vs.foldl (fun a b z => min (a z) (b z)) v z ≠ ⊤} ∧
          (∀ (a b : PParabolic.Space n) (s t : ℝ), (∀ i, a i < b i) → s < t →
            closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U →
            ∀ h : PParabolic.Space n × ℝ → ℝ,
              ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
              PParabolic.IsPParabolic p
                (PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
              (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
                (h z : EReal) ≤
                  vs.foldl (fun a b z => min (a z) (b z)) v z) →
              ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t,
                (h z : EReal) ≤
                  vs.foldl (fun a b z => min (a z) (b z)) v z) ∧
          (∀ ζ : frontier U,
            Filter.liminf
              (fun z : PParabolic.Space n × ℝ =>
                vs.foldl (fun a b z => min (a z) (b z)) v z)
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal))) ∧
      (∀ v : PParabolic.Space n × ℝ → EReal, v ∈ PParabolic.upperPerronClass p U f →
        (fun z => min (v z) (M : EReal)) ∈ PParabolic.upperPerronClass p U f ∧
        ∀ z ∈ U,
          (m : EReal) ≤ min (v z) (M : EReal) ∧
          min (v z) (M : EReal) ≤ (M : EReal) ∧
          min (v z) (M : EReal) ≤ v z) ∧
      (∀ z ∈ U,
        (m : EReal) ≤ PParabolic.upperPerronEnvelope p U f z ∧
        PParabolic.upperPerronEnvelope p U f z ≤ (M : EReal) ∧
        PParabolic.upperPerronEnvelope p U f z ≠ ⊥ ∧
        PParabolic.upperPerronEnvelope p U f z ≠ ⊤) ∧
      (∀ z ∈ U,
        PParabolic.upperPerronEnvelope p U f z =
          ⨅ v : {v : PParabolic.upperPerronClass p U f //
            ∀ y ∈ U, (m : EReal) ≤ v.1 y ∧ v.1 y ≤ (M : EReal)}, v.1.1 z) := by
  classical
  have hFrontCompact : IsCompact (frontier U) := by
    rw [hU.frontier_eq]
    exact hUbdd.isCompact_closure.diff hU
  have hFrontNonempty := Wiener.PotentialTheory.bounded_open_frontier_nonempty U hU hUne hUbdd
  obtain ⟨ζ₀, hζ₀⟩ := hFrontNonempty
  let : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hFrontCompact
  let : Nonempty (frontier U) := ⟨⟨ζ₀, hζ₀⟩⟩
  obtain ⟨ζmin, _hζmin, hmin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨ζmax, _hζmax, hmax⟩ := isCompact_univ.exists_isMaxOn
    Set.univ_nonempty f.continuous.continuousOn
  let m : ℝ := f ζmin
  let M : ℝ := f ζmax
  have hmle (ζ : frontier U) : m ≤ f ζ := hmin (Set.mem_univ ζ)
  have hfle (ζ : frontier U) : f ζ ≤ M := hmax (Set.mem_univ ζ)
  obtain ⟨mComp, hCompAttains, hCompLowerBoundary,
      _hCompConstantLower, hCompMemberLower⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_competitor_lower_bound_source
      _hn p U hUne hU hUbdd f
  obtain ⟨ζComp, hζComp⟩ := hCompAttains
  have hmLeComp : m ≤ mComp := by
    have h := hmle ζComp
    rw [hζComp] at h
    exact h
  have hCompLeM : mComp ≤ m := by
    change mComp ≤ f ζmin
    exact hCompLowerBoundary ζmin
  have hCompEq : mComp = m := le_antisymm hCompLeM hmLeComp
  have hmM : m ≤ M := by
    exact (hmle ⟨ζ₀, hζ₀⟩).trans (hfle ⟨ζ₀, hζ₀⟩)
  have hLower (v : PParabolic.upperPerronClass p U f) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (m : EReal) ≤ v.1 z := by
    have h := hCompMemberLower v.1 v.2 z hz
    rw [hCompEq] at h
    exact h
  have hMclass : (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.upperPerronClass p U f := by
    change PParabolic.IsSuperparabolic p U (fun _ => (M : EReal)) ∧
      (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ (M : EReal)) ∧
      ∀ ζ : frontier U,
        Filter.liminf (fun _ : PParabolic.Space n × ℝ => (M : EReal))
          (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)
    refine ⟨PParabolic.IsSuperparabolic.const p U hU M,
      ⟨M, fun _ _ => le_rfl⟩, ?_⟩
    intro ζ
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [Filter.liminf_const]
    exact EReal.coe_le_coe_iff.mpr (hfle ζ)
  have hminClass := Wiener.PotentialTheory.upperPerron_minimum_member p U f
  have hfoldClass := Wiener.PotentialTheory.upperPerron_fold_minimum_member p U f
  have hcap (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.upperPerronClass p U f) :
      (fun z => min (v z) (M : EReal)) ∈ PParabolic.upperPerronClass p U f ∧
      ∀ z ∈ U, (m : EReal) ≤ min (v z) (M : EReal) ∧
        min (v z) (M : EReal) ≤ (M : EReal) ∧ min (v z) (M : EReal) ≤ v z := by
    refine ⟨hminClass v (fun _ => (M : EReal)) hv hMclass, ?_⟩
    intro z hz
    exact ⟨le_min (hLower ⟨v, hv⟩ z hz) (EReal.coe_le_coe_iff.mpr hmM),
      min_le_right _ _, min_le_left _ _⟩
  have hEnvBound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (m : EReal) ≤ PParabolic.upperPerronEnvelope p U f z ∧
        PParabolic.upperPerronEnvelope p U f z ≤ (M : EReal) := by
    constructor
    · change (m : EReal) ≤ ⨅ v : PParabolic.upperPerronClass p U f, v.1 z
      exact le_iInf (fun v => hLower v z hz)
    · change (⨅ v : PParabolic.upperPerronClass p U f, v.1 z) ≤ (M : EReal)
      exact iInf_le (fun v : PParabolic.upperPerronClass p U f => v.1 z) ⟨_, hMclass⟩
  refine ⟨m, M, ⟨ζmin, rfl⟩, hmle, ⟨ζmax, rfl⟩, hfle, hMclass,
    hLower, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw
    have hmem := hminClass v w hv hw
    have hexpl := Wiener.PotentialTheory.upperPerron_member_explicit_properties p U f _ hmem
    have hvSuper : PParabolic.IsSuperparabolic p U v := hv.1
    have hfiniteV : U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} := hvSuper.2.2.1
    refine ⟨hmem, hfiniteV.trans (closure_mono Set.subset_union_left), ?_,
      hexpl.1, hexpl.2.1, hexpl.2.2.1,
      hexpl.2.2.2.1, hexpl.2.2.2.2⟩
    intro a b hav hbw z hz
    exact le_min
      ((EReal.coe_le_coe_iff.mpr (min_le_left a b)).trans (hav z hz))
      ((EReal.coe_le_coe_iff.mpr (min_le_right a b)).trans (hbw z hz))
  · intro v hv vs hvs
    have hmem := hfoldClass v vs hv hvs
    have hexpl := Wiener.PotentialTheory.upperPerron_member_explicit_properties p U f _ hmem
    exact ⟨hmem, hexpl.1, hexpl.2.1, hexpl.2.2.1,
      hexpl.2.2.2.1, hexpl.2.2.2.2⟩
  · intro v hv
    exact hcap v hv
  · intro z hz
    exact ⟨(hEnvBound z hz).1, (hEnvBound z hz).2,
      ne_of_gt ((EReal.bot_lt_coe m).trans_le (hEnvBound z hz).1),
      ne_of_lt ((hEnvBound z hz).2.trans_lt (EReal.coe_lt_top M))⟩
  · intro z hz
    change (⨅ v : PParabolic.upperPerronClass p U f, v.1 z) = _
    apply le_antisymm
    · apply le_iInf
      intro v
      exact iInf_le (fun w : PParabolic.upperPerronClass p U f => w.1 z) v.1
    · apply le_iInf
      intro v
      have hc := hcap v.1 v.2
      let wb : {w : PParabolic.upperPerronClass p U f //
          ∀ y ∈ U, (m : EReal) ≤ w.1 y ∧ w.1 y ≤ (M : EReal)} :=
        ⟨⟨fun y => min (v.1 y) (M : EReal), hc.1⟩,
          fun y hy => ⟨(hc.2 y hy).1, (hc.2 y hy).2.1⟩⟩
      calc
        (⨅ w : {w : PParabolic.upperPerronClass p U f //
            ∀ y ∈ U, (m : EReal) ≤ w.1 y ∧ w.1 y ≤ (M : EReal)}, w.1.1 z)
            ≤ wb.1.1 z := iInf_le _ wb
        _ = min (v.1 z) (M : EReal) := rfl
        _ ≤ v.1 z := (hc.2 z hz).2.2

end Wiener.PotentialTheory
end

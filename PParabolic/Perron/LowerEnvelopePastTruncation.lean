/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.PerronOrder
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.ConstantFutureExtension
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison

private theorem lowerPerron_truncate_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ) (m M : ℝ)
    (hmf : ∀ ζ : frontier U, m ≤ f ζ)
    (hfM : ∀ ζ : frontier U, f ζ ≤ M) (hmM : m ≤ M)
    (V : PParabolic.Space n × ℝ → EReal) (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f) :
    (∀ z ∈ U, V z ≤ (M : EReal)) ∧
      (fun z => max (V z) (m : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f ∧
      (∀ z ∈ U, V z ≤ max (V z) (m : EReal) ∧
        (m : EReal) ≤ max (V z) (m : EReal) ∧
        max (V z) (m : EReal) ≤ (M : EReal)) := by
  classical
  have hVclass := hV
  change PParabolic.IsSubparabolic p U V ∧
      (∃ c : ℝ, ∀ z ∈ U, V z ≤ (c : EReal)) ∧
      ∀ ζ : frontier U,
        Filter.limsup V (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal) at hV
  rcases hV with ⟨hVsub, ⟨cV, hVupper⟩, hVboundary⟩
  have hMclass : (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈
      PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f := by
    change PParabolic.IsSuperparabolic p U (fun _ => (M : EReal)) ∧
      (∃ c : ℝ, ∀ z ∈ U, (c : EReal) ≤ (M : EReal)) ∧
      ∀ ζ : frontier U,
        Filter.liminf (fun _ : PParabolic.Space n × ℝ => (M : EReal))
          (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)
    refine ⟨PParabolic.IsSuperparabolic.const p U hU M, ⟨M, fun _ _ => le_rfl⟩, ?_⟩
    intro ζ
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [Filter.liminf_const]
    exact EReal.coe_le_coe_iff.mpr (hfM ζ)
  have hVleM : ∀ z ∈ U, V z ≤ (M : EReal) :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_suffComparison_use_source hn p hp U hU hUbdd f V
      (fun _ => (M : EReal)) hVclass hMclass
  have hVneg : PParabolic.IsSuperparabolic p U (fun z => -V z) := hVsub
  have hconstNeg : PParabolic.IsSuperparabolic p U (fun _ => (-m : EReal)) :=
    PParabolic.IsSuperparabolic.const p U hU (-m)
  have hmin := (PParabolic.Supersolutions.Internal.Comparison.minimum_sign_and_constants p U hU).1
    (fun z => -V z) (fun _ => (-m : EReal)) hVneg hconstNeg
  have hmaxSub : PParabolic.IsSubparabolic p U (fun z => max (V z) (m : EReal)) := by
    change PParabolic.IsSuperparabolic p U (fun z => -(max (V z) (m : EReal)))
    have hnegEq : (fun z => -(max (V z) (m : EReal))) =
        (fun z => min (-V z) (-m : EReal)) := by
      funext z
      rcases le_total (V z) (m : EReal) with h | h
      · rw [max_eq_right h, min_eq_right (EReal.neg_le_neg_iff.mpr h)]
      · rw [max_eq_left h, min_eq_left (EReal.neg_le_neg_iff.mpr h)]
    rw [hnegEq]
    exact hmin
  have htruncatedBoundary : ∀ ζ : frontier U,
      Filter.limsup (fun z => max (V z) (m : EReal))
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal) := by
    intro ζ
    apply (Filter.limsup_le_iff).2
    intro b hfb
    have hVevent := (Filter.limsup_le_iff).1 (hVboundary ζ) b hfb
    have hm_lt : (m : EReal) < b :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (hmf ζ)) hfb
    filter_upwards [hVevent] with z hz
    exact max_lt hz hm_lt
  have htruncatedClass :
      (fun z => max (V z) (m : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f := by
    change PParabolic.IsSubparabolic p U (fun z => max (V z) (m : EReal)) ∧
      (∃ c : ℝ, ∀ z ∈ U, max (V z) (m : EReal) ≤ (c : EReal)) ∧
      ∀ ζ : frontier U,
        Filter.limsup (fun z => max (V z) (m : EReal))
          (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)
    refine ⟨hmaxSub, ⟨M, ?_⟩, htruncatedBoundary⟩
    intro z hz
    exact max_le (hVleM z hz) (EReal.coe_le_coe_iff.mpr hmM)
  refine ⟨hVleM, htruncatedClass, ?_⟩
  intro z hz
  exact ⟨le_max_left _ _, le_max_right _ _,
    max_le (hVleM z hz) (EReal.coe_le_coe_iff.mpr hmM)⟩

private theorem lowerPerronEnvelope_eq_bounded_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (f : ContinuousMap (frontier U) ℝ) (m M : ℝ)
    (hmf : ∀ ζ : frontier U, m ≤ f ζ)
    (hfM : ∀ ζ : frontier U, f ζ ≤ M) (hmM : m ≤ M)
    :
    ∀ z ∈ U, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z =
      ⨆ V : {v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f //
          ∀ y ∈ U, (m : EReal) ≤ v.1 y ∧ v.1 y ≤ (M : EReal)}, V.1.1 z := by
  intro z hz
  change (⨆ V : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f, V.1 z) = _
  apply le_antisymm
  · apply iSup_le
    intro V
    obtain ⟨hVleM, hVclass, hbounds⟩ :=
      lowerPerron_truncate_source hn p hp U hU hUbdd f m M hmf hfM hmM
        V.1 V.2
    let Vmax : PParabolic.Space n × ℝ → EReal := fun y => max (V.1 y) (m : EReal)
    have hVmaxBound : ∀ y ∈ U,
        (m : EReal) ≤ Vmax y ∧ Vmax y ≤ (M : EReal) := by
      intro y hy
      exact ⟨(hbounds y hy).2.1, (hbounds y hy).2.2⟩
    let VmaxBounded : {v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f //
        ∀ y ∈ U, (m : EReal) ≤ v.1 y ∧ v.1 y ≤ (M : EReal)} :=
      ⟨⟨Vmax, hVclass⟩, hVmaxBound⟩
    exact (hbounds z hz).1.trans
      (le_iSup_of_le VmaxBounded
        (show Vmax z ≤ VmaxBounded.1.1 z from le_of_eq rfl))
  · apply iSup_le
    intro V
    exact le_iSup_of_le V.1 (le_rfl : V.1.1 z ≤ V.1.1 z)

theorem _root_.PParabolic.Perron.Internal.PotentialTheory.lowerPerron_past_truncation_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ)
    (g : ContinuousMap (closure Θ) ℝ) :
    ∃ m M : ℝ,
      (∃ zmin : closure Θ, g zmin = m ∧ ∀ z : closure Θ, m ≤ g z) ∧
      (∃ zmax : closure Θ, g zmax = M ∧ ∀ z : closure Θ, g z ≤ M) ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ
          ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
            g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              (fun ζ => frontier_subset_closure ζ.property))⟩ →
        (∀ z ∈ Θ, V z ≤ (M : EReal) ∧
          V z ≤ max (V z) (m : EReal) ∧
          (m : EReal) ≤ max (V z) (m : EReal) ∧
          max (V z) (m : EReal) ≤ (M : EReal)) ∧
        (fun z => max (V z) (m : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ
          ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
            g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              (fun ζ => frontier_subset_closure ζ.property))⟩) ∧
      (∀ V, V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p
          (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
          ⟨fun ζ => g ⟨ζ.1, (closure_mono inter_subset_left)
              (frontier_subset_closure ζ.property)⟩,
            g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              (fun ζ => (closure_mono inter_subset_left)
                (frontier_subset_closure ζ.property)))⟩ →
        (∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,
          V z ≤ (M : EReal) ∧
          V z ≤ max (V z) (m : EReal) ∧
          (m : EReal) ≤ max (V z) (m : EReal) ∧
          max (V z) (m : EReal) ≤ (M : EReal)) ∧
        (fun z => max (V z) (m : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p
          (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
          ⟨fun ζ => g ⟨ζ.1, (closure_mono inter_subset_left)
              (frontier_subset_closure ζ.property)⟩,
            g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              (fun ζ => (closure_mono inter_subset_left)
                (frontier_subset_closure ζ.property)))⟩) ∧
      (∀ z ∈ Θ,
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ
          ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
            g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              (fun ζ => frontier_subset_closure ζ.property))⟩ z =
        ⨆ V : {v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ
            ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
              g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
                (fun ζ => frontier_subset_closure ζ.property))⟩ //
          ∀ y ∈ Θ, (m : EReal) ≤ v.1 y ∧ v.1 y ≤ (M : EReal)}, V.1.1 z) ∧
      (∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
          ⟨fun ζ => g ⟨ζ.1, (closure_mono inter_subset_left)
              (frontier_subset_closure ζ.property)⟩,
            g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              (fun ζ => (closure_mono inter_subset_left)
                (frontier_subset_closure ζ.property)))⟩ z =
        ⨆ V : {v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
            ⟨fun ζ => g ⟨ζ.1, (closure_mono inter_subset_left)
                (frontier_subset_closure ζ.property)⟩,
              g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
                (fun ζ => (closure_mono inter_subset_left)
                  (frontier_subset_closure ζ.property)))⟩ //
          ∀ y ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,
            (m : EReal) ≤ v.1 y ∧ v.1 y ≤ (M : EReal)}, V.1.1 z) := by
  classical
  let K : Set (PParabolic.Space n × ℝ) := closure Θ
  have hKcompact : IsCompact K := hΘbdd.isCompact_closure
  have hKne : K.Nonempty := by
    obtain ⟨z, hz⟩ := hΘne
    exact ⟨z, subset_closure hz⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  obtain ⟨zK, hzK⟩ := hKne
  let : Nonempty K := ⟨⟨zK, hzK⟩⟩
  obtain ⟨zmin, hzmin, hmin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty g.continuous.continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := isCompact_univ.exists_isMaxOn
    Set.univ_nonempty g.continuous.continuousOn
  let m : ℝ := g zmin
  let M : ℝ := g zmax
  have hm (z : K) : m ≤ g z := hmin (Set.mem_univ z)
  have hM (z : K) : g z ≤ M := hmax (Set.mem_univ z)
  have hmM : m ≤ M := hm zmax
  let Θminus : Set (PParabolic.Space n × ℝ) := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  have hΘminus : IsOpen Θminus := by
    change IsOpen (Θ ∩ {z : PParabolic.Space n × ℝ | z.2 < 0})
    exact hΘ.inter (isOpen_Iio.preimage continuous_snd)
  have hΘminusBdd : Bornology.IsBounded Θminus := hΘbdd.subset inter_subset_left
  have hpastClosure : closure Θminus ⊆ closure Θ := closure_mono inter_subset_left
  have hmTheta (ζ : frontier Θ) : m ≤
      (⟨fun η => g ⟨η.1, frontier_subset_closure η.property⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun η => frontier_subset_closure η.property))⟩ : ContinuousMap (frontier Θ) ℝ) ζ := by
    change m ≤ g ⟨ζ.1, frontier_subset_closure ζ.property⟩
    exact hm ⟨ζ.1, frontier_subset_closure ζ.property⟩
  have hMTheta (ζ : frontier Θ) :
      (⟨fun η => g ⟨η.1, frontier_subset_closure η.property⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun η => frontier_subset_closure η.property))⟩ : ContinuousMap (frontier Θ) ℝ) ζ ≤ M := by
    change g ⟨ζ.1, frontier_subset_closure ζ.property⟩ ≤ M
    exact hM ⟨ζ.1, frontier_subset_closure ζ.property⟩
  have hmPast (ζ : frontier Θminus) : m ≤
      (⟨fun η => g ⟨η.1, hpastClosure (frontier_subset_closure η.property)⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun η => hpastClosure (frontier_subset_closure η.property)))⟩ :
        ContinuousMap (frontier Θminus) ℝ) ζ := by
    change m ≤ g ⟨ζ.1, hpastClosure (frontier_subset_closure ζ.property)⟩
    exact hm ⟨ζ.1, hpastClosure (frontier_subset_closure ζ.property)⟩
  have hMPast (ζ : frontier Θminus) :
      (⟨fun η => g ⟨η.1, hpastClosure (frontier_subset_closure η.property)⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun η => hpastClosure (frontier_subset_closure η.property)))⟩ :
        ContinuousMap (frontier Θminus) ℝ) ζ ≤ M := by
    change g ⟨ζ.1, hpastClosure (frontier_subset_closure ζ.property)⟩ ≤ M
    exact hM ⟨ζ.1, hpastClosure (frontier_subset_closure ζ.property)⟩
  let fTheta : ContinuousMap (frontier Θ) ℝ :=
    ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
      g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (fun ζ => frontier_subset_closure ζ.property))⟩
  let fPast : ContinuousMap (frontier Θminus) ℝ :=
    ⟨fun ζ => g ⟨ζ.1, hpastClosure (frontier_subset_closure ζ.property)⟩,
      g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
        (fun ζ => hpastClosure (frontier_subset_closure ζ.property)))⟩
  refine ⟨m, M, ⟨zmin, rfl, hm⟩, ⟨zmax, rfl, hM⟩, ?_, ?_, ?_, ?_⟩
  · intro V hV
    have htr := Wiener.PotentialTheory.lowerPerron_truncate_source hn p hp Θ hΘ hΘbdd
      ⟨fun ζ => g ⟨ζ.1, frontier_subset_closure ζ.property⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => frontier_subset_closure ζ.property))⟩ m M hmTheta hMTheta hmM V hV
    rcases htr with ⟨hVleM, hclass, hbounds⟩
    exact ⟨fun z hz => ⟨hVleM z hz, hbounds z hz⟩, hclass⟩
  · intro V hV
    have htr := Wiener.PotentialTheory.lowerPerron_truncate_source hn p hp Θminus hΘminus hΘminusBdd
      ⟨fun ζ => g ⟨ζ.1, hpastClosure (frontier_subset_closure ζ.property)⟩,
        g.continuous.comp (Continuous.subtype_mk continuous_subtype_val
          (fun ζ => hpastClosure (frontier_subset_closure ζ.property)))⟩
      m M hmPast hMPast hmM V hV
    rcases htr with ⟨hVleM, hclass, hbounds⟩
    exact ⟨fun z hz => ⟨hVleM z hz, hbounds z hz⟩, hclass⟩
  · intro z hz
    exact Wiener.PotentialTheory.lowerPerronEnvelope_eq_bounded_source hn p hp Θ hΘ hΘbdd fTheta
      m M hmTheta hMTheta hmM z hz
  · intro z hz
    exact Wiener.PotentialTheory.lowerPerronEnvelope_eq_bounded_source hn p hp Θminus hΘminus
      hΘminusBdd fPast m M hmPast hMPast hmM z hz

end Wiener.PotentialTheory

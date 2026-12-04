/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.CanonicalRepresentativeIdentification
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.DirichletComparison
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
private theorem canonical_discrepancy_compact {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (h : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    let K := (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (h z:EReal)-w z}
    IsCompact K ∧ K ⊆ D ×ˢ Ioi a := by
  let C := closure D ×ˢ Icc a b
  let d : PParabolic.Space n × ℝ → EReal := fun z => (h z:EReal)-w z
  have hC : IsCompact C := hb.isCompact_closure.prod isCompact_Icc
  have hn : UpperSemicontinuousOn (fun z => -w z) C :=
    (continuous_neg : Continuous (fun x : EReal => -x)).comp_lowerSemicontinuousOn_antitone
      hw EReal.neg_strictAnti.antitone
  have hd : UpperSemicontinuousOn d C := by
    exact (continuous_coe_real_ereal.comp_continuousOn hh).upperSemicontinuousOn.add' hn
      (fun z _ => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _)))
  have hclosed : IsClosed (C ∩ {z | (δ:EReal) ≤ d z}) := by
    apply isClosed_of_closure_subset
    intro z hz
    have hzC : z ∈ C := closure_minimal inter_subset_left hC.isClosed hz
    have hfreq : ∃ᶠ y in 𝓝[C] z, (δ:EReal) ≤ d y := by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.mp hz).mono fun y hy => ⟨hy.2,hy.1⟩
    exact ⟨hzC,(le_limsup_of_frequently_le' hfreq).trans
      (upperSemicontinuousWithinAt_iff_limsup_le.mp (hd z hzC))⟩
  refine ⟨hC.of_isClosed_subset hclosed inter_subset_left,?_⟩
  rintro z ⟨hz,hhigh⟩
  have hnot : z ∉ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) := by
    intro hm
    have hpos : (0:EReal) < (δ:EReal) := by exact_mod_cast hδ
    exact not_lt_of_ge (hbd z hm) (EReal.sub_pos.mp (hpos.trans_le hhigh))
  have ht : a < z.2 := by
    apply lt_of_le_of_ne hz.2.1
    intro he
    exact hnot (Or.inl ⟨hz.1,he.symm⟩)
  have hx : z.1 ∈ D := by
    by_contra hx
    exact hnot (Or.inr ⟨by rw [ho.frontier_eq]; exact ⟨hz.1,hx⟩,hz.2⟩)
  exact ⟨hx,ht⟩

private theorem canonical_discrepancy_bottom_gap {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (h : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z:EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, a < s ∧ s < b ∧
      ∀ z ∈ closure D ×ˢ Icc a s, (h z:EReal)-w z < (δ:EReal) := by
  obtain ⟨hK,hKD⟩ := canonical_discrepancy_compact D ho hb a b h w hh hw hbd δ hδ
  let K := (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (h z:EReal)-w z}
  by_cases hne : K.Nonempty
  · have hT : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hTne : (Prod.snd '' K).Nonempty := hne.image Prod.snd
    have hmin : a < sInf (Prod.snd '' K) := by
      obtain ⟨y,hy,he⟩ := hT.sInf_mem hTne
      rw [← he]
      exact (hKD hy).2
    let s := (a+min b (sInf (Prod.snd '' K)))/2
    have has : a < s := by dsimp only [s]; linarith only [lt_min hab hmin]
    have hsb : s < b := by
      have hm := min_le_left b (sInf (Prod.snd '' K))
      dsimp only [s]
      linarith only [hm,hab]
    refine ⟨s,has,hsb,?_⟩
    intro y hy
    by_contra hn
    have hyK : y ∈ K := ⟨⟨hy.1,hy.2.1,hy.2.2.trans hsb.le⟩,le_of_not_gt hn⟩
    have hm := csInf_le hT.bddBelow (mem_image_of_mem Prod.snd hyK)
    have hsmin := min_le_right b (sInf (Prod.snd '' K))
    dsimp only [s] at hy
    linarith only [hm,hy.2.2,hsmin,hmin]
  · refine ⟨(a+b)/2,by linarith only [hab],by linarith only [hab],?_⟩
    intro y hy
    by_contra hn
    exact hne ⟨y,⟨⟨hy.1,hy.2.1,hy.2.2.trans (by linarith only [hab])⟩,le_of_not_gt hn⟩⟩

private theorem canonical_discrepancy_cutoff {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (h : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z:EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ z ∈ closure D ×ˢ Icc a b, (δ:EReal) ≤ (h z:EReal)-w z →
        χ =ᶠ[𝓝 z.1] (fun _ => 1) := by
  obtain ⟨hK,hKD⟩ := canonical_discrepancy_compact D ho hb a b h w hh hw hbd δ hδ
  let K := (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (h z:EReal)-w z}
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) ho
    (by rintro x ⟨y,hy,rfl⟩; exact (hKD hy).1)
  exact ⟨χ,hχ,hcχ,hsχ,hχ01,fun y hy hhigh =>
    eventually_nhdsSet_iff_forall.1 hχone y.1 ⟨y,⟨hy,hhigh⟩,rfl⟩⟩

/-- The source discrepancy set has an interior compact projection, a smooth
cutoff equal to one near it, and a collar at the initial time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_discrepancy_cutoff {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (v : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hv : ContinuousOn v (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (v z : EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    let K := (closure D ×ˢ Icc a b) ∩ {z | (δ : EReal) ≤ (v z : EReal) - w z}
    IsCompact K ∧ K ⊆ D ×ˢ Ioi a ∧ IsCompact (Prod.fst '' K) ∧ Prod.fst '' K ⊆ D ∧
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ z ∈ K, χ =ᶠ[𝓝 z.1] (fun _ => 1)) ∧
      ∃ s : ℝ, a < s ∧ s < b ∧ ∀ z ∈ closure D ×ˢ Icc a s, z ∉ K := by
  obtain ⟨hK, hKD⟩ := Wiener.LocalEnergy.Weak.canonical_discrepancy_compact D ho hb a b v w hv hw hbd δ hδ
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hone⟩ := Wiener.LocalEnergy.Weak.canonical_discrepancy_cutoff D ho hb a b v w hv hw hbd δ hδ
  obtain ⟨s,has,hsb,hbottom⟩ := Wiener.LocalEnergy.Weak.canonical_discrepancy_bottom_gap D ho hb a b hab v w hv hw hbd δ hδ
  refine ⟨hK,hKD,hK.image continuous_fst,?_,χ,hχ,hcχ,hsχ,hχ01,?_,s,has,hsb,?_⟩
  · rintro x ⟨z,hz,rfl⟩
    exact (hKD hz).1
  · intro z hz
    exact hone z hz.1 hz.2
  · intro z hz hzK
    exact (not_le_of_gt (hbottom z hz)) hzK.2
end Wiener.LocalEnergy.Weak

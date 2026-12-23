/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Basic
public import PParabolic.Coefficient.WholeSpace.Exhaustion
import PParabolic.Coefficient.Foundations.Representatives

/-! Compact exhaustion and ambient reduction at a fixed earlier bottom. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Classical Topology

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (lowerRegularization lowerRegularization_mono_domain
  lowerRegularization_mono_on)
open Coefficient.Internal (ambientCompactBalayage wholeSpaceBalayage wholeSpaceCompactBalayage)

variable {n : ℕ}

/-- Restricting the reference of `def:reduction` decreases its regularized reduction. -/
private theorem regularized_reduction_le_of_open_subset (p : Exponent) (A : StructureOperator n)
    {U V : Set (Space n × ℝ)} (hU : IsOpen U) (hUV : U ⊆ V)
    (ψ : Space n × ℝ → ℝ) (z : Space n × ℝ) :
    lowerRegularization U (Internal.pointwiseReduction p A U ψ) z ≤
      lowerRegularization V (Internal.pointwiseReduction p A V ψ) z := by
  refine (lowerRegularization_mono_on U _ _ ?_ z).trans
    (lowerRegularization_mono_domain U V _ hUV z)
  intro y _
  apply le_iInf
  intro v
  have hv : v.val ∈ Internal.pointwiseMajorants p A U ψ :=
    ⟨v.property.1.restrict hU hUV, fun x hx => v.property.2 x (hUV hx)⟩
  exact iInf_le (fun w : Internal.pointwiseMajorants p A U ψ => w.val y) ⟨v.val, hv⟩

/-- The centered-ball exhaustion at the fixed earlier bottom is bounded by the ambient
compact reduction. -/
theorem wholeSpaceCompactBalayage_le_ambientCompactBalayage (p : Exponent) (A : StructureOperator n)
    (b : ℝ) (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKb : K ⊆ {y | b < y.2})
    (a : ℝ) (ha : 0 < a) (z : {y : Space n × ℝ // b < y.2}) :
    wholeSpaceCompactBalayage p A b K hK hKb a ha z ≤ ambientCompactBalayage p A K a z.val := by
  unfold wholeSpaceCompactBalayage wholeSpaceBalayage
  refine iSup_le fun R => ?_
  exact regularized_reduction_le_of_open_subset p A
    (isOpen_continuation _ b) (subset_univ _) _ z.val

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (lowerRegularization comparisonBox comparisonBoundary)
open Equation.Internal.Comparison (comparisonBox_closure spatialBox_closure_isCompact spatialBox_isOpen)

variable {n : ℕ}

/-- A box test dominated by a function with zero prehistory also has zero
positive part on the closed portion of the box before the earlier bottom. -/
private theorem box_test_nonpos_before
    {p : Exponent} {A : StructureOperator n} {lo hi : Space n} {s t b : ℝ}
    (hzero : IsSuperparabolic p A univ (fun _ => 0))
    (hbox : ∀ i, lo i < hi i) (hst : s < t) (hsb : s ≤ b)
    {q : Space n × ℝ → ℝ} (hq : ContinuousOn q (closure (comparisonBox lo hi s t)))
    (hpar : Coefficient.IsParabolic p A (comparisonBox lo hi s t) q)
    (hbd : ∀ x ∈ comparisonBoundary lo hi s t, x.2 ≤ b → q x ≤ 0) :
    ∀ x ∈ closure (comparisonBox lo hi s t), x.2 ≤ b → q x ≤ 0 := by
  intro x hx hxb
  by_cases h : s < b
  · let T := min b t
    have hsT : s < T := lt_min h hst
    have hsub : comparisonBox lo hi s T ⊆ comparisonBox lo hi s t :=
      fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans_le (min_le_right b t)⟩
    have hcont := hq.mono (closure_mono hsub)
    have hcmp := hzero.2.2.2 lo hi s T hbox hsT (subset_univ _) q hcont
      ⟨hpar.1.mono hsub, hpar.2.restrict ((spatialBox_isOpen lo hi).prod isOpen_Ioo) hsub⟩
      (fun y hy => by
        change (q y : EReal) ≤ 0
        rcases hy with hy | hy
        · exact_mod_cast hbd y (Or.inl hy) ((mem_singleton_iff.mp hy.2).trans_le hsb)
        · exact_mod_cast hbd y (Or.inr ⟨hy.1, hy.2.1, hy.2.2.trans (min_le_right b t)⟩)
            (hy.2.2.trans (min_le_left b t)))
    have hxT : x ∈ closure (comparisonBox lo hi s T) := by
      rw [comparisonBox_closure lo hi hst] at hx
      rw [comparisonBox_closure lo hi hsT]
      exact ⟨hx.1, hx.2.1, le_min hxb hx.2.2⟩
    exact (closure_minimal (s := comparisonBox lo hi s T)
      (t := closure (comparisonBox lo hi s T) ∩ q ⁻¹' Iic 0)
      (fun y hy => ⟨subset_closure hy, by
        change q y ≤ 0
        have h : (q y : EReal) ≤ 0 := hcmp y hy
        exact_mod_cast h⟩)
      (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic) hxT).2
  · rw [comparisonBox_closure lo hi hst] at hx
    have hxs : x.2 = s := hx.2.1.antisymm' (hxb.trans (le_of_not_gt h))
    exact hbd x (Or.inl ⟨hx.1, hxs⟩) hxb

/-- Extending a nonnegative ray competitor by zero preserves same-field
comparison across the actual bottom of the ray. -/
theorem isSuperparabolic_zero_extend_past
    {p : Exponent} {A : StructureOperator n} {D : Set (Space n)} {I : Set ℝ}
    (hzero : IsSuperparabolic p A univ (fun _ => 0)) (b : ℝ)
    {v : Space n × ℝ → EReal} (hv : IsSuperparabolic p A (D ×ˢ (I ∩ Ioi b)) v)
    (hv0 : ∀ y ∈ D ×ˢ (I ∩ Ioi b), 0 ≤ v y) :
    IsSuperparabolic p A (D ×ˢ I)
      (fun y => if b < y.2 then v y else 0) := by
  let w (y : Space n × ℝ) : EReal := if b < y.2 then v y else 0
  change IsSuperparabolic p A (D ×ˢ I) w
  have hw0 (y : Space n × ℝ) (hy : y ∈ D ×ˢ I) : 0 ≤ w y := by
    by_cases h : b < y.2
    · simpa only [w, if_pos h] using hv0 y ⟨hy.1, hy.2, h⟩
    · simp only [w, if_neg h, le_rfl]
  refine ⟨?_, fun y hy => (bot_lt_iff_ne_bot.mp (EReal.bot_lt_zero.trans_le (hw0 y hy))), ?_, ?_⟩
  · intro y hy r hr
    by_cases h : b < y.2
    · have he : ∀ᶠ x in 𝓝 y, b < x.2 :=
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds h)
      have hh := hv.1 y ⟨hy.1, hy.2, h⟩ r (by simpa only [w, if_pos h] using hr)
      rw [show (D ×ˢ (I ∩ Ioi b) : Set (Space n × ℝ)) = (D ×ˢ I) ∩ {x | b < x.2} by
        ext x
        simp only [mem_prod, mem_inter_iff, mem_ofPred_eq, mem_Ioi, and_assoc]] at hh
      rw [inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds he)] at hh
      filter_upwards [hh, mem_nhdsWithin_of_mem_nhds he] with x hx hxb
      simpa only [w, if_pos hxb] using hx
    · have hr' : r < 0 := by simpa only [w, if_neg h] using hr
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hr'.trans_le (hw0 x hx)
  · intro y hy
    by_cases h : b < y.2
    · refine closure_mono ?_ (hv.2.2.1 ⟨hy.1, hy.2, h⟩)
      rintro x ⟨hx, hfin⟩
      exact ⟨⟨hx.1, hx.2.1⟩, by
        simpa only [w, if_pos (show b < x.2 from hx.2.2)] using hfin⟩
    · exact subset_closure ⟨hy, by rw [show w y = 0 from if_neg h]; exact EReal.zero_ne_top⟩
  · intro lo hi s t hbox hst hU q hq hpar hbd y hy
    by_cases hbs : b < s
    · have hU' : closure (comparisonBox lo hi s t) ⊆ D ×ˢ (I ∩ Ioi b) := by
        intro x hx
        have hxU := hU hx
        rw [comparisonBox_closure lo hi hst] at hx
        exact ⟨hxU.1, hxU.2, hbs.trans_le hx.2.1⟩
      have hside (x : Space n × ℝ) (hx : x ∈ comparisonBoundary lo hi s t) : b < x.2 := by
        rcases hx with hx | hx
        · exact (mem_singleton_iff.mp hx.2).symm ▸ hbs
        · exact hbs.trans_le hx.2.1
      simpa only [w, if_pos (hbs.trans hy.2.1)] using
        hv.2.2.2 lo hi s t hbox hst hU' q hq hpar
          (fun x hx => by simpa only [w, if_pos (hside x hx)] using hbd x hx) y hy
    · have hpast := box_test_nonpos_before hzero hbox hst (le_of_not_gt hbs) hq hpar
        (fun x hx hxpast => by
          have h := hbd x hx
          rw [show w x = 0 from if_neg (not_lt.mpr hxpast)] at h
          exact_mod_cast h)
      by_cases hby : b < y.2
      · rw [show w y = v y from if_pos hby]
        by_contra! hbad
        obtain ⟨r, hr, hqyr⟩ := EReal.exists_between_coe_real hbad
        have hδ : 0 < q y - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqyr)
        let B := closure (comparisonBox lo hi s t)
        let L := B ∩ q ⁻¹' Ici (q y - r)
        have hL : IsCompact L := by
          have hB : IsCompact B := by
            dsimp only [B]
            rw [comparisonBox_closure lo hi hst]
            exact (spatialBox_closure_isCompact lo hi).prod isCompact_Icc
          exact hB.of_isClosed_subset
            (hq.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
        have hbL (x : Space n × ℝ) (hx : x ∈ L) : b < x.2 :=
          lt_of_not_ge fun hxb => (hδ.trans_le hx.2).not_ge (hpast x hx.1 hxb)
        have hchoose : ∃ c : ℝ, b < c ∧ c < y.2 ∧ ∀ x ∈ L, c < x.2 := by
          by_cases hLn : L.Nonempty
          · obtain ⟨x, hx, hmin⟩ := hL.exists_isMinOn hLn continuous_snd.continuousOn
            obtain ⟨c, hbc, hc⟩ := exists_between (lt_min hby (hbL x hx))
            exact ⟨c, hbc, hc.trans_le (min_le_left _ _),
              fun u hu => (hc.trans_le (min_le_right _ _)).trans_le (hmin hu)⟩
          · obtain ⟨c, hbc, hcy⟩ := exists_between hby
            exact ⟨c, hbc, hcy, fun u hu => (hLn ⟨u, hu⟩).elim⟩
        obtain ⟨c, hbc, hcy, hcL⟩ := hchoose
        have hsc := (le_of_not_gt hbs).trans_lt hbc
        have hct := hcy.trans hy.2.2
        have hsub : comparisonBox lo hi c t ⊆ comparisonBox lo hi s t :=
          fun x hx => ⟨hx.1, hsc.trans hx.2.1, hx.2.2⟩
        have hcl := closure_mono hsub
        have hD : closure (comparisonBox lo hi c t) ⊆ D ×ˢ (I ∩ Ioi b) := by
          intro x hx
          have hxU := hU (hcl hx)
          rw [comparisonBox_closure lo hi hct] at hx
          exact ⟨hxU.1, hxU.2, hbc.trans_le hx.2.1⟩
        let q' (x : Space n × ℝ) : ℝ := q x - (q y - r)
        have hq' : ContinuousOn q' (closure (comparisonBox lo hi c t)) :=
          (hq.mono hcl).sub continuousOn_const
        have hpar' : Coefficient.IsParabolic p A (comparisonBox lo hi c t) q' := by
          refine ⟨hq'.mono subset_closure, ?_⟩
          have hOpen : IsOpen (comparisonBox lo hi c t) :=
            (spatialBox_isOpen lo hi).prod isOpen_Ioo
          simpa only [q', sub_eq_add_neg] using
            (hpar.2.restrict hOpen hsub).add_const (-(q y - r))
        have hbd' (x : Space n × ℝ) (hx : x ∈ comparisonBoundary lo hi c t) :
            (q' x : EReal) ≤ v x := by
          rcases hx with hx | hx
          · have hxc := mem_singleton_iff.mp hx.2
            have hxcl : x ∈ closure (comparisonBox lo hi c t) := by
              rw [comparisonBox_closure lo hi hct]
              exact ⟨hx.1, hxc.ge, hxc.le.trans hct.le⟩
            have hxL : x ∉ L := fun hxL => (hcL x hxL).ne hxc.symm
            have hxlt : q x < q y - r :=
              lt_of_not_ge fun h => hxL ⟨hcl hxcl, h⟩
            exact (show (q' x : EReal) ≤ 0 by exact_mod_cast (sub_nonpos.mpr hxlt.le)).trans
              (hv0 x (hD hxcl))
          · have hx' : x ∈ comparisonBoundary lo hi s t :=
              Or.inr ⟨hx.1, hsc.le.trans hx.2.1, hx.2.2⟩
            have hxb := hbc.trans_le hx.2.1
            have hle : (q' x : EReal) ≤ (q x : EReal) :=
              EReal.coe_le_coe_iff.mpr (sub_le_self _ hδ.le)
            exact hle.trans (by simpa only [w, if_pos hxb] using hbd x hx')
        have hcmp := hv.2.2.2 lo hi c t hbox hct hD q' hq' hpar' hbd' y ⟨hy.1, hcy, hy.2.2⟩
        have hqr : q' y = r := by dsimp [q']; ring
        rw [hqr] at hcmp
        exact hr.not_ge hcmp
      · rw [show w y = 0 from if_neg hby]
        exact_mod_cast hpast y (subset_closure hy) (le_of_not_gt hby)

/-- Extend a bounded supersolution from a finite horizon by raising it to its
constant cap. The lower regularization supplies the terminal-slice value. -/
theorem superparabolic_extend_at_top
    {p : Exponent} {A : StructureOperator n} {a T : ℝ} (ha : 0 ≤ a)
    (hconst : IsSuperparabolic p A univ (fun _ => (a : EReal)))
    {v : Space n × ℝ → EReal} (hv : IsSuperparabolic p A {y | y.2 < T} v)
    (hv0 : ∀ y, y.2 < T → 0 ≤ v y) (hva : ∀ y, y.2 < T → v y ≤ a) :
    ∃ w : Space n × ℝ → EReal, IsSuperparabolic p A univ w ∧
      (∀ y, 0 ≤ w y) ∧ EqOn w v {y | y.2 < T} := by
  let U : Set (Space n × ℝ) := {y | y.2 < T}
  have hU : IsOpen U := isOpen_Iio.preimage continuous_snd
  let f (y : Space n × ℝ) : EReal := if y ∈ U then v y else (a : EReal)
  let w := lowerRegularization univ f
  have hw := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope univ isOpen_univ f
  have haE : (0 : EReal) ≤ a := by exact_mod_cast ha
  have hf0 (y : Space n × ℝ) : 0 ≤ f y := by
    by_cases h : y ∈ U
    · simpa only [f, if_pos h] using hv0 y h
    · simpa only [f, if_neg h] using haE
  have hfa (y : Space n × ℝ) : f y ≤ a := by
    by_cases h : y ∈ U
    · simpa only [f, if_pos h] using hva y h
    · simp only [f, if_neg h, le_rfl]
  have hw0 (y : Space n × ℝ) : 0 ≤ w y :=
    hw.2.2 _ lowerSemicontinuousOn_const (fun x _ => hf0 x) y (mem_univ _)
  have heq : EqOn w v U := by
    intro y hy
    refine le_antisymm ((hw.2.1 y (mem_univ _)).trans_eq (if_pos hy)) ?_
    change v y ≤ lowerRegularization univ f y
    rw [Analysis.Internal.Comparison.lowerRegularization_eq_of_open_subset hU (subset_univ _) f hy]
    exact (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU f).2.2
      v hv.1 (fun x hx => (show f x = v x from if_pos hx).ge) y hy
  refine ⟨w, ⟨hw.1, fun y _ => (EReal.bot_lt_zero.trans_le (hw0 y)).ne', ?_, ?_⟩, hw0, heq⟩
  · intro y hy
    exact subset_closure ⟨hy, ((hw.2.1 y hy).trans_lt ((hfa y).trans_lt (EReal.coe_lt_top a))).ne⟩
  · intro lo hi s t hbox hst _ q hq hpar hbd z hz
    have hcap := hconst.2.2.2 lo hi s t hbox hst (subset_univ _) q hq hpar
      (fun x hx => (hbd x hx).trans ((hw.2.1 x (mem_univ _)).trans (hfa x)))
    have hqf (x : Space n × ℝ) (hx : x ∈ comparisonBox lo hi s t) : (q x : EReal) ≤ f x := by
      by_cases hxT : x ∈ U
      · obtain ⟨t', hxt', ht'⟩ := exists_between (lt_min (show x.2 < T from hxT) hx.2.2)
        have hst' := hx.2.1.trans hxt'
        have ht'T := ht'.trans_le (min_le_left _ _)
        have ht't := ht'.trans_le (min_le_right _ _)
        have hsub : comparisonBox lo hi s t' ⊆ comparisonBox lo hi s t :=
          fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans ht't⟩
        have hclU : closure (comparisonBox lo hi s t') ⊆ U := by
          rw [comparisonBox_closure lo hi hst']
          exact fun y hy => hy.2.2.trans_lt ht'T
        have hopen : IsOpen (comparisonBox lo hi s t') :=
          (spatialBox_isOpen lo hi).prod isOpen_Ioo
        rw [show f x = v x from if_pos hxT]
        refine hv.2.2.2 lo hi s t' hbox hst' hclU q (hq.mono (closure_mono hsub))
          ⟨hpar.1.mono hsub, hpar.2.restrict hopen hsub⟩ ?_ x ⟨hx.1, hx.2.1, hxt'⟩
        intro y hy
        have hbd' : y ∈ comparisonBoundary lo hi s t := by
          rcases hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr ⟨hy.1, hy.2.1, hy.2.2.trans ht't.le⟩
        have hy' : y ∈ U := by
          rcases hy with hy | hy
          · exact (mem_singleton_iff.mp hy.2).trans_lt (hst'.trans ht'T)
          · exact hy.2.2.trans_lt ht'T
        exact (hbd y hbd').trans_eq (heq hy')
      · simpa only [f, if_neg hxT] using hcap x hx
    have hopen : IsOpen (comparisonBox lo hi s t) := (spatialBox_isOpen lo hi).prod isOpen_Ioo
    change (q z : EReal) ≤ lowerRegularization univ f z
    rw [Analysis.Internal.Comparison.lowerRegularization_eq_of_open_subset hopen (subset_univ _) f hz]
    exact (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
      (comparisonBox lo hi s t) hopen f).2.2 _
      ((continuous_coe_real_ereal.comp_continuousOn (hq.mono subset_closure)).lowerSemicontinuousOn)
      hqf z hz

end PParabolic.Coefficient.Internal

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
import PParabolic.Regularity.Singular.Lower.CanonicalBounds
import PParabolic.Supersolutions.LocalRestriction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- The literal canonical lower limit is cylinder-cofinal and lower semicontinuous. -/
private theorem canonical_lower_cofinal_and_lsc {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) :
    (∀ z : U, PParabolic.essLiminf U u z =
      ⨆ r : {r : ℝ // 0 < r ∧
        IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) ∧
        closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ U},
        essInf (fun y => (u y : EReal))
          (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r.val))) ∧
    LowerSemicontinuous (PParabolic.essLiminf U u) := by
  refine ⟨?_, ?_⟩
  · intro z
    unfold PParabolic.essLiminf
    apply le_antisymm
    · refine iSup_le fun s => iSup_le fun hs => ?_
      obtain ⟨D, a, b, hD, hDc, hab, hDU, hzV⟩ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder _hU z
      let V := PParabolic.spaceTimeCylinder D a b
      have hVopen : IsOpen V := hD.prod isOpen_Ioo
      have hzVmem : V ∈ 𝓝 z.val := hVopen.mem_nhds hzV
      have hW : s ∩ V ∈ 𝓝 z.val := inter_mem hs hzVmem
      have hQevent := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val (s ∩ V) hW
      obtain ⟨r, hrpair⟩ := (hQevent.and self_mem_nhdsWithin).exists
      have hr : 0 < r := by simpa using hrpair.2
      let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
      have hQs : Q ⊆ s := fun y hy => (hrpair.1 hy).1
      have hQV : Q ⊆ V := fun y hy => (hrpair.1 hy).2
      have hclV : closure V = closure D ×ˢ Icc a b := by
        simp only [V, PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
      have hK : IsCompact (closure V) := by
        rw [hclV]
        exact hDc.prod isCompact_Icc
      have hVU : closure V ⊆ U := by
        rw [hclV]
        exact hDU
      have hQclV : closure Q ⊆ closure V := closure_mono hQV
      have hQcompact : IsCompact (closure Q) :=
        hK.of_isClosed_subset isClosed_closure hQclV
      have hQU : closure Q ⊆ U := hQclV.trans hVU
      have hQopen : IsOpen Q := by
        change IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)
        rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val r hr]
        exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
      have hQmeasure : (volume.restrict U).restrict Q = volume.restrict Q := by
        rw [Measure.restrict_restrict]
        · congr 1
          ext y
          simp only [mem_inter_iff]
          constructor
          · rintro ⟨hy, _⟩
            exact hy
          · intro hy
            exact ⟨hy, hQU (subset_closure hy)⟩
        · exact hQopen.measurableSet
      have hQac : volume.restrict Q ≪ (volume.restrict U).restrict s := by
        rw [← hQmeasure]
        exact (Measure.restrict_mono hQs le_rfl).absolutelyContinuous
      apply le_trans (essInf_antitone_measure hQac)
      exact le_iSup_of_le ⟨r, hr, hQcompact, hQU⟩ le_rfl
    · refine iSup_le fun ρ => ?_
      rcases ρ with ⟨r, hr, hQcompact, hQU⟩
      let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
      have hQopen : IsOpen Q := by
        change IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)
        rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val r hr]
        exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
      have hzQ : z.val ∈ Q := by
        change (∀ i, |z.val.1 i-z.val.1 i| < r) ∧
          |z.val.2-z.val.2| < r^p.val
        constructor
        · intro i
          simpa using hr
        · simpa using (Real.rpow_pos_of_pos hr p.val)
      have hQmem : Q ∈ 𝓝 z.val := hQopen.mem_nhds hzQ
      have hQmeasure : (volume.restrict U).restrict Q = volume.restrict Q := by
        rw [Measure.restrict_restrict]
        · congr 1
          ext y
          simp only [mem_inter_iff]
          constructor
          · rintro ⟨hy, _⟩
            exact hy
          · intro hy
            exact ⟨hy, hQU (subset_closure hy)⟩
        · exact hQopen.measurableSet
      rw [← hQmeasure]
      exact le_iSup_of_le Q (le_iSup_of_le hQmem le_rfl)
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    change IsOpen {z : U | a < PParabolic.essLiminf U u z}
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change a < PParabolic.essLiminf U u z at hz
    unfold PParabolic.essLiminf at hz
    obtain ⟨s, hlt⟩ := (lt_iSup_iff).mp hz
    obtain ⟨hs, hlt⟩ := (lt_iSup_iff).mp hlt
    obtain ⟨O, hOs, hOopen, hzO⟩ := mem_nhds_iff.mp hs
    let O' : Set U := (Subtype.val : U → PParabolic.Space n × ℝ) ⁻¹' O
    have hOsubtype : IsOpen O' := hOopen.preimage continuous_subtype_val
    have hzO' : z ∈ O' := hzO
    have hOnhds : O' ∈ 𝓝 z := hOsubtype.mem_nhds hzO'
    refine Filter.mem_of_superset hOnhds ?_
    intro y hy
    have hyO : y.val ∈ O := hy
    have hOmem : O ∈ 𝓝 y.val := hOopen.mem_nhds hyO
    have hOac : (volume.restrict U).restrict O ≪ (volume.restrict U).restrict s :=
      (Measure.restrict_mono hOs le_rfl).absolutelyContinuous
    have hessle :
        essInf (fun x => (u x : EReal)) ((volume.restrict U).restrict s) ≤
          essInf (fun x => (u x : EReal)) ((volume.restrict U).restrict O) :=
      essInf_antitone_measure hOac
    have hle : essInf (fun x => (u x : EReal)) ((volume.restrict U).restrict O) ≤
        PParabolic.essLiminf U u y := by
      unfold PParabolic.essLiminf
      exact le_iSup_of_le O (le_iSup_of_le hOmem le_rfl)
    exact hlt.trans_le (hessle.trans hle)

/-- Local a.e. real bounds make the literal lower representative finite. -/
private theorem canonical_lower_finite_of_locally_bounded {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (z : U) (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hzO : z.val ∈ O)
    (hOU : O ⊆ U) (m M : ℝ)
    (hb : ∀ᵐ y ∂volume.restrict O, m ≤ u y ∧ u y ≤ M) :
    (m : EReal) ≤ PParabolic.essLiminf U u z ∧
      PParabolic.essLiminf U u z ≤ (M : EReal) ∧
      PParabolic.essLiminf U u z ≠ ⊥ ∧
      PParabolic.essLiminf U u z ≠ ⊤ := by
  have he := (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U O hO hOU u
    z.val hzO z.property).1
  have hlo := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae O u ⟨z.val, hzO⟩ m (hb.mono fun _ h => h.1)
  have hhi := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_le_of_ae O hO u ⟨z.val, hzO⟩ M (hb.mono fun _ h => h.2)
  rw [he] at hlo hhi
  exact ⟨hlo,hhi,ne_of_gt ((EReal.bot_lt_coe m).trans_le hlo),
    ne_top_of_le_ne_top (EReal.coe_ne_top M) hhi⟩

/-- Local a.e. bounds also give lower semicontinuity of the real coercion. -/
private theorem canonical_lower_real_lsc_of_locally_bounded {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z : U, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧ O ⊆ U ∧
      ∃ m M : ℝ, ∀ᵐ y ∂volume.restrict O, m ≤ u y ∧ u y ≤ M) :
    LowerSemicontinuous (fun z : U => (PParabolic.essLiminf U u z).toReal) := by
  have hfinite (z : U) : PParabolic.essLiminf U u z ≠ ⊥ ∧
      PParabolic.essLiminf U u z ≠ ⊤ := by
    obtain ⟨O,hO,hz,hOU,m,M,hb⟩ := hloc z
    exact (canonical_lower_finite_of_locally_bounded U u z O hO hz hOU m M hb).2.2
  have hlsc := (canonical_lower_cofinal_and_lsc p U hU u).2
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hlsc ⊢
  intro b
  have he : (fun z : U => (PParabolic.essLiminf U u z).toReal) ⁻¹' Ioi b =
      (PParabolic.essLiminf U u) ⁻¹' Ioi (b : EReal) := by
    ext z
    change b < (PParabolic.essLiminf U u z).toReal ↔
      (b : EReal) < PParabolic.essLiminf U u z
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hfinite z).2 (hfinite z).1]
  rw [he]
  exact hlsc (b : EReal)

/-- Real and extended-real essential infima agree under signed a.e. bounds. -/
private theorem coe_essInf_eq_of_signed_ae_bounds {α : Type} [MeasurableSpace α]
    (ν : Measure α) (hν : ν ≠ 0) (v : α → ℝ) (m M : ℝ)
    (hb : ∀ᵐ y ∂ν, m ≤ v y ∧ v y ≤ M) :
    ((essInf v ν : ℝ) : EReal) = essInf (fun y => (v y : EReal)) ν := by
  let : NeZero ν := ⟨hν⟩
  have hlo : IsBoundedUnder (· ≥ ·) (ae ν) v :=
    isBoundedUnder_of_eventually_ge (hb.mono fun _ h => h.1)
  have hhi : IsBoundedUnder (· ≤ ·) (ae ν) v :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2)
  have hreal := ae_essInf_le (μ := ν) (f := v) hlo
  have helo : (m : EReal) ≤ essInf (fun y => (v y : EReal)) ν :=
    le_essInf_of_ae_le _ (hb.mono fun _ h => EReal.coe_le_coe_iff.mpr h.1)
  have hehi : essInf (fun y => (v y : EReal)) ν ≤ (M : EReal) := by
    have h := essInf_mono_ae (μ := ν) (f := fun y => (v y : EReal))
      (g := fun _ => (M : EReal)) (hb.mono fun _ h => EReal.coe_le_coe_iff.mpr h.2)
    exact h.trans_eq (essInf_const (M : EReal) hν)
  have hefin : ((essInf (fun y => (v y : EReal)) ν).toReal : EReal) =
      essInf (fun y => (v y : EReal)) ν :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) hehi)
      (ne_of_gt ((EReal.bot_lt_coe m).trans_le helo))
  apply le_antisymm
  · exact le_essInf_of_ae_le _ (hreal.mono fun _ h => EReal.coe_le_coe_iff.mpr h)
  · have hext : ∀ᵐ y ∂ν, essInf (fun y => (v y : EReal)) ν ≤ (v y : EReal) := ae_essInf_le
    have hext' : ∀ᵐ y ∂ν, (essInf (fun y => (v y : EReal)) ν).toReal ≤ v y := by
      filter_upwards [hext] with y hy
      rw [← hefin] at hy
      exact EReal.coe_le_coe_iff.mp hy
    have h := le_essInf_of_ae_le _ hext' hhi.isCoboundedUnder_ge
    exact hefin.symm.trans_le (EReal.coe_le_coe_iff.mpr h)

/-- Real suprema commute with coercion for a nonempty bounded family. -/
theorem _root_.PParabolic.Supersolutions.Internal.LocalEnergy.Weak.coe_sSup_range_eq_iSup {ι : Type} [Nonempty ι] (f : ι → ℝ)
    (M : ℝ) (hM : ∀ i, f i ≤ M) :
    ((sSup (Set.range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  let S : EReal := ⨆ i, (f i : EReal)
  have hSupper : S ≤ (M : EReal) := iSup_le fun i => EReal.coe_le_coe_iff.mpr (hM i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hSlower : (f i₀ : EReal) ≤ S := le_iSup (fun i => (f i : EReal)) i₀
  have hSfin : ((S.toReal : ℝ) : EReal) = S :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) hSupper)
      (ne_of_gt ((EReal.bot_lt_coe (f i₀)).trans_le hSlower))
  have hbdd : BddAbove (Set.range f) := ⟨M, by rintro _ ⟨i,rfl⟩; exact hM i⟩
  change ((sSup (Set.range f) : ℝ) : EReal) = S
  apply le_antisymm
  · rw [← hSfin]
    apply EReal.coe_le_coe_iff.mpr
    apply csSup_le (s := Set.range f) ⟨f i₀, ⟨i₀,rfl⟩⟩
    rintro _ ⟨i,rfl⟩
    apply EReal.coe_le_coe_iff.mp
    rw [hSfin]
    exact le_iSup (fun i => (f i : EReal)) i
  · apply iSup_le
    intro i
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨i,rfl⟩)

/-- A source point has one compactly contained parabolic cylinder carrying its local a.e. bound. -/
theorem _root_.PParabolic.Supersolutions.Internal.LocalEnergy.Weak.exists_centered_radius_with_local_bound {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (z : U) (hloc : ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧ O ⊆ U ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u y| ≤ M) :
    ∃ R M : ℝ, 0 < R ∧
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)) ∧
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U ∧
      0 ≤ M ∧ ∀ᵐ y ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R),
        |u y| ≤ M := by
  rcases hloc with ⟨O,hO,hzO,hOU,M,hM⟩
  obtain ⟨D,a,b,hD,hDc,hab,hDU,hzP⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU z
  let P := PParabolic.spaceTimeCylinder D a b
  have hPopen : IsOpen P := hD.prod isOpen_Ioo
  have hPO : P ∩ O ∈ 𝓝 z.val := inter_mem (hPopen.mem_nhds hzP) (hO.mem_nhds hzO)
  have hsmall := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val (P ∩ O) hPO
  obtain ⟨R,hRpair⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hR : 0 < R := by simpa using hRpair.2
  let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R
  have hQP : Q ⊆ P := fun y hy => (hRpair.1 hy).1
  have hQO : Q ⊆ O := fun y hy => (hRpair.1 hy).2
  have hclP : closure P = closure D ×ˢ Icc a b := by
    simp only [P,PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  have hKP : IsCompact (closure P) := by
    rw [hclP]
    exact hDc.prod isCompact_Icc
  have hclQ : closure Q ⊆ closure P := closure_mono hQP
  have hPU : closure P ⊆ U := by rw [hclP]; exact hDU
  have hclU : closure Q ⊆ U := hclQ.trans hPU
  have hKQ : IsCompact (closure Q) := hKP.of_isClosed_subset isClosed_closure hclQ
  have hQopen : IsOpen Q := by
    change IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val R hR]
    exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
  have hMQ := (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set volume hQO)).ae_le hM
  refine ⟨R, max M 0, hR, hKQ, hclU, le_max_right _ _, ?_⟩
  filter_upwards [hMQ] with y hy
  exact le_trans hy (le_max_left _ _)

/-- The single-radius real and EReal supremum formulae for actual locally bounded data. -/
theorem _root_.PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_lower_source_suprema {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z : U, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧ O ⊆ U ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u y| ≤ M) :
    (∀ z : U, PParabolic.essLiminf U u z =
      ⨆ r : {r : ℝ // 0 < r ∧
        IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) ∧
        closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ U},
        essInf (fun y => (u y : EReal))
          (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r.val))) ∧
    (∀ z : U, PParabolic.essLiminf U u z ≠ ⊥ ∧
      PParabolic.essLiminf U u z ≠ ⊤) ∧
    (∀ z : U, PParabolic.essLiminf U u z =
      ⨆ s : Set (PParabolic.Space n × ℝ), ⨆ _hs : s ∈ 𝓝 z.val,
        essInf (fun y => (u y : EReal)) ((volume.restrict U).restrict s)) ∧
    (∀ z : U, ∀ R : ℝ, 0 < R →
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)) →
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), |u y| ≤ M) →
      (PParabolic.essLiminf U u z).toReal =
        sSup (Set.range fun r : {r : ℝ // 0 < r ∧ r ≤ R} =>
          essInf u (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r.val)))) ∧
    LowerSemicontinuous (fun z : U => (PParabolic.essLiminf U u z).toReal) := by
  have hfirst := (Wiener.LocalEnergy.Weak.canonical_lower_cofinal_and_lsc p U hU u).1
  have hrealLsc := Wiener.LocalEnergy.Weak.canonical_lower_real_lsc_of_locally_bounded p U hU u (by
    intro z
    obtain ⟨O,hO,hz,hOU,M,hM⟩ := hloc z
    exact ⟨O,hO,hz,hOU,-M,M, hM.mono fun y hy => abs_le.mp hy⟩)
  have hfinite : ∀ z : U, PParabolic.essLiminf U u z ≠ ⊥ ∧
      PParabolic.essLiminf U u z ≠ ⊤ := by
    intro z
    obtain ⟨O,hO,hz,hOU,M,hM⟩ := hloc z
    exact (Wiener.LocalEnergy.Weak.canonical_lower_finite_of_locally_bounded U u z O hO hz hOU
      (-M) M (hM.mono fun _ hy => abs_le.mp hy)).2.2
  refine ⟨hfirst, hfinite, ?_, ?_, hrealLsc⟩
  · intro z
    rfl
  · intro z R hR hK hRU hbound
    obtain ⟨M,hbound⟩ := hbound
    let Q := fun r : ℝ => PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
    let I := {r : ℝ // 0 < r ∧ r ≤ R}
    let F : I → ℝ := fun r => essInf u (volume.restrict (Q r.val))
    have hsub (r : I) : Q r.val ⊆ Q R := by
      intro y hy
      refine ⟨fun i => (hy.1 i).trans_le r.2.2, ?_⟩
      exact hy.2.trans_le (Real.rpow_le_rpow r.2.1.le r.2.2 p.pos.le)
    have hboundR : ∀ᵐ y ∂volume.restrict (Q R), -M ≤ u y ∧ u y ≤ M := by
      filter_upwards [hbound] with y hy
      exact ⟨(abs_le.mp hy).1,(abs_le.mp hy).2⟩
    have hsmall (r : I) : ∀ᵐ y ∂volume.restrict (Q r.val), -M ≤ u y ∧ u y ≤ M := by
      exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume (hsub r))).ae_le hboundR
    have hQopen (r : ℝ) (hr : 0 < r) : IsOpen (Q r) := by
      change IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)
      rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val r hr]
      exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
    have hzQ (r : ℝ) (hr : 0 < r) : z.val ∈ Q r := by
      change (∀ i, |z.val.1 i-z.val.1 i| < r) ∧ |z.val.2-z.val.2| < r^p.val
      constructor
      · intro i
        simpa using hr
      · simpa using (Real.rpow_pos_of_pos hr p.val)
    have hmass (r : I) : volume.restrict (Q r.val) ≠ 0 := by
      have hp := Measure.measure_pos_of_mem_nhds (volume : Measure (PParabolic.Space n × ℝ))
        ((hQopen r.val r.2.1).mem_nhds (hzQ r.val r.2.1))
      intro hzero
      have hzero' := congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ Set.univ) hzero
      rw [Measure.restrict_apply_univ] at hzero'
      exact hp.ne' hzero'
    have hFbounds (r : I) : -M ≤ F r ∧ F r ≤ M := by
      have heq := Wiener.LocalEnergy.Weak.coe_essInf_eq_of_signed_ae_bounds
        (volume.restrict (Q r.val)) (hmass r) u (-M) M (hsmall r)
      have hlowE : (-M : EReal) ≤ essInf (fun y => (u y : EReal))
          (volume.restrict (Q r.val)) :=
        le_essInf_of_ae_le _ ((hsmall r).mono fun _ hy => EReal.coe_le_coe_iff.mpr hy.1)
      have hhighE : essInf (fun y => (u y : EReal))
          (volume.restrict (Q r.val)) ≤ (M : EReal) := by
        have h := essInf_mono_ae (μ := volume.restrict (Q r.val))
          (f := fun y => (u y : EReal)) (g := fun _ => (M : EReal))
          ((hsmall r).mono fun _ hy => EReal.coe_le_coe_iff.mpr hy.2)
        exact h.trans_eq (essInf_const (M : EReal) (hmass r))
      have hlow' : -M ≤ essInf u (volume.restrict (Q r.val)) := by
        apply EReal.coe_le_coe_iff.mp
        rw [heq]
        exact hlowE
      have hhigh' : essInf u (volume.restrict (Q r.val)) ≤ M := by
        apply EReal.coe_le_coe_iff.mp
        rw [heq]
        exact hhighE
      simpa [F] using ⟨hlow',hhigh'⟩
    have hindex : Nonempty I := ⟨⟨R,hR,le_rfl⟩⟩
    have htop : ∀ r, F r ≤ M := fun r => (hFbounds r).2
    have hcofinal : PParabolic.essLiminf U u z = ⨆ r : I, (F r : EReal) := by
      apply le_antisymm
      · rw [hfirst z]
        apply iSup_le
        rintro ⟨r,hr,hQrK,hQrU⟩
        let q : I := ⟨min r R, lt_min hr hR, min_le_right r R⟩
        have hqle : q.val ≤ r := min_le_left r R
        have hQsubset : Q q.val ⊆ Q r := by
          intro y hy
          refine ⟨fun i => (hy.1 i).trans_le hqle, ?_⟩
          exact hy.2.trans_le (Real.rpow_le_rpow q.2.1.le hqle p.pos.le)
        have hac : volume.restrict (Q q.val) ≪ volume.restrict (Q r) :=
          (Measure.restrict_mono_set volume hQsubset).absolutelyContinuous
        calc
          essInf (fun y => (u y : EReal)) (volume.restrict (Q r)) ≤
              essInf (fun y => (u y : EReal)) (volume.restrict (Q q.val)) :=
            essInf_antitone_measure hac
          _ = (F q : EReal) := (Wiener.LocalEnergy.Weak.coe_essInf_eq_of_signed_ae_bounds
            (volume.restrict (Q q.val)) (hmass q) u (-M) M (hsmall q)).symm
          _ ≤ ⨆ j : I, (F j : EReal) := le_iSup (fun j : I => (F j : EReal)) q
      · apply iSup_le
        intro r
        rw [hfirst z]
        apply le_iSup_of_le ⟨r.val,r.2.1,
          hK.of_isClosed_subset isClosed_closure (closure_mono (hsub r)),
          (closure_mono (hsub r)).trans hRU⟩
        simpa [F, Q] using (Wiener.LocalEnergy.Weak.coe_essInf_eq_of_signed_ae_bounds (volume.restrict (Q r.val))
          (hmass r) u (-M) M (hsmall r)).le
    have hERealEq : PParabolic.essLiminf U u z = ⨆ r : I, (F r : EReal) := hcofinal
    have hsupCoerce : ((sSup (Set.range F) : ℝ) : EReal) = ⨆ r : I, (F r : EReal) :=
      PParabolic.Supersolutions.Internal.LocalEnergy.Weak.coe_sSup_range_eq_iSup F M htop
    have hcanonicalCoerce : PParabolic.essLiminf U u z =
      ((sSup (Set.range F) : ℝ) : EReal) := hERealEq.trans hsupCoerce.symm
    have hfinite := (Wiener.LocalEnergy.Weak.canonical_lower_finite_of_locally_bounded U u z (Q R)
      (hQopen R hR) (hzQ R hR) (fun y hy => hRU (subset_closure hy)) (-M) M hboundR)
    rcases hfinite with ⟨_,_,hbot,htop⟩
    rw [hcanonicalCoerce]
    exact EReal.toReal_coe _

end Wiener.LocalEnergy.Weak

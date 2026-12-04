/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.Supersolutions.Majorants
import PParabolic.Analysis.EssentialLowerLimit
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

/-! Weak-to-superparabolic comparison through the source's upper truncation. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem capped_canonical_extension_initial_properties {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hlower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y) :
    ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : U, v z.val = PParabolic.essLiminf U u z) ∧
      LowerSemicontinuousOn v U ∧ (∀ z ∈ U, v z ≠ ⊥) ∧
      U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
      (∀ᵐ z ∂volume.restrict U, v z = (u z : EReal)) := by
  classical
  let v : PParabolic.Space n × ℝ → EReal := Function.extend (Subtype.val : U → PParabolic.Space n × ℝ)
    (PParabolic.essLiminf U u) (fun _ => 0)
  have he (z : U) : v z.val = PParabolic.essLiminf U u z :=
    Subtype.val_injective.extend_apply _ _ z
  obtain ⟨_hi,hLeb,_hFormula,hLsc⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.canonical_representative_initial_paragraph hn p U hU u hu hlower
  obtain ⟨G,hRaw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  have hae : ∀ᵐ z ∂volume.restrict U, v z = (u z : EReal) := by
    filter_upwards [hLeb,ae_restrict_mem hU.measurableSet] with z hz hzU
    rw [he ⟨z,hzU⟩]
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_identification_at_parabolicLebesguePoint
      hn p U hU u G hRaw hlower ⟨z,hzU⟩ hz
  refine ⟨v,he,?_,?_,?_,hae⟩
  · apply lowerSemicontinuous_restrict_iff.mp
    have hf : (fun z : U => v z.val) = PParabolic.essLiminf U u := funext he
    change LowerSemicontinuous (fun z : U => v z.val)
    rw [hf]
    exact hLsc
  · intro z hz
    obtain ⟨V,hV,m,hm⟩ := hlower z hz
    have hlow := PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds U u ⟨z,hz⟩ m V hV hm
    rw [← he ⟨z,hz⟩] at hlow
    exact ne_of_gt ((EReal.bot_lt_coe m).trans_le hlow)
  · intro z hz
    apply mem_closure_iff.mpr
    intro V hV hzV
    have hpos : 0 < volume (V ∩ U) :=
      Measure.measure_pos_of_mem_nhds volume ((hV.inter hU).mem_nhds ⟨hzV,hz⟩)
    have hne : volume.restrict (V ∩ U) ≠ (0 : Measure (PParabolic.Space n × ℝ)) := by
      intro hm
      have hzero := congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ univ) hm
      simp only [Measure.restrict_apply_univ] at hzero
      change volume (V ∩ U) = 0 at hzero
      exact hpos.ne' hzero
    let : NeZero (volume.restrict (V ∩ U)) := ⟨hne⟩
    have hId : ∀ᵐ y ∂volume.restrict (V ∩ U), v y = (u y:EReal) :=
      hae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
    obtain ⟨y,hy,hyId⟩ :=
      ((ae_restrict_mem (hV.inter hU).measurableSet).and hId).exists
    exact ⟨y,hy.1,hy.2,by rw [hyId]; exact EReal.coe_ne_top _⟩

/-- The source-box truncation step: choose the actual maximum of h on the
closed box, truncate u at that level, and prove the weak, representative, and
almost-everywhere sandwich clauses on the original box. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_capped_box_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hlower : ∀ z ∈ U, ∃ W : Set (PParabolic.Space n × ℝ), W ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict W, m ≤ u y)
    (lo hi : PParabolic.Space n) (s t : ℝ) (hlohi : ∀ i, lo i < hi i) (hst : s < t)
    (hQU : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)))
    (hh : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) h)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, ∀ hz : z ∈ U,
      (h z : EReal) ≤ PParabolic.essLiminf U u ⟨z,hz⟩) :
    ∃ k : ℝ, (∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t), h z ≤ k) ∧
      (∃ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t), h z = k) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
        (fun y => min (u y) k) ∧
      (∀ z : PParabolic.Analysis.Comparison.comparisonBox lo hi s t,
        PParabolic.essLiminf (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)
          (fun y => min (u y) k) z =
        min (PParabolic.essLiminf U u
          ⟨z.val,hQU (subset_closure z.property)⟩) (k : EReal)) ∧
      ∀ᵐ z ∂volume.restrict (PParabolic.Analysis.Comparison.comparisonBox lo hi s t),
        h z ≤ min (u z) k ∧ min (u z) k ≤ u z := by
  classical
  let Q := PParabolic.Analysis.Comparison.comparisonBox lo hi s t
  let D := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hDopen : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hCeq : closure Q = closure D ×ˢ Icc s t := by
    simpa [Q,D] using PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst
  have hCcompact : IsCompact (closure Q) := by
    rw [hCeq]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  let xmid : PParabolic.Space n := fun i => (lo i + hi i) / 2
  let tmid : ℝ := (s+t)/2
  have hxmid : xmid ∈ D := by
    intro i
    dsimp [xmid]
    constructor <;> linarith [hlohi i]
  have htmid : tmid ∈ Ioo s t := by
    constructor <;> dsimp [tmid] <;> linarith
  have hQpoint : (xmid,tmid) ∈ Q := by
    change xmid ∈ D ∧ tmid ∈ Ioo s t
    exact ⟨hxmid,htmid⟩
  have hCne : (closure Q).Nonempty := ⟨(xmid,tmid),subset_closure hQpoint⟩
  obtain ⟨V,hV,hCV,hVU,hVc⟩ :=
    exists_open_between_and_isCompact_closure hCcompact hU hQU
  have hVsub : V ⊆ U := subset_closure.trans hVU
  have hQsubV : Q ⊆ V := subset_closure.trans hCV
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  obtain ⟨hLsc,_,hident⟩ :=
    PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_representative_source hn p U hU u hu hlower
  let uStar : PParabolic.Space n × ℝ → EReal := Function.extend (Subtype.val : U → PParabolic.Space n × ℝ)
    (PParabolic.essLiminf U u) (fun _ => 0)
  have huStarEq (z : U) : uStar z.val = PParabolic.essLiminf U u z :=
    Subtype.val_injective.extend_apply _ _ z
  have huStarLsc : LowerSemicontinuousOn uStar U := by
    apply lowerSemicontinuous_restrict_iff.mp
    have hf : (fun z : U => uStar z.val) = PParabolic.essLiminf U u :=
      funext huStarEq
    change LowerSemicontinuous (fun z : U => uStar z.val)
    rw [hf]
    exact hLsc
  have huStarAE : ∀ᵐ y ∂volume.restrict U, uStar y = (u y:EReal) := by
    filter_upwards [hident,ae_restrict_mem hU.measurableSet] with y hy hyU
    rw [huStarEq ⟨y,hyU⟩]
    exact hy hyU
  have hVne : (closure V).Nonempty := by
    refine ⟨(xmid,tmid),subset_closure (hCV (subset_closure hQpoint))⟩
  obtain ⟨zmin,hzmin,hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hVne hVc (huStarLsc.mono hVU)
  obtain ⟨W,hW,m0,hm0⟩ := hlower zmin (hVU hzmin)
  have hstarLower : (m0:EReal) ≤ uStar zmin := by
    rw [huStarEq ⟨zmin,hVU hzmin⟩]
    exact PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds U u
      ⟨zmin,hVU hzmin⟩ m0 W hW hm0
  have hstarNotBot : uStar zmin ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe m0).trans_le hstarLower)
  obtain ⟨m,_,hmStar⟩ := EReal.exists_between_coe_real
    (bot_lt_iff_ne_bot.mpr hstarNotBot)
  have huniformLower : ∀ y ∈ closure V, (m:EReal) < uStar y := by
    intro y hy
    exact hmStar.trans_le (hmin hy)
  have huStarAEV : ∀ᵐ y ∂volume.restrict V, uStar y = (u y:EReal) :=
    huStarAE.filter_mono (ae_mono (Measure.restrict_mono hVsub le_rfl))
  have hVlower : ∀ᵐ y ∂volume.restrict V, m ≤ u y := by
    filter_upwards [huStarAEV,ae_restrict_mem hV.measurableSet] with y hyEq hyV
    have hylt := huniformLower y (subset_closure hyV)
    rw [hyEq] at hylt
    exact (EReal.coe_lt_coe_iff.mp hylt).le
  obtain ⟨zmax,hzmax,hmax⟩ := hCcompact.exists_isMaxOn hCne hc
  let k := h zmax
  have hkmax : ∀ z ∈ closure Q, h z ≤ k := fun z hz => hmax hz
  have hkattained : ∃ z ∈ closure Q, h z = k := ⟨zmax,hzmax,rfl⟩
  let v : PParabolic.Space n × ℝ → ℝ := fun y => min (u y) k
  have hBnonneg : 0 ≤ max |m| |k| := le_trans (abs_nonneg m) (le_max_left _ _)
  have hVbound : ∀ᵐ y ∂volume.restrict V, |v y| ≤ max |m| |k| := by
    filter_upwards [hVlower] with y hy
    have hmB : -max |m| |k| ≤ m := by
      have h1 : -|m| ≤ m := neg_abs_le m
      have h2 : |m| ≤ max |m| |k| := le_max_left _ _
      linarith
    have hkB : -max |m| |k| ≤ k := by
      have h1 : -|k| ≤ k := neg_abs_le k
      have h2 : |k| ≤ max |m| |k| := le_max_right _ _
      linarith
    have hlow : -max |m| |k| ≤ min (u y) k := by
      apply le_min
      · exact hmB.trans hy
      · exact hkB
    have hhigh : min (u y) k ≤ max |m| |k| :=
      (min_le_right _ _).trans (le_abs_self k |>.trans (le_max_right _ _))
    exact abs_le.mpr ⟨hlow,hhigh⟩
  obtain ⟨G,hRaw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  obtain ⟨hRawTrunc,hRepU⟩ := PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weak_truncation p U hU u G hRaw k
  have hvU : PParabolic.IsWeakSupersolution p U v := by
    apply (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU v).mpr
    refine ⟨fun y => if u y < k then G y else 0, ?_⟩
    simpa [v] using hRawTrunc
  have hvV := PParabolic.IsWeakSupersolution.restrict_open
    p U V hU hV hVsub v hvU
  have hRepV (z : V) :
      PParabolic.essLiminf V v z =
        min (PParabolic.essLiminf U u
          ⟨z.val,hVU (subset_closure z.property)⟩)
          (k:EReal) := by
    calc
      _ = PParabolic.essLiminf U v
          ⟨z.val,hVU (subset_closure z.property)⟩ :=
        (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U V hV hVsub v z.val z.property
          (hVU (subset_closure z.property))).1
      _ = min (PParabolic.essLiminf U u
          ⟨z.val,hVU (subset_closure z.property)⟩) (k:EReal) :=
        hRepU ⟨z.val,hVU (subset_closure z.property)⟩
  have hvQ := PParabolic.IsWeakSupersolution.restrict_open
    p V Q hV hQopen hQsubV v hvV
  have hRepQ (z : Q) :
      PParabolic.essLiminf Q v z =
        min (PParabolic.essLiminf U u
          ⟨z.val,hQU (subset_closure z.property)⟩) (k:EReal) := by
    calc
      _ = PParabolic.essLiminf V v ⟨z.val,hQsubV z.property⟩ :=
        (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open V Q hQopen hQsubV v z.val z.property
          (hQsubV z.property)).1
      _ = min (PParabolic.essLiminf U u
          ⟨z.val,hVU (subset_closure (hQsubV z.property))⟩) (k:EReal) :=
        hRepV ⟨z.val,hQsubV z.property⟩
  have hboundary_subset : PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t ⊆ closure Q := by
    intro y hy
    rw [hCeq]
    change y ∈ (closure D ×ˢ {s}) ∪ (frontier D ×ˢ Icc s t) at hy
    rcases hy with hy | hy
    · rcases hy with ⟨hyx,hyt⟩
      have hys : y.2 = s := Set.mem_singleton_iff.mp hyt
      exact ⟨hyx,⟨by rw [hys],by rw [hys]; exact hst.le⟩⟩
    · exact ⟨frontier_subset_closure hy.1,hy.2⟩
  have hbdV : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, ∀ hzV : z ∈ V,
      (h z:EReal) ≤ PParabolic.essLiminf V v ⟨z,hzV⟩ := by
    intro z hz hzV
    have hzQcl := hboundary_subset hz
    have hzU := hQU hzQcl
    have hOrig := hbd z hz hzU
    have hkz : h z ≤ k := hkmax z hzQcl
    have hMin : (h z:EReal) ≤
        min (PParabolic.essLiminf U u ⟨z,hzU⟩) (k:EReal) :=
      le_min hOrig (EReal.coe_le_coe_iff.mpr hkz)
    rw [hRepV ⟨z,hzV⟩]
    exact hMin
  have hcmp := PParabolic.IsWeakSolution.le_of_bounded hn p V hV v hvV
    (max |m| |k|) hVbound lo hi s t hlohi hst hCV h hc hh.2 hbdV
  have hAEbox : ∀ᵐ z ∂volume.restrict Q, h z ≤ v z ∧ v z ≤ u z := by
    filter_upwards [hcmp] with z hz
    exact ⟨hz,min_le_left _ _⟩
  exact ⟨k,hkmax,hkattained,hvQ,hRepQ,hAEbox⟩

/-- Weak supersolutions have superparabolic representatives, with the source
comparison paragraph carried out through its upper truncation. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hlower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y) :
    ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : U, v z.val = PParabolic.essLiminf U u z) ∧
      PParabolic.IsSuperparabolic p U v := by
  obtain ⟨v,hv,hLsc,hbot,hdense,hAE⟩ :=
    Wiener.Comparison.capped_canonical_extension_initial_properties hn p U hU u hu hlower
  refine ⟨v,hv,hLsc,hbot,hdense,?_⟩
  intro lo hi s t hlohi hst hbox h hcont hpar hbd z hz
  have hAEorder := PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_capped_box_source hn p U hU u hu hlower
    lo hi s t hlohi hst hbox h hcont hpar (fun y hy hyU => by
      rw [← hv ⟨y,hyU⟩]
      exact hbd y hy)
  obtain ⟨k,_hkmax,_hkattained,_hvQ,_hRepQ,hOrder⟩ := hAEorder
  have hAEhu : ∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.comparisonBox lo hi s t), h y ≤ u y :=
    hOrder.mono fun y hy => hy.1.trans hy.2
  have hQopen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hzU : z ∈ U := hbox (subset_closure hz)
  have hAt : ContinuousAt h z := (hcont z (subset_closure hz)).continuousAt
    (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
  have hcanonical := PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
    (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) u h ⟨z,hz⟩ univ univ_mem hAt
    (by simpa only [Measure.restrict_univ] using hAEhu)
  rw [hv ⟨z,hzU⟩]
  exact hcanonical.trans_eq
    (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) hQopen
      (fun y hy => hbox (subset_closure hy)) u z hz hzU).1

end Wiener.Comparison

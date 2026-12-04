/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.ParabolicDifferentiation
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Analysis.EssentialLowerLimit
public import Mathlib.Topology.Semicontinuity.Basic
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

/-- The first canonical-representative proof paragraph, on the original open set.
The additional displayed equality identifies the existing full-neighborhood
carrier with the source's literal relatively compact parabolic cylinders. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.canonical_representative_initial_paragraph {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSupersolution p U u)
    (_hlower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y) :
    LocallyIntegrableOn u U volume ∧
    (∀ᵐ z ∂volume.restrict U,
      Tendsto (fun r : ℝ =>
        (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal⁻¹ *
          ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r, |u y-u z|)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ z : U, PParabolic.essLiminf U u z =
      ⨆ r : {r : ℝ // 0 < r ∧
        IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) ∧
        closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ U},
        essInf (fun y => (u y : EReal))
          (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r.val))) ∧
    LowerSemicontinuous (PParabolic.essLiminf U u) := by
  have huL1 : LocallyIntegrableOn u U volume := by
    obtain ⟨G, hGm, hGE, _, _⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p _hU u _hu.1
    have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
      refine ⟨_hu.1.1, hGm, ?_⟩
      intro D hD hDc a b hab hDU
      have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
      have hK : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
        rw [hcl]
        exact hDc.prod isCompact_Icc
      have hKU : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U := by
        rw [hcl]
        exact hDU
      exact (hGE D hD a b hab hK hKU).1
    intro y hy
    obtain ⟨D, a, b, hD, hDc, hab, hDU, hyD⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder _hU ⟨y, hy⟩
    let V := PParabolic.spaceTimeCylinder D a b
    have hcl : closure V = closure D ×ˢ Icc a b := by
      simp only [V, PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hK : IsCompact (closure V) := by
      rw [hcl]
      exact hDc.prod isCompact_Icc
    have hKU : closure V ⊆ U := by
      rw [hcl]
      exact hDU
    have hI := (hraw.integrableOn_compact _hU hK hKU).1
    refine ⟨V, nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hyD), ?_⟩
    exact hI.mono_set subset_closure
  refine ⟨huL1, ?_, ?_, ?_⟩
  · exact PParabolic.Equation.Internal.LocalEnergy.Degenerate.ae_parabolic_lebesgue_point p U _hU u huL1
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

end Wiener.LocalEnergy.Weak

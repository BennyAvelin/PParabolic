/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.EssentialLowerLimit
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower
/-- Literal essential lower limit over past half-neighborhoods. -/
@[expose] def _root_.PParabolic.pastEssLiminf {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (z : D) : EReal :=
  ⨆ (s : Set (PParabolic.Space n × ℝ)) (_ : s ∈ 𝓝 z.val),
    essInf (fun y => (u y : EReal))
      ((volume.restrict D).restrict (s ∩ {y | y.2 < z.val.2}))
/-- The whole easy sandwich, including finiteness, with lsc rather than continuity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonical_easy_sandwich {n : ℕ} (D : Set (PParabolic.Space n × ℝ))
    (hD : IsOpen D) (u : PParabolic.Space n × ℝ → ℝ) (z : D)
    (hu : LowerSemicontinuousOn u D)
    (hbound : ∃ (s : Set (PParabolic.Space n × ℝ)) (M : ℝ),
      s ∈ 𝓝 z.val ∧ ∀ y ∈ s ∩ D, |u y| ≤ M) :
    ∃ l : ℝ, PParabolic.pastEssLiminf D u z = (l : EReal) ∧
      (u z.val : EReal) ≤ PParabolic.essLiminf D u z ∧
      PParabolic.essLiminf D u z ≤ (l : EReal) := by
  have hlo : (u z.val : EReal) ≤ PParabolic.essLiminf D u z := by
    apply le_of_forall_lt
    intro b hb
    obtain ⟨r, hbr, hru⟩ := EReal.exists_between_coe_real hb
    have hn : ∀ᶠ y in 𝓝 z.val, r < u y := by
      have h := (lowerSemicontinuousWithinAt_iff.mp (hu z.val z.property)) r
        (EReal.coe_lt_coe_iff.mp hru)
      rwa [hD.nhdsWithin_eq z.property] at h
    obtain ⟨o, hos, ho, hzo⟩ := mem_nhds_iff.mp hn
    have hr := PParabolic.Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds D u z r o (ho.mem_nhds hzo) (by
      exact (ae_restrict_mem ho.measurableSet).mono fun y hy => (hos hy).le)
    exact hbr.trans_le hr
  have hfull : PParabolic.essLiminf D u z ≤ PParabolic.pastEssLiminf D u z := by
    refine iSup_le fun s => iSup_le fun hs => ?_
    exact (essInf_antitone_measure
      (Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous).trans
      (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
  obtain ⟨s0, M, hs0, hM⟩ := hbound
  have hupp : PParabolic.pastEssLiminf D u z ≤ (M : EReal) := by
    refine iSup_le fun s => iSup_le fun hs => ?_
    obtain ⟨o, hos, ho, hzo⟩ := mem_nhds_iff.mp
      (inter_mem (inter_mem hs hs0) (hD.mem_nhds z.property))
    let E := o ∩ {y : PParabolic.Space n × ℝ | y.2 < z.val.2}
    have hEopen : IsOpen E := ho.inter (isOpen_lt continuous_snd continuous_const)
    have hcl : z.val ∈ closure (Set.univ ×ˢ Iio z.val.2) := by
      simp only [closure_prod_eq, closure_univ, closure_Iio, mem_prod, mem_univ,
        mem_Iic, le_refl, and_self]
    have hEn : E.Nonempty := by
      obtain ⟨y, hyo, hyp⟩ := mem_closure_iff_nhds.mp hcl o (ho.mem_nhds hzo)
      exact ⟨y, hyo, hyp.2⟩
    let μ := (volume.restrict D).restrict E
    have hμ : μ ≠ 0 := by
      intro hz
      have heD : E ⊆ D := fun y hy => (hos hy.1).2
      have heq : μ univ = volume E := by
        dsimp only [μ]
        rw [Measure.restrict_apply_univ, Measure.restrict_apply hEopen.measurableSet,
          inter_eq_left.mpr heD]
      rw [hz] at heq
      exact (hEopen.measure_pos (μ := volume) hEn).ne' heq.symm
    let : NeZero μ := ⟨hμ⟩
    have hsub : E ⊆ s ∩ {y : PParabolic.Space n × ℝ | y.2 < z.val.2} :=
      fun y hy => ⟨(hos hy.1).1.1, hy.2⟩
    have hmono : essInf (fun y => (u y : EReal))
        ((volume.restrict D).restrict (s ∩ {y | y.2 < z.val.2})) ≤
        essInf (fun y => (u y : EReal)) μ :=
      essInf_antitone_measure (Measure.restrict_mono hsub le_rfl).absolutelyContinuous
    have hboundM : ∀ᵐ y ∂μ, (u y : EReal) ≤ (M : EReal) := by
      exact (ae_restrict_mem hEopen.measurableSet).mono fun y hy =>
        EReal.coe_le_coe_iff.mpr ((le_abs_self (u y)).trans
          (hM y ⟨(hos hy.1).1.2, (hos hy.1).2⟩))
    have hlow : ∀ᵐ y ∂μ, essInf (fun y => (u y : EReal)) μ ≤ (u y : EReal) := ae_essInf_le
    obtain ⟨y, hyl, hyu⟩ := (hlow.and hboundM).exists
    exact hmono.trans (hyl.trans hyu)
  have hbot : PParabolic.pastEssLiminf D u z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (u z.val)).trans_le (hlo.trans hfull))
  have htop : PParabolic.pastEssLiminf D u z ≠ ⊤ :=
    ne_of_lt (hupp.trans_lt (EReal.coe_lt_top M))
  exact ⟨(PParabolic.pastEssLiminf D u z).toReal,
    (EReal.coe_toReal htop hbot).symm, hlo, hfull.trans (EReal.coe_toReal htop hbot).symm.le⟩
end Wiener.LocalEnergy.Singular.Lower

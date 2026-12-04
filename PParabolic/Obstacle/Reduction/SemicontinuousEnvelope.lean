/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Supersolutions.Properties
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

/-- A source-local specialization of the ordinary/essential envelope step:
a decreasing continuous compact-obstacle limit is upper semicontinuous.
This is a generic helper, not the bounded-superparabolic canonical bridge. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.ordinary_envelope_eq_canonical_of_upperSemicontinuous {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : UpperSemicontinuousOn (fun z => (u z : EReal)) U) :
    ∀ z : U, PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) z.val =
      PParabolic.essLiminf U u z := by
  have hordinary_le (x : U) :
      PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) x.val ≤
        PParabolic.essLiminf U u x := by
    apply iSup_le
    intro ρ
    let B := PParabolic.Analysis.Internal.Comparison.spaceTimeBall x.val ρ.val
    have hBmem : B ∈ 𝓝 x.val :=
      (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall x.val ρ.val).mem_nhds
        (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self x.val ρ.property.1)
    have hBmeas : MeasurableSet B := (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall x.val ρ.val).measurableSet
    have hBpoint : ∀ᵐ y ∂((volume.restrict U).restrict B),
        PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val ρ.val ≤ (u y : EReal) := by
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      exact iInf_le (fun y : B => (u y.1 : EReal)) ⟨y, hy⟩
    have hess : PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val ρ.val ≤
        essInf (fun y => (u y : EReal)) ((volume.restrict U).restrict B) :=
      le_essInf_of_ae_le _ hBpoint
    exact le_iSup_of_le B (le_iSup_of_le hBmem hess)
  have hcanonical_le (x : U) :
      PParabolic.essLiminf U u x ≤
        PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) x.val := by
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_sSup]
    apply sSup_le
    rintro a ⟨s, hs, hzero⟩
    apply le_of_not_gt
    intro hlt
    obtain ⟨c, hlow, hca⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨r, hr, hball⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small x.val
      (inter_mem hs (hU.mem_nhds x.property))
    let B := PParabolic.Analysis.Internal.Comparison.spaceTimeBall x.val r
    have hBsub : B ⊆ s ∩ U := hball
    have hBU : B ⊆ U := fun y hy => (hBsub hy).2
    let q : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall x.val r ⊆ U} := ⟨r, hr, hBU⟩
    have hInfle : PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val r ≤
        PParabolic.Analysis.Comparison.lowerRegularization U (fun y => (u y : EReal)) x.val := by
      change PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val r ≤
        ⨆ ρ : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall x.val r ⊆ U},
          PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val ρ
      exact le_iSup_of_le q le_rfl
    have hInf_lt_a : PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val r < a :=
      (hInfle.trans_lt hlow).trans hca
    have hpoint : ∃ y ∈ B, (u y : EReal) < a := by
      by_contra hn
      have hall : ∀ y : B, a ≤ (u y.1 : EReal) := by
        intro y
        by_contra hnot
        exact hn ⟨y.1, y.property, lt_of_not_ge hnot⟩
      have ha : a ≤ PParabolic.Analysis.Internal.Comparison.ballInfimum (fun y => (u y : EReal)) x.val r := le_iInf hall
      exact (not_lt_of_ge ha) hInf_lt_a
    obtain ⟨y, hyB, hya⟩ := hpoint
    let W := U ∩ {z | (u z : EReal) < a}
    have hWopen : IsOpen W := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have hsc : ∀ᶠ y in 𝓝[U] z, (u y : EReal) < a :=
        hu z hz.1 a hz.2
      have hsc' : ∀ᶠ y in 𝓝 z, (u y : EReal) < a := by
        simpa only [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz.1)] using hsc
      filter_upwards [hU.mem_nhds hz.1, hsc'] with y hyU hylt
      exact ⟨hyU, hylt⟩
    have hyW : y ∈ W := ⟨(hBsub hyB).2, hya⟩
    let O := B ∩ W
    have hOopen : IsOpen O := (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall x.val r).inter hWopen
    have hyO : y ∈ O := ⟨hyB, hyW⟩
    have hOpos : 0 < volume O :=
      Measure.measure_pos_of_mem_nhds volume (hOopen.mem_nhds hyO)
    let μ := (volume.restrict U).restrict s
    have hOU : O ⊆ U := fun z hz => hz.2.1
    have hOs : O ⊆ s := (inter_subset_left.trans (fun z hz => (hBsub hz).1))
    have hmass : μ O = volume O := by
      dsimp [μ]
      calc
        (volume.restrict U).restrict s O = (volume.restrict U) (O ∩ s) :=
          Measure.restrict_apply hOopen.measurableSet
        _ = (volume.restrict U) O := by rw [inter_eq_left.mpr hOs]
        _ = volume (O ∩ U) := Measure.restrict_apply hOopen.measurableSet
        _ = volume O := by rw [inter_eq_left.mpr hOU]
    have hOsub : O ⊆ {z | (u z : EReal) < a} := fun z hz => hz.2.2
    have hμO : μ O = 0 := by
      apply le_antisymm
      · calc
          μ O ≤ μ {z | (u z : EReal) < a} := measure_mono hOsub
          _ = 0 := hzero
      · exact zero_le
    exact hOpos.ne' (hmass.symm.trans hμO)
  intro z
  exact le_antisymm (hordinary_le z) (hcanonical_le z)

end Wiener.Comparison

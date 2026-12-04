/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.DifferenceSmoothing.Completion
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Wiener.Necessity

private theorem past_lower_difference_continuous_bound
    {n : ℕ} (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (u v g : PParabolic.Space n × ℝ → ℝ) (z : O)
    (hAE : (fun y => v y-u y) ≤ᵐ[volume.restrict O] g)
    (hg : ContinuousOn g O)
    (hU : PParabolic.pastEssLiminf O u z = (u z.val : EReal))
    (hV : PParabolic.pastEssLiminf O v z = (v z.val : EReal)) :
    v z.val ≤ u z.val + g z.val := by
  by_contra hnot
  have hbad : u z.val + g z.val < v z.val := lt_of_not_ge hnot
  let ε : ℝ := (v z.val-(u z.val+g z.val))/4
  let c : ℝ := u z.val+g z.val+2*ε
  let m : ℝ := c-g z.val-ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have huc : u z.val+g z.val < c := by dsimp [c]; linarith
  have hcv : c < v z.val := by dsimp [c,ε]; linarith
  have hmu : u z.val < m := by dsimp [m,c,ε]; linarith
  have hSupV : (c : EReal) <
      PParabolic.pastEssLiminf O v z := by
    rw [hV]
    exact EReal.coe_lt_coe_iff.mpr hcv
  obtain ⟨s, hSupV⟩ := (lt_iSup_iff).mp hSupV
  obtain ⟨hs, hEssV⟩ := (lt_iSup_iff).mp hSupV
  obtain ⟨sopen, hsopen, hSopen, hzS⟩ := mem_nhds_iff.mp hs
  have hcont : ContinuousAt g z.val :=
    (hg z z.property).continuousAt (hO.mem_nhds z.property)
  have hloc : {y | g y < g z.val+ε} ∈ 𝓝 z.val :=
    hcont (gt_mem_nhds (by linarith))
  obtain ⟨o, hoSub, hOopen, hzo⟩ := mem_nhds_iff.mp hloc
  let N : Set (PParabolic.Space n × ℝ) := sopen ∩ o
  let S : Set (PParabolic.Space n × ℝ) := N ∩ {y | y.2 < z.val.2}
  have hN : N ∈ 𝓝 z.val := inter_mem (hSopen.mem_nhds hzS) (hOopen.mem_nhds hzo)
  have hSopen' : IsOpen S :=
    (hSopen.inter hOopen).inter (isOpen_lt continuous_snd continuous_const)
  have hSsub : S ⊆ s ∩ {y | y.2 < z.val.2} := by
    intro y hy
    exact ⟨hsopen hy.1.1, hy.2⟩
  have hEssVSup := hEssV
  rw [essInf_eq_sSup] at hEssVSup
  obtain ⟨a, ha, hca⟩ := (lt_sSup_iff).mp hEssVSup
  change ((volume.restrict O).restrict (s ∩ {y | y.2 < z.val.2}))
      {y | (v y : EReal) < a} = 0 at ha
  have hfloorV : ∀ᵐ y ∂((volume.restrict O).restrict
      (s ∩ {y | y.2 < z.val.2})), (a : EReal) ≤ (v y : EReal) := by
    rw [ae_iff]
    simpa only [not_le] using ha
  have hfloorV' : ∀ᵐ y ∂((volume.restrict O).restrict S),
      (a : EReal) ≤ (v y : EReal) :=
    ae_restrict_of_ae_restrict_of_subset hSsub hfloorV
  have hEssV' : (c : EReal) <
      essInf (fun y => (v y : EReal)) ((volume.restrict O).restrict S) := by
    exact lt_of_lt_of_le hca (le_essInf_of_ae_le _ hfloorV')
  have hVae : ∀ᵐ y ∂((volume.restrict O).restrict S),
      (c : EReal) < (v y : EReal) :=
    hfloorV'.mono fun _ hy => hca.trans_le hy
  have hAE' : ∀ᵐ y ∂((volume.restrict O).restrict S), v y-u y ≤ g y :=
    ae_restrict_of_ae hAE
  have hGae : ∀ᵐ y ∂((volume.restrict O).restrict S), g y < g z.val+ε := by
    filter_upwards [ae_restrict_mem hSopen'.measurableSet] with y hy
    exact hoSub hy.1.2
  have hfloor : ∀ᵐ y ∂((volume.restrict O).restrict S), m ≤ u y := by
    filter_upwards [hVae,hAE',hGae] with y hyV hyAE hyG
    have hyV' : c < v y := EReal.coe_lt_coe_iff.mp hyV
    dsimp [m]
    linarith
  have hEssU : (m : EReal) ≤ essInf (fun y => (u y : EReal))
      ((volume.restrict O).restrict S) :=
    le_essInf_of_ae_le _ (hfloor.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  have hEssToPast : essInf (fun y => (u y : EReal))
      ((volume.restrict O).restrict S) ≤
        PParabolic.pastEssLiminf O u z := by
    dsimp [PParabolic.pastEssLiminf]
    exact le_iSup_of_le N (le_iSup_of_le hN le_rfl)
  have hmuPast : (m : EReal) ≤
      PParabolic.pastEssLiminf O u z := hEssU.trans hEssToPast
  rw [hU] at hmuPast
  have hmuReal : m ≤ u z.val := EReal.coe_le_coe_iff.mp hmuPast
  exact (not_le_of_gt hmu) hmuReal


/-- Transfer an almost-everywhere order to the two literal past representatives. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_past_representative_order {n : ℕ}
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (u v g : PParabolic.Space n × ℝ → ℝ)
    (hAE : (fun y => v y-u y) ≤ᵐ[volume.restrict O] g)
    (hg : ContinuousOn g O)
    (hU : ∀ z : O, PParabolic.pastEssLiminf O u z = (u z.val : EReal))
    (hV : ∀ z : O, PParabolic.pastEssLiminf O v z = (v z.val : EReal)) :
    ∀ z ∈ O, v z ≤ u z + g z := by
  intro z hz
  exact Wiener.Necessity.past_lower_difference_continuous_bound O hO u v g ⟨z,hz⟩ hAE hg (hU ⟨z,hz⟩) (hV ⟨z,hz⟩)

end Wiener.Necessity
end

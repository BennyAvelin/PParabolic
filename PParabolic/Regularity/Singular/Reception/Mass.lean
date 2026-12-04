/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Normalized.OriginalData
public import PParabolic.Regularity.Upper.Energy.RawProfiles
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Regularity.Singular.Mass.Restart
import PParabolic.Regularity.Singular.Reception.Mass.Datum
import PParabolic.Regularity.Singular.Reception.Mass.Positivity
import PParabolic.Regularity.Singular.Reception.Mass.Overlap
import PParabolic.Regularity.Singular.Reception.Mass.Receiver
import PParabolic.Equation.Scaling.Reception.TimeTranslation
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! A small canonical value at the receiving cylinder bounds every earlier original mass in the singular range.
The constants are chosen independently of the original bounds and data. The argument uses a
truncated datum, an auxiliary evolution solution, and the forced comparison. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open Evolution LocalEnergy.Singular.Lower

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_earlier_mass_constants :
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2),
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧ c1 ≤ 1 ∧
    ∀ (F M : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1)
      (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        0 ≤ f y ∧ f y ≤ F) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8 : ℝ) ∧
          y.2 ∈ Icc (-33/8 : ℝ) (-15/8 : ℝ)} → f y = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (by norm_num : (-5 : ℝ) < 1) 0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x ∧ u t x ≤ M) →
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (u.interior t : PParabolic.Space n → ℝ)) →
      ∀ (eta : ℝ), 0 < eta → eta < 1/4 →
      (∃ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1,
        y.val.1 ∈ PParabolic.euclideanBall 2 ∧ y.val.2 = -eta ∧
        PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y < (c1 : EReal)) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-9/2 : ℝ) (-3/2 : ℝ) →
        (∫ x in PParabolic.euclideanBall 2, u t x) ≤ m0 := by
  intro n hn p hpLow hpHigh
  obtain ⟨m0,c,hm0,hc,hlower⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_normalized_slice_constants n hn p hpLow hpHigh
  let c1 : ℝ := min 1 ((c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2)
  have hc1 : 0 < c1 := lt_min (by norm_num)
    (div_pos (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_pos p.val c hc) (by norm_num))
  have hc1one : c1 ≤ 1 := min_le_left _ _
  have htwo : 2*c1 ≤ c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))) := by
    have h := min_le_right (1:ℝ) ((c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2)
    change c1 ≤ _ at h
    linarith only [h]
  refine ⟨m0,c1,hm0,hc1,hc1one,?_⟩
  intro F M f u U _hf hfb _hfs hu hub hU hshare eta heta0 heta1 hsmall t htI
  apply le_of_not_gt
  intro hmass
  obtain ⟨a0,_ha0,hab,has,hao,ham⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_truncated_datum (u t) M (hub t)
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) 64)
      0 8 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  obtain ⟨v,hv,_houtputs,_hunique⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by norm_num : (0:ℝ)<64))
      0 8 (by norm_num) 0 (fun _ _ _ => 0) hzero a0
  have hmass0 : m0 ≤ ∫ x in PParabolic.euclideanBall 2, a0 x := by
    rw [ham]
    exact hmass.le
  have hvpos := hlower 8 M (by norm_num) a0 v hab has hv hmass0
  have ht1 : t.val < 1 := by linarith only [htI.2]
  have h1H : 1 ≤ t.val+8 := by linarith only [htI.1]
  have hvshift := PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution (by norm_num : (0:ℝ)<8) hv t.val
  have horder := PParabolic.Regularity.Internal.Reception.Singular.homogeneous_le_original_on_overlap hp t ht1 h1H hu hvshift
    (hfb.mono fun _ hy => hy.1) hao
  have hbound : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, s.val ∈ Ioo t.val 1 →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
        c*((s.val-t.val)/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ u s x := by
    intro s hs
    let r : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1 := ⟨s.val,hs.1.le,hs.2.le⟩
    let q : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 8 :=
      PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime t.val (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion h1H r)
    have hqval : q.val = s.val-t.val := rfl
    have hq0 : 0 < q.val := by rw [hqval]; exact sub_pos.mpr hs.1
    have hq6 : q.val ≤ 6 := by rw [hqval]; linarith only [hs.2,htI.1]
    have hlow := hvpos q hq0 hq6
    have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 64 :=
      fun _ hx => hx.trans (by norm_num : (2:ℝ)<64)
    have hord := ae_restrict_of_ae_restrict_of_subset hsub (horder r)
    have heleft : ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon h1H) r = v q := rfl
    have heright : (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u t.property.1) r = u s := rfl
    rw [heleft,heright] at hord
    filter_upwards [hlow,hord] with x hx ho
    exact hx.trans ho
  obtain ⟨y,hyx,hyt,hysmall⟩ := hsmall
  have hcanon := PParabolic.Regularity.Internal.Reception.Singular.canonical_lower_of_shifted_slices p.val c t.val hpHigh hc.le htI
    u U hU hshare hbound eta heta0 heta1 y hyx hyt
  have hlowerC : ((2*c1:ℝ):EReal) ≤
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y :=
    (EReal.coe_le_coe_iff.mpr htwo).trans hcanon
  have hc12 : (c1 : EReal) ≤ ((2*c1:ℝ):EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith only [hc1])
  exact (not_lt_of_ge (hc12.trans hlowerC)) hysmall

end Wiener.Reception.Singular

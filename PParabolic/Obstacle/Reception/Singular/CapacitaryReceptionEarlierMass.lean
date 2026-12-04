/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Reception.Mass.OriginalData
public import PParabolic.Regularity.Singular.Reception.Mass.Continuous
import PParabolic.Regularity.Singular.Reception.Mass.Datum
import PParabolic.Regularity.Singular.Reception.Mass.Positivity
import PParabolic.Regularity.Singular.Reception.Mass.Overlap
import PParabolic.Regularity.Singular.Reception.Mass.Receiver
import PParabolic.Regularity.Singular.Reception.Mass.Order
import PParabolic.Regularity.Singular.Normalized.Endpoint
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
import PParabolic.Obstacle.Penalty.Sufficiency.PositivePartContinuation
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open Evolution Evolution.Penalty LocalEnergy.Singular.Lower

private theorem reception_step2_singular_full_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2) :
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧ c1 ≤ 1 ∧
    (∃ c : ℝ, 0 < c ∧
      c1 = min 1 ((c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2) ∧
      ∀ (T M : ℝ) (hT6 : 6 < T)
        (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
        (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T),
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
          (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (lt_trans (by norm_num : (0:ℝ)<6) hT6)
          z0 (fun _ _ _ => 0) z →
        m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ 6 →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
            c*(t.val/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ z t x) ∧
    ∀ (F M : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1)
      (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        0 ≤ f y ∧ f y ≤ F) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8 : ℝ) ∧
          y.2 ∈ Icc (-33/8 : ℝ) (-15/8)} → f y = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (-5:ℝ)<1)
        0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
        0 ≤ u t x ∧ u t x ≤ M) →
      ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) 1) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (u t : PParabolic.Space n → ℝ)) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-9/2:ℝ) (-3/2) →
        ∃ (a0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
          (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 8) (Z : PParabolic.Space n × ℝ → ℝ),
          AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 8) ∧
          (∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 8,
            (fun x => Z (x,q.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
              (v.interior q : PParabolic.Space n → ℝ)) ∧
          (a0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
            (PParabolic.euclideanBall 2).indicator (fun x => U (x,t.val)) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ a0 x ∧ a0 x ≤ M) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → a0 x = 0) ∧
          (∫ x in PParabolic.euclideanBall 2, a0 x) = ∫ x in PParabolic.euclideanBall 2, U (x,t.val) ∧
          Integrable (a0 : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ∧
          MemLp (a0 : PParabolic.Space n → ℝ) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
            (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (0:ℝ)<8)
            a0 (fun _ _ _ => 0) v ∧
          (∀ w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 8,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
              (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (0:ℝ)<8)
              a0 (fun _ _ _ => 0) w → w = v) ∧
          (∃ h1H : 1 ≤ t.val+8,
            (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
              ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon h1H) s x ≤
                (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u t.property.1) s x) ∧
            (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
              ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon h1H) s x ≤ U (x,s.val))) ∧
          ((∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
            ∀ q : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 8, (5/4:ℝ) ≤ q.val → q.val ≤ 5 →
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), 2*c1 ≤ v q x) ∧
          (∀ W : PParabolic.Space n × ℝ → ℝ,
            AEStronglyMeasurable W (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 8) →
            (∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 8,
              (fun x => W (x,q.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
                (v.interior q : PParabolic.Space n → ℝ)) →
            ∀ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 8,
              PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z z =
                PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) W z) ∧
          ((∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
            ∀ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 8,
              z.val.1 ∈ PParabolic.euclideanBall 2 → z.val.2 ∈ Icc (5/4:ℝ) 5 →
                ((2*c1:ℝ):EReal) ≤ PParabolic.essLiminf
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z z) ∧
          (∀ eta : ℝ, 0 < eta → eta < 1/4 →
            ∃ q : PParabolic.FunctionSpaces.Evolution.Time 0 8, q.val = -eta-t.val ∧
              (5/4:ℝ) < q.val ∧ q.val < 5 ∧
              ((∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
                (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), 2*c1 ≤ v (PParabolic.FunctionSpaces.Evolution.Time.toClosed q) x) ∧
                ∀ (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall 2),
                  ((2*c1:ℝ):EReal) ≤ PParabolic.essLiminf
                    (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z
                      ⟨(x,q.val),⟨by exact hx.trans (by norm_num : (2:ℝ)<64),q.property⟩⟩))) ∧
      (∀ (eta : ℝ), 0 < eta → eta < 1/4 →
        sInf ((fun x : PParabolic.Space n => U (x,-eta)) '' PParabolic.euclideanBall 2) < c1 →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-9/2:ℝ) (-3/2) →
          (5/4 < -eta-t.val ∧ -eta-t.val < 5) ∧
          (∫ x in PParabolic.euclideanBall 2, U (x,t.val)) ≤ m0) := by
  obtain ⟨m0,c,hm0,hc,hlower⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_normalized_slice_constants n hn p hpLow hpHigh
  let c1 : ℝ := min 1 ((c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2)
  have hc1 : 0 < c1 := lt_min (by norm_num)
    (div_pos (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_pos p.val c hc) (by norm_num))
  have hc1one : c1 ≤ 1 := min_le_left _ _
  have htwo : 2*c1 ≤ c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))) := by
    have h := min_le_right (1:ℝ) ((c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2)
    change c1 ≤ _ at h
    linarith only [h]
  refine ⟨m0,c1,hm0,hc1,hc1one,⟨c,hc,rfl,hlower⟩,?_⟩
  intro F M f u U _hf hfb _hfs hu hub hUcont hshareAll
  have hUcontOpen : ContinuousOn U (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) := by
    apply hUcont.mono
    intro z hz
    exact ⟨hz.1,hz.2.1.le,hz.2.2.le⟩
  have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hUcontOpen.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
  have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    exact hshareAll (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ PParabolic.euclideanBall 64 := by
    intro x hx
    exact hx.trans (by norm_num : (2:ℝ)<64)
  constructor
  · intro t htI
    obtain ⟨a0,ha0,hab,has,hao,ham⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_truncated_datum (u t) M (hub t)
    let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
    have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) 64)
        0 8 0 (fun _ _ _ => 0) := by
      exact ⟨⟨fun _ => measurable_const.nullMeasurable,
        Eventually.of_forall fun _ => continuous_const⟩,
        Eventually.of_forall fun _ =>
          ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
    obtain ⟨v,hv,_houtputs,hunique⟩ :=
      PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
        (PParabolic.euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by norm_num : (0:ℝ)<64))
        0 8 (by norm_num) 0 (fun _ _ _ => 0) hzero a0
    obtain ⟨Z,hZ,hZshare⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_representative_of_evolution_solution hv
    have hdatum : (a0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (PParabolic.euclideanBall 2).indicator (fun x => U (x,t.val)) := by
      filter_upwards [ha0,hshareAll t] with x hx huU
      rw [hx]
      by_cases hx2 : x ∈ PParabolic.euclideanBall 2
      · simp [hx2, huU]
      · simp [hx2]
    have hmassEq : (∫ x in PParabolic.euclideanBall 2, a0 x) = ∫ x in PParabolic.euclideanBall 2, U (x,t.val) := by
      rw [ham]
      exact (integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (hshareAll t))).symm
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 64).measure_lt_top.ne
    have hL1 : Integrable (a0 : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) :=
      (Lp.memLp a0).integrable (by norm_num)
    have ht1 : t.val < 1 := by linarith only [htI.2]
    have h1H : 1 ≤ t.val+8 := by linarith only [htI.1]
    have hvshift := PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution (by norm_num : (0:ℝ)<8) hv t.val
    have horder := PParabolic.Regularity.Internal.Reception.Singular.homogeneous_le_original_on_overlap hp t ht1 h1H hu hvshift
      (hfb.mono fun _ hy => hy.1) hao
    have hsourceOrder (s : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1) :
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
          ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon h1H) s x ≤ U (x,s.val) := by
      let sOriginal : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨s.val,t.property.1.trans s.property.1,s.property.2⟩
      have heq : (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u t.property.1) s = u sOriginal := rfl
      filter_upwards [horder s,hshareAll sOriginal] with x hx he
      rw [heq] at hx
      exact hx.trans_eq he.symm
    have hpos : (∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
        ∀ q : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 8, (5/4:ℝ) ≤ q.val → q.val ≤ 5 →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), 2*c1 ≤ v q x := by
      intro hmass q hqlo hqhi
      have hmass0 : m0 ≤ ∫ x in PParabolic.euclideanBall 2, a0 x := by rw [hmassEq]; exact hmass.le
      have hvpos := hlower 8 M (by norm_num) a0 v hab has hv hmass0
      have hq0 : 0 < q.val := by linarith
      have hq6 : q.val ≤ 6 := by linarith
      have hprofile := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_lower_height_le p.val c q.val hpHigh hc.le hqlo
      filter_upwards [hvpos q hq0 hq6] with x hx
      exact htwo.trans (hprofile.trans hx)
    have hcanonicalPos : (∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
        ∀ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 8,
          z.val.1 ∈ PParabolic.euclideanBall 2 → z.val.2 ∈ Icc (5/4:ℝ) 5 →
            ((2*c1:ℝ):EReal) ≤ PParabolic.essLiminf
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z z := by
      intro hmass z hz hzt
      have hmass0 : m0 ≤ ∫ x in PParabolic.euclideanBall 2, a0 x := by rw [hmassEq]; exact hmass.le
      have hvpos := hlower 8 M (by norm_num) a0 v hab has hv hmass0
      have hcanon := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_canonical_bound_of_path_slices n p.val c 8 hpHigh hc.le
        (by norm_num) v Z hZ hZshare hvpos z hz hzt
      exact (EReal.coe_le_coe_iff.mpr htwo).trans hcanon
    have hpin (W : PParabolic.Space n × ℝ → ℝ)
        (hW : AEStronglyMeasurable W (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 8))
        (hWshare : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 8,
          (fun x => W (x,q.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
            (v.interior q : PParabolic.Space n → ℝ))
        (z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 8) :
        PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z z =
          PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) W z :=
      PParabolic.Regularity.LocalEnergy.Singular.Lower.essLiminf_eq_of_path_representatives (PParabolic.euclideanBall 64) 0 8 v Z W
        hZ hW hZshare hWshare z
    refine ⟨a0,v,Z,hZ,hZshare,hdatum,hab,has,hmassEq,hL1,Lp.memLp a0,hv,hunique,
      ⟨h1H,horder,hsourceOrder⟩,hpos,hpin,hcanonicalPos,?_⟩
    intro eta heta0 heta1
    have htime : (5/4:ℝ) < -eta-t.val ∧ -eta-t.val < 5 := by
      constructor <;> linarith [htI.1,htI.2]
    let q : PParabolic.FunctionSpaces.Evolution.Time 0 8 := ⟨-eta-t.val, by linarith [htime.1], by linarith [htime.2]⟩
    refine ⟨q,rfl,htime.1,htime.2,?_⟩
    intro hmass
    refine ⟨hpos hmass (PParabolic.FunctionSpaces.Evolution.Time.toClosed q) htime.1.le htime.2.le, ?_⟩
    intro x hx
    exact hcanonicalPos hmass ⟨(x,q.val),⟨hsub hx,q.property⟩⟩ hx ⟨htime.1.le,htime.2.le⟩
  · intro eta heta0 heta1 hsmallSource t htI
    have htime : 5/4 < -eta-t.val ∧ -eta-t.val < 5 := by
      constructor <;> linarith [htI.1,htI.2]
    have hBallNonempty : ((fun x : PParabolic.Space n => U (x,-eta)) '' PParabolic.euclideanBall 2).Nonempty := by
      refine ⟨U (0,-eta), ⟨0, ?_, rfl⟩⟩
      change PParabolic.spatialLength (0 : PParabolic.Space n) < 2
      simp [PParabolic.Analysis.spatialLength_eq_norm]
    have hpoint : ∃ x ∈ PParabolic.euclideanBall (n := n) 2, U (x,-eta) < c1 := by
      by_contra hnot
      have hlow : c1 ≤ sInf ((fun x : PParabolic.Space n => U (x,-eta)) '' PParabolic.euclideanBall 2) := by
        apply le_csInf hBallNonempty
        rintro y ⟨x,hx,rfl⟩
        exact le_of_not_gt (by intro hlt; exact hnot ⟨x,hx,hlt⟩)
      exact (not_lt_of_ge hlow) hsmallSource
    rcases hpoint with ⟨x,hx,hUx⟩
    have hx64 : x ∈ PParabolic.euclideanBall (n := n) 64 := hsub hx
    have htimeEta : -eta ∈ Ioo (-5:ℝ) 1 := by constructor <;> linarith
    let z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1 :=
      ⟨(x,-eta),⟨hx64,htimeEta⟩⟩
    have hcanonical := PParabolic.Regularity.Internal.Reception.Singular.canonicalLower_eq_of_continuous_source U hUcontOpen z
    have hcanonicalSmall : PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U z < (c1 : EReal) := by
      rw [hcanonical]
      exact EReal.coe_lt_coe_iff.mpr hUx
    have hsmall : ∃ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1,
        y.val.1 ∈ PParabolic.euclideanBall 2 ∧ y.val.2 = -eta ∧
        PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y < (c1 : EReal) :=
      ⟨z,hx,rfl,hcanonicalSmall⟩
    have hmass : (∫ x in PParabolic.euclideanBall 2, u t x) ≤ m0 := by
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
        u U hUmeas hshareAE hbound eta heta0 heta1 y hyx hyt
      have hlowerC : ((2*c1:ℝ):EReal) ≤
          PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y :=
        (EReal.coe_le_coe_iff.mpr htwo).trans hcanon
      have hc12 : (c1 : EReal) ≤ ((2*c1:ℝ):EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith only [hc1])
      exact (not_lt_of_ge (hc12.trans hlowerC)) hysmall
  
    refine ⟨htime, ?_⟩
    calc
      (∫ x in PParabolic.euclideanBall 2, U (x,t.val)) = ∫ x in PParabolic.euclideanBall 2, u t x :=
        integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (hshareAll t))
      _ ≤ m0 := hmass


theorem _root_.PParabolic.Obstacle.Internal.Reception.Singular.reception_singular_literal_source_inputs
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsψ : tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)})
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (-5:ℝ)<1) 0
      (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) u)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hUcont : ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) 1))
    (hshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (u t : PParabolic.Space n → ℝ)) :
    let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
    AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ∧
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
      0 ≤ f y ∧ f y ≤ (N:ℝ)*a) ∧
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} → f y = 0) ∧
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (-5:ℝ)<1) 0
      (fun x t _ => f (x,t.val)) u ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
      0 ≤ u t x ∧ u t x ≤ a) := by
  dsimp only
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall 64
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  have hUopen : ContinuousOn U (PParabolic.spaceTimeCylinder D (-5) 1) := by
    apply hUcont.mono
    intro z hz
    exact ⟨hz.1,hz.2.1.le,hz.2.2.le⟩
  have hfcont : ContinuousOn f (PParabolic.spaceTimeCylinder D (-5) 1) := by
    exact continuousOn_const.mul (continuous_max.comp_continuousOn
      ((hψ.continuous.continuousOn.sub hUopen).prodMk continuousOn_const))
  have hf : AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hfcont.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
  have hclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D (PParabolic.Analysis.isOpen_euclideanBall 64)
    (PParabolic.Analysis.isBounded_euclideanBall 64) hp (-5) 1 (by norm_num) N ψ u hu
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := (-5:ℝ)) (T := (1:ℝ))
    N a ha ψ hψ.continuous hψbounds
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0:ℝ) at hx
    rw [hx]
    exact ⟨le_rfl,ha⟩
  have hbound := hclip.2.interval_invariant hp (by norm_num : (-5:ℝ)<1) hg hi
    (Eventually.of_forall fun y => (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hψbounds y.1 y.2 0).1)
    (Eventually.of_forall fun y => by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left ha, max_eq_right (by linarith [(hψbounds (y.1,y.2.val)).2])]
      simp only [mul_zero,le_refl])
  have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    exact hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hUopen.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
  have hUlower : (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1] U := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hUmeas
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hshareAE] with t ht
    filter_upwards [ht,hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hb
    exact hx.symm ▸ hb.1
  have hfb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1,
      0 ≤ f y ∧ f y ≤ (N:ℝ)*a := by
    filter_upwards [hUlower] with y hy
    constructor
    · exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact max_le (by linarith [(hψbounds y).2]) ha
  have hfs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1,
      y ∉ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} → f y = 0 := by
    filter_upwards [hUlower] with y hy hout
    have hψzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hout (hsψ h))
    dsimp [f]
    rw [hψzero, zero_sub, max_eq_right (by linarith : -U y ≤ 0),mul_zero]
  have hforced : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      hp (by norm_num : (-5:ℝ)<1) 0 (fun x t _ => f (x,t.val)) u := by
    obtain ⟨hinit,z,d,hw⟩ := hu
    refine ⟨hinit,z,d,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
    filter_upwards [hw.2.2.2.2,hshareAE] with t ht hslice
    intro w
    rw [ht w]
    apply integral_congr_ae
    filter_upwards [hslice] with x hx
    dsimp [f]
    rw [hx]
  exact ⟨hf,hfb,hfs,hforced,hbound⟩


theorem _root_.PParabolic.Obstacle.Internal.Reception.Singular.reception_step2_singular_literal_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2) :
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧ c1 ≤ 1 ∧
    (∃ c : ℝ, 0 < c ∧
      c1 = min 1 ((c*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2) ∧
      ∀ (T M : ℝ) (hT6 : 6 < T)
        (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
        (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T),
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
          (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (lt_trans (by norm_num : (0:ℝ)<6) hT6)
          z0 (fun _ _ _ => 0) z →
        m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ 6 →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
            c*(t.val/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ z t x) ∧
    ∀ (a : ℝ), 0 ≤ a → ∀ (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ →
      tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (-5:ℝ)<1) 0
        (fun x t z => (N:ℝ)*max (ψ (x,t.val)-z) 0) u →
      ∀ (U : PParabolic.Space n × ℝ → ℝ),
      ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) 1) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (u t : PParabolic.Space n → ℝ)) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-9/2:ℝ) (-3/2) →
        ∃ (a0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
          (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 8) (Z : PParabolic.Space n × ℝ → ℝ),
          AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 8) ∧
          (∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 8,
            (fun x => Z (x,q.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
              (v.interior q : PParabolic.Space n → ℝ)) ∧
          (a0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
            (PParabolic.euclideanBall 2).indicator (fun x => U (x,t.val)) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ a0 x ∧ a0 x ≤ a) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → a0 x = 0) ∧
          (∫ x in PParabolic.euclideanBall 2, a0 x) = ∫ x in PParabolic.euclideanBall 2, U (x,t.val) ∧
          Integrable (a0 : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ∧
          MemLp (a0 : PParabolic.Space n → ℝ) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ∧
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
            (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (0:ℝ)<8)
            a0 (fun _ _ _ => 0) v ∧
          (∀ w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 8,
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
              (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (by norm_num : (0:ℝ)<8)
              a0 (fun _ _ _ => 0) w → w = v) ∧
          (∃ h1H : 1 ≤ t.val+8,
            (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
              ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon h1H) s x ≤
                (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u t.property.1) s x) ∧
            (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
              ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon h1H) s x ≤ U (x,s.val))) ∧
          ((∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
            ∀ q : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 8, (5/4:ℝ) ≤ q.val → q.val ≤ 5 →
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), 2*c1 ≤ v q x) ∧
          (∀ W : PParabolic.Space n × ℝ → ℝ,
            AEStronglyMeasurable W (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 8) →
            (∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 8,
              (fun x => W (x,q.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
                (v.interior q : PParabolic.Space n → ℝ)) →
            ∀ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 8,
              PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z z =
                PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) W z) ∧
          ((∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
            ∀ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 8,
              z.val.1 ∈ PParabolic.euclideanBall 2 → z.val.2 ∈ Icc (5/4:ℝ) 5 →
                ((2*c1:ℝ):EReal) ≤ PParabolic.essLiminf
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z z) ∧
          (∀ eta : ℝ, 0 < eta → eta < 1/4 →
            ∃ q : PParabolic.FunctionSpaces.Evolution.Time 0 8, q.val = -eta-t.val ∧
              (5/4:ℝ) < q.val ∧ q.val < 5 ∧
              ((∫ x in PParabolic.euclideanBall 2, U (x,t.val)) > m0 →
                (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2), 2*c1 ≤ v (PParabolic.FunctionSpaces.Evolution.Time.toClosed q) x) ∧
                ∀ (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall 2),
                  ((2*c1:ℝ):EReal) ≤ PParabolic.essLiminf
                    (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 8) Z
                      ⟨(x,q.val),⟨by exact hx.trans (by norm_num : (2:ℝ)<64),q.property⟩⟩))) ∧
      (∀ (eta : ℝ), 0 < eta → eta < 1/4 →
        sInf ((fun x : PParabolic.Space n => U (x,-eta)) '' PParabolic.euclideanBall 2) < c1 →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-9/2:ℝ) (-3/2) →
          (5/4 < -eta-t.val ∧ -eta-t.val < 5) ∧
          (∫ x in PParabolic.euclideanBall 2, U (x,t.val)) ≤ m0) := by
  obtain ⟨m0,c1,hm0,hc1,hc1one,hprovider,hmain⟩ :=
    Wiener.Reception.Singular.reception_step2_singular_full_source n hn p hpLow hpHigh
  refine ⟨m0,c1,hm0,hc1,hc1one,hprovider,?_⟩
  intro a ha N ψ hψ hsψ hψbounds u hu U hUcont hshare
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  obtain ⟨hf,hfb,hfs,hforced,hbound⟩ :=
    PParabolic.Obstacle.Internal.Reception.Singular.reception_singular_literal_source_inputs n hn p hpLow a ha N ψ hψ hsψ hψbounds
      u hu U hUcont hshare
  exact hmain ((N:ℝ)*a) a f u U hf hfb hfs hforced hbound hUcont hshare

end Wiener.Reception.Singular
end

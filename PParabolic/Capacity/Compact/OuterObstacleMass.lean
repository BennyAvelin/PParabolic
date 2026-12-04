/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.TestFunctions.TestCarrier
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.ParabolicCapacity

import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
import PParabolic.Capacity.Capacity.CompactContinuation
import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Capacity.RieszMeasure.VagueLimit
import PParabolic.GeneralReference.Balayage
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.IsPotentialRieszMeasure
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.Obstacle.Reduction.SourceMeasure
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization
import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization

/-! Vague convergence and total-mass limits for smooth outer obstacle families. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal CompactlySupported

namespace PParabolic.GeneralReference

private theorem antitone_pointwiseReduction_and_iInf_eq_of_outer_approximation {n : ℕ} {p : Exponent}
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (a : ℝ) (ha : 0 < a)
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψplateau : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O)
    (hKU : K ⊆ U) :
    (∀ z ∈ U, Antitone (fun j =>
      Supersolutions.Comparison.pointwiseReduction p U (ψ j) z)) ∧
    (∀ z ∈ U,
      (⨅ j, Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) =
        Supersolutions.Comparison.pointwiseReduction p U
          (K.indicator (fun _ => a)) z) := by
  classical
  let ψK : Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let R : ℕ → Space n × ℝ → EReal :=
    fun j z => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z
  have hKle (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) : ψK z ≤ ψ j z := by
    by_cases hzK : z ∈ K
    · have hval := hψplateau j z hzK
      simp only [ψK, Set.indicator_of_mem hzK]
      exact le_of_eq hval.symm
    · have hnonneg := hψbounds j z
      simp only [ψK, Set.indicator_of_notMem hzK]
      exact hnonneg.1
  have hRawLower (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      Supersolutions.Comparison.pointwiseReduction p U ψK z ≤ R j z := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψK, v.val z) ≤ _
    apply le_iInf
    intro v
    have hvK : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p U ψK := by
      refine ⟨v.property.1, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hKle j y hy)).trans (v.property.2 y hy).2⟩
    exact iInf_le_of_le (⟨v.val, hvK⟩ :
      Supersolutions.Comparison.pointwiseMajorants p U ψK) le_rfl
  have hAntitone (z : Space n × ℝ) (hz : z ∈ U) : Antitone (fun j => R j z) := by
    intro i j hij
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z) ≤ _
    apply le_iInf
    intro v
    have hvj : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
      refine ⟨v.property.1, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hψanti y hij)).trans (v.property.2 y hy).2⟩
    exact iInf_le_of_le (⟨v.val, hvj⟩ :
      Supersolutions.Comparison.pointwiseMajorants p U (ψ j)) le_rfl
  have hRawNonneg (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) : 0 ≤ R j z := by
    change 0 ≤ ⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  have hWleShift (v : Supersolutions.Comparison.pointwiseMajorants p U ψK)
      (δ : ℝ) (hδ : 0 < δ) (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) ≤ v.val z + (δ : EReal) := by
    let O : Set (Space n × ℝ) :=
      U ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hstrict :
          {x | ((a - δ : ℝ) : EReal) < v.val x} ∈ 𝓝[U] y :=
        (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
          ((a - δ : ℝ) : EReal) hy.2
      rw [hU.nhdsWithin_eq hy.1] at hstrict
      filter_upwards [hstrict, hU.mem_nhds hy.1] with x hxlt hxU
      exact ⟨hxU, hxlt⟩
    have hKO : K ⊆ O := by
      intro y hyK
      have hyU := hKU hyK
      have hvK : (a : EReal) ≤ v.val y := by
        simpa [ψK, hyK] using (v.property.2 y hyU).2
      exact ⟨hyU, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hvK⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnear O hO hKO)
    have hshiftSuper : IsSuperparabolic p U
        (fun y => min (v.val y) (a : EReal) + (δ : EReal)) :=
      PParabolic.IsSuperparabolic.min_const_add_const hU (le_of_lt ha) v.val v.property.1
        (fun y hy => (v.property.2 y hy).1)
    have hshiftObstacle (j : ℕ) (hj : N ≤ j) (y : Space n × ℝ) (hy : y ∈ U) :
        (ψ j y : EReal) ≤ min (v.val y) (a : EReal) + (δ : EReal) := by
      by_cases hs : y ∈ tsupport (ψ j)
      · have hyO := hN j hj hs
        have hltMin : ((a - δ : ℝ) : EReal) < min (v.val y) (a : EReal) :=
          lt_min hyO.2 (EReal.coe_lt_coe_iff.mpr (by linarith))
        have hminBounds :
            0 ≤ min (v.val y) (a : EReal) ∧ min (v.val y) (a : EReal) ≤ (a : EReal) :=
          ⟨le_min (v.property.2 y hy).1 (EReal.coe_le_coe_iff.mpr (le_of_lt ha)),
            min_le_right _ _⟩
        have hminCoe :
            ((min (v.val y) (a : EReal)).toReal : EReal) = min (v.val y) (a : EReal) :=
          EReal.coe_toReal
            (ne_top_of_le_ne_top (EReal.coe_ne_top a) hminBounds.2)
            (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hminBounds.1))
        have hltReal : a - δ < (min (v.val y) (a : EReal)).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hminCoe]
          exact hltMin
        have hsum :
            min (v.val y) (a : EReal) + (δ : EReal) =
              (((min (v.val y) (a : EReal)).toReal + δ : ℝ) : EReal) := by
          rw [EReal.coe_add, hminCoe]
        rw [hsum]
        exact EReal.coe_le_coe_iff.mpr (by linarith [hψbounds j y |>.2])
      · have hzero : ψ j y = 0 := image_eq_zero_of_notMem_tsupport hs
        rw [hzero]
        exact add_nonneg (le_min (v.property.2 y hy).1
          (EReal.coe_le_coe_iff.mpr (le_of_lt ha)))
          (EReal.coe_le_coe_iff.mpr hδ.le)
    have hshiftMajorant (j : ℕ) (hj : N ≤ j) :
        (fun y => min (v.val y) (a : EReal) + (δ : EReal)) ∈
          Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
      refine ⟨hshiftSuper, ?_⟩
      intro y hy
      exact ⟨add_nonneg
        (le_min (v.property.2 y hy).1 (EReal.coe_le_coe_iff.mpr (le_of_lt ha)))
        (EReal.coe_le_coe_iff.mpr hδ.le), hshiftObstacle j hj y hy⟩
    have hshiftRed (j : ℕ) (hj : N ≤ j) :
        R j z ≤ min (v.val z) (a : EReal) + (δ : EReal) := by
      change (⨅ w : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), w.val z) ≤ _
      exact iInf_le_of_le ⟨_, hshiftMajorant j hj⟩ le_rfl
    exact (iInf_le (fun j => R j z) N).trans
      ((hshiftRed N le_rfl).trans (add_le_add_left (min_le_left _ _) _))
  have hInfLeRaw (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) ≤ Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    change (⨅ j, R j z) ≤
      (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψK, v.val z)
    apply le_iInf
    intro v
    apply le_of_not_gt
    intro hgt
    have htop : v.val z ≠ ⊤ := by
      intro heq
      have hfalse : (⊤ : EReal) < ⨅ j, R j z := by rw [← heq]; exact hgt
      exact (not_lt_of_ge le_top) hfalse
    have hbot : v.val z ≠ ⊥ := v.property.1.2.1 z hz
    have hvcast : ((v.val z).toReal : EReal) = v.val z := EReal.coe_toReal htop hbot
    obtain ⟨c, hvc, hcW⟩ := EReal.exists_between_coe_real hgt
    have hvcReal : (v.val z).toReal < c := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hvcast]
      exact hvc
    let δ : ℝ := (c - (v.val z).toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hshift := hWleShift v δ hδ z hz
    have hsum : v.val z + (δ : EReal) = ((v.val z).toReal + δ : ℝ) := by
      rw [EReal.coe_add, hvcast]
    have hsmall : v.val z + (δ : EReal) < (c : EReal) := by
      rw [hsum]
      apply EReal.coe_lt_coe_iff.mpr
      dsimp [δ]
      linarith
    exact (not_lt_of_ge (hshift.trans hsmall.le)) hcW
  have hRawEq (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) = Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    apply le_antisymm (hInfLeRaw z hz)
    apply le_iInf
    intro j
    exact hRawLower j z hz
  refine ⟨?_, hRawEq⟩
  intro z hz
  exact hAntitone z hz

private theorem exists_weakSupersolution_family_of_outer_approximation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (O : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (hprops : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (O j).function ∧
      HasCompactSupport (O j).function ∧
      tsupport (O j).function ⊆
        GeneralReference.continuation d.domain d.bottom ∧
      d.compactSet ⊆ interior {z | (O j).function z = d.height} ∧
      ∀ z, 0 ≤ (O j).function z ∧ (O j).function z ≤ d.height)
    (_hKsupport : ∀ j, d.compactSet ⊆ tsupport (O j).function)
    (hanti : ∀ z, Antitone (fun j => (O j).function z))
    (hnear : ∀ V : Set (Space n × ℝ), IsOpen V → d.compactSet ⊆ V →
      ∀ᶠ j in atTop, tsupport (O j).function ⊆ V) :
    ∃ (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n),
      (∀ j, IsWeakSupersolutionWith p
        (GeneralReference.continuation d.domain d.bottom) (u j) (G j)) ∧
      (∀ j z, z ∈ GeneralReference.continuation d.domain d.bottom →
        (u j z : EReal) = Analysis.Comparison.lowerRegularization
          (GeneralReference.continuation d.domain d.bottom)
          (Supersolutions.Comparison.pointwiseReduction p
            (GeneralReference.continuation d.domain d.bottom) (O j).function) z) ∧
      (∀ j z, z ∈ GeneralReference.continuation d.domain d.bottom →
        0 ≤ u j z ∧ u j z ≤ d.height) ∧
      (∀ z, z ∈ GeneralReference.continuation d.domain d.bottom →
        Antitone (fun j => Analysis.Comparison.lowerRegularization
          (GeneralReference.continuation d.domain d.bottom)
          (Supersolutions.Comparison.pointwiseReduction p
            (GeneralReference.continuation d.domain d.bottom) (O j).function) z)) ∧
      (∀ᵐ z ∂volume.restrict (GeneralReference.continuation d.domain d.bottom),
        Tendsto (fun j => (u j z : EReal)) atTop
          (𝓝 (Analysis.Comparison.lowerRegularization
            (GeneralReference.continuation d.domain d.bottom)
            (Supersolutions.Comparison.pointwiseReduction p
              (GeneralReference.continuation d.domain d.bottom)
              (d.compactSet.indicator (fun _ => d.height))) z))) := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  let ψ : ℕ → Space n × ℝ → ℝ := fun j => (O j).function
  let ψK : Space n × ℝ → ℝ := d.compactSet.indicator (fun _ => d.height)
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hsupplier (j : ℕ) :=
    exists_bounded_weakSupersolution_eq_balayage hn p hp d.domain d.bottom (O j)
  choose u hUeq _hSuper hWeak hnonneg hupper using hsupplier
  have hrawExists (j : ℕ) :
      ∃ G : Space n × ℝ → HilbertVec n,
        IsWeakSupersolutionWith p U (u j) G := by
    exact (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hU (u j)).mp (hWeak j)
  choose G hG using hrawExists
  have hψbounds (j : ℕ) (z : Space n × ℝ) :
      0 ≤ ψ j z ∧ ψ j z ≤ d.height := (hprops j).2.2.2.2 z
  have hψplateau (j : ℕ) (z : Space n × ℝ) (hz : z ∈ d.compactSet) :
      ψ j z = d.height := by
    have hz' : z ∈ {y | ψ j y = d.height} :=
      interior_subset ((hprops j).2.2.2.1 hz)
    exact hz'
  have hKleU : d.compactSet ⊆ U := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    rcases d.subset hz with ⟨hspace, htime⟩
    exact ⟨hspace, htime.1⟩
  have hOuter := antitone_pointwiseReduction_and_iInf_eq_of_outer_approximation U hU d.compactSet d.height
    d.height_pos (p := p) ψ hψbounds hψplateau hanti hnear hKleU
  have hRedAnti := hOuter.1
  have hRedEq := hOuter.2
  have hEnv j := Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
    hn p hp U hU d.height d.height_pos.le (ψ j) (fun z hz =>
      ⟨(hψbounds j z).1, (hψbounds j z).2⟩)
  have hRedBridge j := Obstacle.Internal.Comparison.bounded_reduction_source
    p U hU d.height d.height_pos.le (ψ j) (fun z hz => hψbounds j z)
  have hReg j := Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
    p U hU d.height d.height_pos.le (ψ j) (fun z hz => hψbounds j z)
  have hCompactBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ ψK z ∧ ψK z ≤ d.height := by
    by_cases hzK : z ∈ d.compactSet
    · simp [ψK, hzK, d.height_pos.le]
    · simp [ψK, hzK, d.height_pos.le]
  have hEnvK := Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
    hn p hp U hU d.height d.height_pos.le ψK hCompactBounds
  have hRedBridgeK := Obstacle.Internal.Comparison.bounded_reduction_source
    p U hU d.height d.height_pos.le ψK hCompactBounds
  have hRegK := Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
    p U hU d.height d.height_pos.le ψK hCompactBounds
  have hPjEq (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      (u j z : EReal) = boundedBalayage p U (ψ j) d.height z := by
    have hsource := hUeq j ⟨z, hz⟩
    change (u j z : EReal) = GeneralReference.balayage p d.domain d.bottom
      (O j) ⟨z, hz⟩ at hsource
    calc
      (u j z : EReal) = GeneralReference.balayage p d.domain d.bottom
          (O j) ⟨z, hz⟩ := hsource
      _ = Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U (ψ j)) z := rfl
      _ = boundedBalayage p U (ψ j) d.height z := (hReg j z hz).symm
  have hPjLowerReg (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      (u j z : EReal) = Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U (ψ j)) z := by
    calc
      (u j z : EReal) = boundedBalayage p U (ψ j) d.height z := hPjEq j z hz
      _ = Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U (ψ j)) z := hReg j z hz
  have hPjBounds (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ u j z ∧ u j z ≤ d.height := by
    have hb := hnonneg j ⟨z, hz⟩
    have hu := hupper j d.height (fun y => (hψbounds j y).2) ⟨z, hz⟩
    exact ⟨hb, hu⟩
  have hPjAnti (z : Space n × ℝ) (hz : z ∈ U) :
      Antitone (fun j => Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U (ψ j)) z) := by
    intro i j hij
    apply Analysis.Comparison.lowerRegularization_mono_on
    intro y hy
    exact hRedAnti y hy hij
  have hRawNonneg (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    change 0 ≤ ⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  have hRawTendsto (z : Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z)
        atTop (𝓝 (Supersolutions.Comparison.pointwiseReduction p U ψK z)) := by
    have hbelow : BddBelow (Set.range fun j =>
        Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hRawNonneg j z hz
    have hlim := tendsto_atTop_ciInf (hRedAnti z hz) hbelow
    rw [hRedEq z hz] at hlim
    exact hlim
  have hUopenMeas : MeasurableSet U := hU.measurableSet
  have hAEall : ∀ᵐ z ∂volume.restrict U, ∀ j,
      (u j z : EReal) = Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hEnv j |>.2.1, ae_restrict_mem hUopenMeas] with z henv hz
    calc
      (u j z : EReal) = boundedBalayage p U (ψ j) d.height z := hPjEq j z hz
      _ = Obstacle.Comparison.boundedPointwiseReduction p U (ψ j) d.height z := henv
      _ = Supersolutions.Comparison.pointwiseReduction p U (ψ j) z :=
        (hRedBridge j).2.2.1 z hz
  have hAEcompact : ∀ᵐ z ∂volume.restrict U,
      boundedBalayage p U ψK d.height z =
        Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    filter_upwards [hEnvK.2.1, ae_restrict_mem hUopenMeas] with z henv hz
    calc
      boundedBalayage p U ψK d.height z =
          Obstacle.Comparison.boundedPointwiseReduction p U ψK d.height z := henv
      _ = Supersolutions.Comparison.pointwiseReduction p U ψK z :=
        (hRedBridgeK).2.2.1 z hz
  have hLimitAE : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => (u j z : EReal)) atTop
        (𝓝 (Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U ψK) z)) := by
    filter_upwards [hAEall, hAEcompact, ae_restrict_mem hUopenMeas] with z hseq hcompact hz
    have hseq' : (fun j => (u j z : EReal)) =ᶠ[atTop]
        (fun j => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) :=
      Filter.Eventually.of_forall hseq
    have h := (hRawTendsto z hz).congr' hseq'.symm
    have htargetEq :
        Supersolutions.Comparison.pointwiseReduction p U ψK z =
          Analysis.Comparison.lowerRegularization U
            (Supersolutions.Comparison.pointwiseReduction p U ψK) z :=
      hcompact.symm.trans (hRegK z hz)
    rw [htargetEq] at h
    exact h
  refine ⟨u, G, hG, ?_, hPjBounds, hPjAnti, hLimitAE⟩
  intro j z hz
  exact hPjLowerReg j z hz

private theorem tendsto_integral_obstacleMeasure_of_outer_approximation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (O : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (hprops : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (O j).function ∧
      HasCompactSupport (O j).function ∧
      tsupport (O j).function ⊆
        GeneralReference.continuation d.domain d.bottom ∧
      d.compactSet ⊆ interior {z | (O j).function z = d.height} ∧
      ∀ z, 0 ≤ (O j).function z ∧ (O j).function z ≤ d.height)
    (hKsupport : ∀ j, d.compactSet ⊆ tsupport (O j).function)
    (hanti : ∀ z, Antitone (fun j => (O j).function z))
    (hnear : ∀ V : Set (Space n × ℝ), IsOpen V → d.compactSet ⊆ V →
      ∀ᶠ j in atTop, tsupport (O j).function ⊆ V) :
    ∀ f : C_c(GeneralReference.continuation d.domain d.bottom, ℝ),
      Tendsto
        (fun j => ∫ z : GeneralReference.continuation d.domain d.bottom,
          f z ∂GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j))
        atTop
        (𝓝 (∫ z : GeneralReference.continuation d.domain d.bottom,
          f z ∂GeneralReference.continuationMeasure hn p hp d)) := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation d.domain d.bottom
  obtain ⟨u, G, hweak, hUeq, hbounds, _hredanti, hLimitAE⟩ :=
    exists_weakSupersolution_family_of_outer_approximation hn p hp d O hprops hKsupport hanti hnear
  have hU : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hpotentialEq (j : ℕ) (z : U) :
      (u j z.val : EReal) = GeneralReference.balayage p d.domain d.bottom (O j) z := by
    change (u j z.val : EReal) = Analysis.Comparison.lowerRegularization U
      (Supersolutions.Comparison.pointwiseReduction p U (O j).function) z.val
    exact hUeq j z.val z.property
  let ν : ℕ → Measure U := fun j =>
    GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)
  let μ : Measure U := GeneralReference.continuationMeasure hn p hp d
  have hνPotential (j : ℕ) :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p d.domain d.bottom (O j)) (ν j) := by
    apply (GeneralReference.obstacleMeasure_characterization hn p hp d.domain d.bottom
      (O j) (ν j)).2
    rfl
  have hνRiesz (j : ℕ) : IsRieszMeasure p U (u j) (ν j) := by
    obtain ⟨_, v, hv, hRiesz⟩ := hνPotential j
    have hEq : EqOn v (u j) U := by
      intro z hz
      apply EReal.coe_injective
      calc
        (v z : EReal) = GeneralReference.balayage p d.domain d.bottom (O j)
            ⟨z, hz⟩ := hv ⟨z, hz⟩
        _ = (u j z : EReal) := (hpotentialEq j ⟨z, hz⟩).symm
    exact PParabolic.IsRieszMeasure.congr_on p U hU v (u j) hEq (ν j) hRiesz
  have hμPotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d)) μ := by
    apply (GeneralReference.continuationMeasure_characterization hn p hp d μ).2
    rfl
  obtain ⟨_, v, hv, hμRiesz⟩ := hμPotential
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => u j z) atTop (𝓝 (v z)) := by
    filter_upwards [hLimitAE, ae_restrict_mem hU.measurableSet] with z hz hzU
    apply (EReal.tendsto_coe).mp
    rw [hv ⟨z, hzU⟩]
    simpa [GeneralReference.balayage, GeneralReference.compactObstacle, U] using hz
  have hbound : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ lower upper : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K,
        lower ≤ u j z ∧ u j z ≤ upper := by
    intro K hK hKU
    refine ⟨0, d.height, ?_⟩
    intro j
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hbounds j z (hKU hz)
  obtain ⟨_, _, _, _, _, _, hvague⟩ :=
    PParabolic.Capacity.Internal.tendsto_vaguely_of_local_ae_limit hn hp U hU u G v hweak hbound hlim μ ν hμRiesz
      (fun j => hνRiesz j)
  simpa only [ν, μ] using hvague

/-- (manuscript, `subsec:capacity-foundations`): For a supplied outer-obstacle
family and its common compact support, prove support localization and the total
mass limit for those exact obstacle measures. The family hypotheses are the
geometry and approximation outputs. -/
theorem tendsto_obstacleMeasure_mass_of_outer_approximation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (O : ℕ → GeneralReference.ObstacleDatum d.domain d.bottom)
    (N : Set (Space n × ℝ))
    (hN : IsCompact N)
    (hNU : N ⊆ GeneralReference.continuation d.domain d.bottom)
    (hprops : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (O j).function ∧
      HasCompactSupport (O j).function ∧ tsupport (O j).function ⊆ N ∧
      d.compactSet ⊆ interior {z | (O j).function z = d.height} ∧
      ∀ z, 0 ≤ (O j).function z ∧ (O j).function z ≤ d.height)
    (hKsupport : ∀ j, d.compactSet ⊆ tsupport (O j).function)
    (hanti : ∀ z, Antitone (fun j => (O j).function z))
    (hnear : ∀ V : Set (Space n × ℝ), IsOpen V → d.compactSet ⊆ V →
      ∀ᶠ j in atTop, tsupport (O j).function ⊆ V) :
    let U := GeneralReference.continuation d.domain d.bottom
    ∃ χ : Analysis.smoothTestSubmodule U,
      (∀ j, (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)).support ⊆
        Subtype.val ⁻¹' tsupport (O j).function) ∧
      (∀ j, (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)).support ⊆
        Subtype.val ⁻¹' N) ∧
      (∀ z : U, z.val ∈ N → χ.val z.val = 1) ∧
      (∀ j, ENNReal.ofReal
        (∫ z : U, χ.val z.val ∂GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)) =
          (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)) univ) ∧
      ENNReal.ofReal
        (∫ z : U, χ.val z.val ∂GeneralReference.continuationMeasure hn p hp d) =
          (GeneralReference.continuationMeasure hn p hp d) univ ∧
      (∀ j, (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)) univ < ⊤) ∧
      (GeneralReference.continuationMeasure hn p hp d) univ < ⊤ ∧
      Tendsto
        (fun j => (GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)) univ)
        atTop (𝓝 ((GeneralReference.continuationMeasure hn p hp d) univ)) ∧
      GeneralReference.parabolicCapacity hn p hp d =
        (GeneralReference.continuationMeasure hn p hp d) univ := by
  classical
  dsimp only
  let U := GeneralReference.continuation d.domain d.bottom
  have hpropsU (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (O j).function ∧
      HasCompactSupport (O j).function ∧
      tsupport (O j).function ⊆ U ∧
      d.compactSet ⊆ interior {z | (O j).function z = d.height} ∧
      ∀ z, 0 ≤ (O j).function z ∧ (O j).function z ≤ d.height := by
    exact ⟨(hprops j).1, (hprops j).2.1,
      (hprops j).2.2.1.trans hNU, (hprops j).2.2.2.1,
      (hprops j).2.2.2.2⟩

  let μi : ℕ → Measure U := fun j =>
    GeneralReference.obstacleMeasure hn p hp d.domain d.bottom (O j)
  let μ : Measure U := GeneralReference.continuationMeasure hn p hp d

  have hsource (j : ℕ) :
      (μi j).support ⊆ {z : U | z.val ∈ tsupport (O j).function} := by
    have hs := (obstacleMeasure_support_subset_tsupport hn p hp d.domain d.bottom (O j)).2
    simpa [μi] using hs

  have hSsource (j : ℕ) :
      (μi j).support ⊆ (Subtype.val ⁻¹' N : Set U) := by
    intro z hz
    exact (hprops j).2.2.1 (hsource j hz)

  have hScompact : IsCompact (Subtype.val ⁻¹' N : Set U) := by
    exact (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hN
      (by
        simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hNU)

  have hObstaclePotential (j : ℕ) :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p d.domain d.bottom (O j)) (μi j) := by
    apply (GeneralReference.obstacleMeasure_characterization hn p hp d.domain d.bottom
      (O j) (μi j)).2
    rfl
  have hObstacleLoc (j : ℕ) : IsLocallyFiniteMeasure (μi j) := by
    obtain ⟨_, _, _, hRiesz⟩ := hObstaclePotential j
    exact hRiesz.1
  have hObstacleRegular (j : ℕ) : Measure.Regular (μi j) := by
    obtain ⟨_, _, _, hRiesz⟩ := hObstaclePotential j
    exact hRiesz.2.1

  have hContinuationPotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d)) μ := by
    apply (GeneralReference.continuationMeasure_characterization hn p hp d μ).2
    rfl
  have hContinuationLoc : IsLocallyFiniteMeasure μ := by
    obtain ⟨_, _, _, hRiesz⟩ := hContinuationPotential
    exact hRiesz.1
  have hContinuationRegular : Measure.Regular μ := by
    obtain ⟨_, _, _, hRiesz⟩ := hContinuationPotential
    exact hRiesz.2.1

  have hvague := tendsto_integral_obstacleMeasure_of_outer_approximation hn p hp d O hpropsU hKsupport hanti hnear
  have hweakSmooth :
      ∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z : U, φ.val z.val ∂μi j) atTop
          (𝓝 (∫ z : U, φ.val z.val ∂μ)) := by
    intro φ
    simpa only [Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using
      hvague (Analysis.Internal.PotentialTheory.restrictSmoothTest φ)

  obtain ⟨_, _, hfiniteSeq, hfiniteLimit, hmassTendsto,
      χ, hχone, hχmassSeq, hχmassLimit⟩ :=
    @Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      n U (by
        change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
        exact d.domain.geometry.1.prod isOpen_Ioi)
      μi μ hObstacleRegular hContinuationRegular hObstacleLoc hContinuationLoc
      (Subtype.val ⁻¹' N) hScompact hSsource hweakSmooth

  obtain ⟨hμK, _, _, hcapacityK, _⟩ := continuationMeasure_univ_eq_capacity_and_lt_top hn p hp d
  have hcapacityTotal : GeneralReference.parabolicCapacity hn p hp d = μ univ := by
    calc
      GeneralReference.parabolicCapacity hn p hp d = μ (Subtype.val ⁻¹' d.compactSet) :=
        hcapacityK
      _ = μ univ := hμK.symm

  refine ⟨χ, hsource, hSsource, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hχone z hz
  · simpa only [μi] using hχmassSeq
  · simpa only [μ] using hχmassLimit
  · simpa only [μi] using hfiniteSeq
  · simpa only [μ] using hfiniteLimit
  · simpa only [μi, μ] using hmassTendsto
  · simpa only [μ] using hcapacityTotal


end PParabolic.GeneralReference

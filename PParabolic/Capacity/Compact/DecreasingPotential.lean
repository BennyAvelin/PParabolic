/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ContinuationPotential
import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Capacity.UnitHeightDatum
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.Obstacle.Reduction.BoundedReduction
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Decreasing compact-set limits for continuation potentials. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.GeneralReference

private theorem compact_sequence_eventually_subset_open {n : ℕ}
    (Kj : ℕ → Set (Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hdec : Antitone Kj) (S : Set (Space n × ℝ)) (hS : IsCompact S)
    (hsub : ∀ j, Kj j ⊆ S) (O : Set (Space n × ℝ)) (hO : IsOpen O)
    (hKO : (⋂ j, Kj j) ⊆ O) :
    ∃ N : ℕ, ∀ j, N ≤ j → Kj j ⊆ O := by
  classical
  let T : Set (Space n × ℝ) := S \ O
  have hTclosed : IsClosed T := by
    dsimp [T]
    exact hS.isClosed.inter hO.isClosed_compl
  have hTcompact : IsCompact T := hS.of_isClosed_subset hTclosed Set.sdiff_subset
  have hcover : T ⊆ ⋃ i, (Kj i)ᶜ := by
    intro z hz
    have hznot : z ∉ ⋂ j, Kj j := by
      intro hzK
      exact hz.2 (hKO hzK)
    obtain ⟨i, hi⟩ := not_forall.mp (by simpa only [Set.mem_iInter] using hznot)
    exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩
  obtain ⟨I, hI⟩ := hTcompact.elim_finite_subcover
    (fun i => (Kj i)ᶜ) (fun i => (hKj i).isClosed.isOpen_compl) hcover
  refine ⟨I.sup id, ?_⟩
  intro j hNj z hzj
  by_cases hzO : z ∈ O
  · exact hzO
  · have hzT : z ∈ T := ⟨hsub j hzj, hzO⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hzT)
    obtain ⟨hiI, hiz⟩ := Set.mem_iUnion.mp hi
    have hnoti : z ∉ Kj i := by simpa using hiz
    have hij : i ≤ j := (Finset.le_sup (f := id) hiI).trans hNj
    exact False.elim (hnoti (hdec hij hzj))

private theorem raw_outer_infimum {n : ℕ} {p : Exponent}
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (a : ℝ) (ha : 0 < a)
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψplateau : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
      ∃ N : ℕ, ∀ j, N ≤ j → tsupport (ψ j) ⊆ O)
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
    · simp only [ψK, Set.indicator_of_mem hzK]
      exact le_of_eq (hψplateau j z hzK).symm
    · simp only [ψK, Set.indicator_of_notMem hzK]
      exact (hψbounds j z).1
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
    exact iInf_le_of_le ⟨v.val, hvK⟩ le_rfl
  have hAntitone (z : Space n × ℝ) (hz : z ∈ U) : Antitone (fun j => R j z) := by
    intro i j hij
    change Supersolutions.Comparison.pointwiseReduction p U (ψ j) z ≤
      Supersolutions.Comparison.pointwiseReduction p U (ψ i) z
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z) ≤ _
    apply le_iInf
    intro v
    have hvj : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
      refine ⟨v.property.1, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hψanti y hij)).trans (v.property.2 y hy).2⟩
    exact iInf_le_of_le ⟨v.val, hvj⟩ le_rfl
  have hWleShift (v : Supersolutions.Comparison.pointwiseMajorants p U ψK)
      (δ : ℝ) (hδ : 0 < δ) (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) ≤ v.val z + (δ : EReal) := by
    let O : Set (Space n × ℝ) :=
      U ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hstrict : {x | ((a - δ : ℝ) : EReal) < v.val x} ∈ 𝓝[U] y :=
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
    obtain ⟨N, hN⟩ := hnear O hO hKO
    have hshiftSuper : IsSuperparabolic p U
        (fun y => min (v.val y) (a : EReal) + (δ : EReal)) :=
      PParabolic.IsSuperparabolic.min_const_add_const hU ha.le v.val v.property.1
        (fun y hy => (v.property.2 y hy).1)
    have hshiftObstacle (j : ℕ) (hj : N ≤ j) (y : Space n × ℝ) (hy : y ∈ U) :
        (ψ j y : EReal) ≤ min (v.val y) (a : EReal) + (δ : EReal) := by
      by_cases hs : y ∈ tsupport (ψ j)
      · have hyO := hN j hj hs
        have hltMin : ((a - δ : ℝ) : EReal) < min (v.val y) (a : EReal) :=
          lt_min hyO.2 (EReal.coe_lt_coe_iff.mpr (by linarith))
        have hminBounds :
            0 ≤ min (v.val y) (a : EReal) ∧ min (v.val y) (a : EReal) ≤ (a : EReal) :=
          ⟨le_min (v.property.2 y hy).1 (EReal.coe_le_coe_iff.mpr ha.le), min_le_right _ _⟩
        have hminCoe :
            ((min (v.val y) (a : EReal)).toReal : EReal) = min (v.val y) (a : EReal) :=
          EReal.coe_toReal
            (ne_top_of_le_ne_top (EReal.coe_ne_top a) hminBounds.2)
            (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hminBounds.1))
        have hltReal : a - δ < (min (v.val y) (a : EReal)).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hminCoe]
          exact hltMin
        have hsum : min (v.val y) (a : EReal) + (δ : EReal) =
            (((min (v.val y) (a : EReal)).toReal + δ : ℝ) : EReal) := by
          rw [EReal.coe_add, hminCoe]
        rw [hsum]
        exact EReal.coe_le_coe_iff.mpr (by linarith [((hψbounds j y).2)])
      · have hzero : ψ j y = 0 := image_eq_zero_of_notMem_tsupport hs
        rw [hzero]
        exact add_nonneg (le_min (v.property.2 y hy).1
          (EReal.coe_le_coe_iff.mpr ha.le)) (EReal.coe_le_coe_iff.mpr hδ.le)
    have hshiftMajorant (j : ℕ) (hj : N ≤ j) :
        (fun y => min (v.val y) (a : EReal) + (δ : EReal)) ∈
          Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
      refine ⟨hshiftSuper, ?_⟩
      intro y hy
      refine ⟨add_nonneg
        (le_min (v.property.2 y hy).1 (EReal.coe_le_coe_iff.mpr ha.le))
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

/-- For a decreasing compact sequence in one reference cylinder, its fixed
unit-height continuation-potential witnesses converge almost everywhere to
the literal potential of the intersection after Euclidean lower regularization. -/

theorem continuationPotential_iInter_of_antitone {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n)
    (Kj : ℕ → Set (Space n × ℝ))
    (hKcompact : ∀ j, IsCompact (Kj j))
    (hKanti : Antitone Kj)
    (hK0subset : Kj 0 ⊆ GeneralReference.cylinder Q) :
    let U := GeneralReference.continuation Q.domain Q.bottom
    ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      Tendsto
        (fun j => (GeneralReference.continuationPotential hn p hp
          (PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q (Kj j) (hKcompact j)
            ((hKanti (Nat.zero_le j)).trans hK0subset)) ⟨z, hz⟩ : EReal))
        atTop
        (𝓝 ((GeneralReference.continuationPotential hn p hp
          (PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q (⋂ j, Kj j)
            ((hKcompact 0).of_isClosed_subset
              (isClosed_iInter fun j => (hKcompact j).isClosed) (iInter_subset Kj 0))
            ((iInter_subset Kj 0).trans hK0subset)) ⟨z, hz⟩ : EReal))) := by
  classical
  dsimp
  let U : Set (Space n × ℝ) := GeneralReference.continuation Q.domain Q.bottom
  let K : Set (Space n × ℝ) := ⋂ j, Kj j
  let ψ : ℕ → Space n × ℝ → ℝ := fun j => (Kj j).indicator (fun _ => (1 : ℝ))
  let ψK : Space n × ℝ → ℝ := K.indicator (fun _ => (1 : ℝ))
  let dj : ℕ → GeneralReference.CapacityDatum n := fun j =>
    PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q (Kj j) (hKcompact j)
      ((hKanti (Nat.zero_le j)).trans hK0subset)
  let dK : GeneralReference.CapacityDatum n :=
    PParabolic.GeneralReference.CapacityDatum.ofCompactUnitHeight Q K
      ((hKcompact 0).of_isClosed_subset
        (isClosed_iInter fun j => (hKcompact j).isClosed) (iInter_subset Kj 0))
      ((iInter_subset Kj 0).trans hK0subset)
  have hU : IsOpen U := by
    dsimp [U]
    change IsOpen (Q.domain.carrier ×ˢ Ioi Q.bottom)
    exact Q.domain.geometry.1.prod isOpen_Ioi
  have hKsubU : K ⊆ U := by
    intro z hz
    change z.1 ∈ Q.domain.carrier ∧ Q.bottom < z.2
    have hz0 : z ∈ Kj 0 := iInter_subset Kj 0 hz
    rcases hK0subset hz0 with ⟨hzspace, hztime⟩
    exact ⟨hzspace, hztime.1⟩
  have hψbounds (j : ℕ) (z : Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ 1 := by
    by_cases hz : z ∈ Kj j <;> simp [ψ, hz]
  have hψplateau (j : ℕ) (z : Space n × ℝ) (hz : z ∈ K) : ψ j z = 1 := by
    have hzj : z ∈ Kj j := by
      change z ∈ ⋂ j, Kj j at hz
      exact Set.mem_iInter.mp hz j
    simp [ψ, hzj]
  have hψanti (z : Space n × ℝ) : Antitone (fun j => ψ j z) := by
    intro i j hij
    by_cases hzi : z ∈ Kj i
    · have hzj : z ∈ Kj j → z ∈ Kj i := fun hz => (hKanti hij) hz
      by_cases hzi' : z ∈ Kj j
      · simp [ψ, hzi, hzi']
      · simp [ψ, hzi, hzi']
    · have hzj : z ∉ Kj j := fun hzj => hzi ((hKanti hij) hzj)
      simp [ψ, hzi, hzj]
  have hKsupport (j : ℕ) : tsupport (ψ j) ⊆ Kj j := by
    change closure (Function.support (ψ j)) ⊆ Kj j
    exact closure_minimal Set.support_indicator_subset (hKcompact j).isClosed
  have hnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
      ∃ N : ℕ, ∀ j, N ≤ j → tsupport (ψ j) ⊆ O := by
    intro O hO hKO
    obtain ⟨N, hN⟩ := compact_sequence_eventually_subset_open
      Kj hKcompact hKanti (Kj 0) (hKcompact 0)
      (fun j => hKanti (Nat.zero_le j)) O hO hKO
    refine ⟨N, ?_⟩
    intro j hj
    exact (hKsupport j).trans (hN j hj)
  have hRaw := raw_outer_infimum (p := p) U hU K 1 one_pos ψ hψbounds
    hψplateau hψanti hnear hKsubU
  have hRawAnti := hRaw.1
  have hRawEq := hRaw.2
  have hCompactBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ ψK z ∧ ψK z ≤ 1 := by
    by_cases hzk : z ∈ K <;> simp [ψK, hzk]
  have hEnv (j : ℕ) := Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
    hn p hp U hU 1 (by norm_num) (ψ j)
      (fun z hz => ⟨(hψbounds j z).1, (hψbounds j z).2⟩)
  have hBridge (j : ℕ) := Obstacle.Internal.Comparison.bounded_reduction_source
    p U hU 1 (by norm_num) (ψ j) (fun z hz => hψbounds j z)
  have hReg (j : ℕ) := Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
    p U hU 1 (by norm_num) (ψ j) (fun z hz => hψbounds j z)
  have hEnvK := Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
    hn p hp U hU 1 (by norm_num) ψK hCompactBounds
  have hBridgeK := Obstacle.Internal.Comparison.bounded_reduction_source
    p U hU 1 (by norm_num) ψK hCompactBounds
  have hRegK := Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
    p U hU 1 (by norm_num) ψK hCompactBounds
  have hC1 (j : ℕ) :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp Q.domain Q.bottom
      (GeneralReference.compactObstacle (dj j))
  choose u hu _hSuper _hWeak _hnonneg _hupper using hC1
  have hchar (j : ℕ) :
      ∀ z : GeneralReference.continuation Q.domain Q.bottom,
        (GeneralReference.continuationPotential hn p hp (dj j) z : EReal) =
          GeneralReference.balayage p Q.domain Q.bottom
            (GeneralReference.compactObstacle (dj j)) z := by
    exact (PParabolic.GeneralReference.continuationPotential_characterization
      hn p hp (dj j) (GeneralReference.continuationPotential hn p hp (dj j))).mpr rfl
  have huEqPotential (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      u j z = GeneralReference.continuationPotential hn p hp (dj j) ⟨z, hz⟩ := by
    apply EReal.coe_injective
    calc
      (u j z : EReal) =
          GeneralReference.balayage p Q.domain Q.bottom
            (GeneralReference.compactObstacle (dj j)) ⟨z, hz⟩ := hu j ⟨z, hz⟩
      _ = (GeneralReference.continuationPotential hn p hp (dj j) ⟨z, hz⟩ : EReal) :=
        (hchar j ⟨z, hz⟩).symm
  have hPotentialAE (j : ℕ) : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z ∈ U,
        (GeneralReference.continuationPotential hn p hp (dj j) ⟨z, hz⟩ : EReal) =
          Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    filter_upwards [hEnv j |>.2.1, ae_restrict_mem hU.measurableSet] with z henv _
    intro hz
    calc
      (GeneralReference.continuationPotential hn p hp (dj j) ⟨z, hz⟩ : EReal) =
          (u j z : EReal) :=
            congrArg (fun x : ℝ => (x : EReal)) (huEqPotential j z hz).symm
      _ = GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle (dj j)) ⟨z, hz⟩ := hu j ⟨z, hz⟩
      _ = boundedBalayage p U (ψ j) 1 z := by
        rw [hReg j z hz]
        rfl
      _ = Obstacle.Comparison.boundedPointwiseReduction p U (ψ j) 1 z := henv
      _ = Supersolutions.Comparison.pointwiseReduction p U (ψ j) z :=
        (hBridge j).2.2.1 z hz
  have hC1K := PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp Q.domain Q.bottom
    (GeneralReference.compactObstacle dK)
  obtain ⟨uK, huK, _hSuperK, _hWeakK, _hnonnegK, _hupperK⟩ := hC1K
  have hcharK :
      ∀ z : GeneralReference.continuation Q.domain Q.bottom,
        (GeneralReference.continuationPotential hn p hp dK z : EReal) =
          GeneralReference.balayage p Q.domain Q.bottom
            (GeneralReference.compactObstacle dK) z := by
    exact (PParabolic.GeneralReference.continuationPotential_characterization
      hn p hp dK (GeneralReference.continuationPotential hn p hp dK)).mpr rfl
  have huKEqPotential (z : Space n × ℝ) (hz : z ∈ U) :
      uK z = GeneralReference.continuationPotential hn p hp dK ⟨z, hz⟩ := by
    apply EReal.coe_injective
    calc
      (uK z : EReal) = GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle dK) ⟨z, hz⟩ := huK ⟨z, hz⟩
      _ = (GeneralReference.continuationPotential hn p hp dK ⟨z, hz⟩ : EReal) :=
        (hcharK ⟨z, hz⟩).symm
  have hPotentialKAE : ∀ᵐ z ∂volume.restrict U,
      ∀ hz : z ∈ U,
        (GeneralReference.continuationPotential hn p hp dK ⟨z, hz⟩ : EReal) =
          Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    filter_upwards [hEnvK.2.1, ae_restrict_mem hU.measurableSet] with z henv _
    intro hz
    calc
      (GeneralReference.continuationPotential hn p hp dK ⟨z, hz⟩ : EReal) =
          (uK z : EReal) :=
            congrArg (fun x : ℝ => (x : EReal)) (huKEqPotential z hz).symm
      _ = GeneralReference.balayage p Q.domain Q.bottom
          (GeneralReference.compactObstacle dK) ⟨z, hz⟩ := huK ⟨z, hz⟩
      _ = boundedBalayage p U ψK 1 z := by
        rw [hRegK z hz]
        rfl
      _ = Obstacle.Comparison.boundedPointwiseReduction p U ψK 1 z := henv
      _ = Supersolutions.Comparison.pointwiseReduction p U ψK z := hBridgeK.2.2.1 z hz
  have hRawTendsto (z : Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z)
        atTop (𝓝 (Supersolutions.Comparison.pointwiseReduction p U ψK z)) := by
    have hbelow : BddBelow (Set.range fun j =>
        Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j, rfl⟩
      change 0 ≤ ⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z
      apply le_iInf
      intro v
      exact (v.property.2 z hz).1
    have h := tendsto_atTop_ciInf (hRawAnti z hz) hbelow
    rw [hRawEq z hz] at h
    exact h
  have hAEall : ∀ᵐ z ∂volume.restrict U,
      ∀ j, ∀ hz : z ∈ U,
        (GeneralReference.continuationPotential hn p hp (dj j) ⟨z, hz⟩ : EReal) =
          Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    rw [ae_all_iff]
    intro j
    exact hPotentialAE j
  filter_upwards [hAEall, hPotentialKAE] with z hSeq hTarget
  intro hz
  have hSeq' : (fun j =>
      (GeneralReference.continuationPotential hn p hp (dj j) ⟨z, hz⟩ : EReal)) =ᶠ[atTop]
      (fun j => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) :=
    Filter.Eventually.of_forall (fun j => hSeq j hz)
  have h := (hRawTendsto z hz).congr' hSeq'.symm
  have htargetEq :
      Supersolutions.Comparison.pointwiseReduction p U ψK z =
        (GeneralReference.continuationPotential hn p hp dK ⟨z, hz⟩ : EReal) := (hTarget hz).symm
  rw [htargetEq] at h
  exact h

end PParabolic.GeneralReference

end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.FiniteUnionCapacitySaturation
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame
import PParabolic.GeneralReference.Geometry.IsReferenceDomainEuclideanBall.Proof
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.OfBall

/-!  Inner selection, using the fixed reception frame. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped BigOperators Topology

namespace PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

private theorem diverges_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
  classical
  unfold Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro hdiv hsum
    apply hdiv
    refine ⟨∑' j, f j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsum.sum_le_tsum _ (fun i _ => hf i)
  · intro hsum hbounded
    obtain ⟨C, hC⟩ := hbounded
    apply hsum
    apply summable_of_sum_range_le hf (c := f 0 + C)
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
    have hn : 0 ∉ Finset.Icc 1 N := by simp
    rw [Finset.sum_insert hn] at hle
    exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))

/-- (manuscript, `prop:saturation`): Choose an inner ball, use the one fixed 
reception frame to obtain the saturation selection, and expose that selection
as a nonempty finite set with a globally positive increment sequence. -/
theorem inner_selection {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ)
    (a H : ℝ) (ha : 0 < a) (hH : a < H)
    (Q : GeneralReference.ReferenceCylinder n)
    (h0Q : (0 : Space n × ℝ) ∈ GeneralReference.cylinder Q) :
    let F := tc_c79_selected_frame hn p hp
    let T : IntrinsicData n p :=
      ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero, F.hL, F.hCstar, F.hLsing⟩
    Analysis.Internal.Selection.DivergesNonnegativeSeries
        (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) →
    ∀ J₀ : ℕ,
      ∃ (d τ : ℝ), 0 < d ∧ 0 < τ ∧
        euclideanBall (n := n) d ×ˢ Ioo (-τ) τ ⊆ GeneralReference.cylinder Q ∧
        ∃ (I : Finset ℕ) (q : ℕ → ℝ),
          ∃ hq : ∀ j, 0 < q j, I.Nonempty ∧
          let data : ℕ → CapacityDatum n := fun j =>
            Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
          let K : Set (Space n × ℝ) := ⋃ j ∈ I, (data j).compactSet
          (∀ j ∈ I,
            J₀ ≤ j ∧ q j ∈ Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
              hn p hp T a ha j) ∧
          IsCompact K ∧ K ⊆ Θᶜ ∧
          K ⊆ (euclideanBall (n := n) d ×ˢ Ioo (-τ) τ) ∩
            {z : Space n × ℝ | z.2 < 0} ∧
          ∃ (dBall : CapacityDatum n),
            dBall.radius = d ∧ dBall.bottom = -τ ∧ dBall.top = τ ∧
              dBall.height = H ∧ dBall.compactSet = K ∧
              ∃ (dReference : GeneralReference.CapacityDatum n),
                dReference = GeneralReference.ofBall dBall ∧
                ∃ O : Set (Space n × ℝ), IsOpen O ∧ (0 : Space n × ℝ) ∈ O ∧
                  O ⊆ euclideanBall (n := n) d ×ˢ Ioo (-τ) τ ∧ Disjoint O K ∧
                  (∀ z ∈ O, (H - a : EReal) ≤
                    balayage p d (-τ) (K.indicator (fun _ => H)) z) ∧
                  ContinuousOn (fun z => balayage p d (-τ) (K.indicator (fun _ => H)) z) O := by
  dsimp only
  intro hdiv J₀
  let F := tc_c79_selected_frame hn p hp
  let T : IntrinsicData n p :=
    ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero, F.hL, F.hCstar, F.hLsing⟩
  have h0Q' : (0 : Space n) ∈ Q.domain.carrier ∧ Q.bottom < 0 ∧ 0 < Q.top := by
    simpa [GeneralReference.cylinder, PParabolic.spaceTimeCylinder] using h0Q
  let U : Set (HilbertVec n) := (HilbertVec.toVec) ⁻¹' Q.domain.carrier
  have hUopen : IsOpen U := by
    exact Q.domain.geometry.1.preimage (HilbertVec.continuousLinearEquivVec n).continuous
  have h0U : (0 : HilbertVec n) ∈ U := by
    change (0 : Space n) ∈ Q.domain.carrier
    exact h0Q'.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  let d : ℝ := r / 2
  let τ : ℝ := min (-Q.bottom / 2) (Q.top / 2)
  have hd : 0 < d := by dsimp [d]; linarith
  have hτbpos : 0 < -Q.bottom / 2 := by linarith [h0Q'.2.1]
  have hτtpos : 0 < Q.top / 2 := by linarith [h0Q'.2.2]
  have hτ : 0 < τ := by dsimp [τ]; exact lt_min hτbpos hτtpos
  have hτb : τ ≤ -Q.bottom / 2 := by dsimp [τ]; exact min_le_left _ _
  have hτt : τ ≤ Q.top / 2 := by dsimp [τ]; exact min_le_right _ _
  have hballSubset : euclideanBall (n := n) d ⊆ Q.domain.carrier := by
    intro x hx
    have hxlen : spatialLength x < d := hx
    have hxnorm : ‖HilbertVec.ofVec x‖ < r := by
      calc
        ‖HilbertVec.ofVec x‖ = spatialLength x := (Analysis.spatialLength_eq_norm x).symm
        _ < d := hxlen
        _ < r := by dsimp [d]; linarith
    have hxMetric : HilbertVec.ofVec x ∈ Metric.ball (0 : HilbertVec n) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxnorm
    have hxU := hball hxMetric
    change HilbertVec.toVec (HilbertVec.ofVec x) ∈ Q.domain.carrier at hxU
    simpa using hxU
  have htimeSubset : Ioo (-τ) τ ⊆ Ioo Q.bottom Q.top := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, hτb, hτt, h0Q'.2.1, h0Q'.2.2]
  let Qinner : GeneralReference.ReferenceCylinder n :=
    ⟨⟨euclideanBall (n := n) d,
      PParabolic.Internal.TierC.isReferenceDomain_euclideanBall d hd⟩,
      -τ, τ, by linarith⟩
  have hQinner : GeneralReference.cylinder Qinner ⊆ GeneralReference.cylinder Q := by
    intro z hz
    have hz' : z.1 ∈ euclideanBall (n := n) d ∧ -τ < z.2 ∧ z.2 < τ := by
      simpa [GeneralReference.cylinder, Qinner, PParabolic.spaceTimeCylinder] using hz
    change z.1 ∈ Q.domain.carrier ∧ Q.bottom < z.2 ∧ z.2 < Q.top
    exact ⟨hballSubset hz'.1, htimeSubset ⟨hz'.2.1, hz'.2.2⟩⟩
  have hinnerQ : euclideanBall (n := n) d ×ˢ Ioo (-τ) τ ⊆
      GeneralReference.cylinder Q := by
    simpa [GeneralReference.cylinder, Qinner, PParabolic.spaceTimeCylinder] using hQinner
  have hfω : ∀ j, 0 ≤ Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
    intro j
    change 0 ≤ sSup
      (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0})
    have hB : BddAbove
        (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  have hnotSummable := (diverges_iff_not_summable
    (Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) hfω).mp hdiv
  obtain ⟨_, _, _, _, hsat⟩ := PParabolic.capacitaryPotential_finiteUnion_saturation
    hn p hp F.L F.Cstar F.c₀ F.η F.hL F.hCstar F.hLsing F.hc₀ F.hc₀le F.hη F.hη4 F.reception
  obtain ⟨q, N, indices, hq, nstar, hmono, hchoice, hstar, hstarN,
      hKcompactSrc, hKΘSrc, hKregionSrc, hOsrc⟩ :=
    hsat Θ hΘ hbΘ hzero a H d τ ha hH hd hτ hnotSummable J₀
  let dataSrc : Fin N → CapacityDatum n := fun i =>
    Capacity.Sufficiency.intrinsicCapacityData T a ha (indices i) (q (indices i)) (hq i)
  let Ksrc : Set (Space n × ℝ) :=
    ⋃ i : Fin N, if i.val < nstar then (dataSrc i).compactSet else ∅
  let I : Finset ℕ := (Finset.univ.filter (fun i : Fin N => i.val < nstar)).image indices
  let qbar : ℕ → ℝ := fun j => if j ∈ I then q j else 1
  have hNpos : 0 < N := by omega
  let i0 : Fin N := ⟨0, hNpos⟩
  have hnstpos : 0 < nstar := by omega
  have hi0 : i0.val < nstar := by simp [i0]; exact hnstpos
  have hI : I.Nonempty := by
    refine ⟨indices i0, ?_⟩
    exact Finset.mem_image.mpr ⟨i0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, rfl⟩
  have hqbar : ∀ j, 0 < qbar j := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
      have hilt : i.val < nstar := (Finset.mem_filter.mp hi).2
      subst j
      simpa [qbar, hj] using hq i
    · simp [qbar, hj]
  have hIindex (i : Fin N) (hi : i.val < nstar) : indices i ∈ I := by
    exact Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hqbarSelected (j : ℕ) (hj : j ∈ I) : qbar j = q j := by
    simp [qbar, hj]
  have hselected (j : ℕ) (hj : j ∈ I) :
      J₀ ≤ j ∧ qbar j ∈
        Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j := by
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
    have hilt : i.val < nstar := (Finset.mem_filter.mp hi).2
    subst j
    rw [hqbarSelected (indices i) (hIindex i hilt)]
    exact hchoice i
  let data : ℕ → CapacityDatum n := fun j =>
    Capacity.Sufficiency.intrinsicCapacityData T a ha j (qbar j) (hqbar j)
  let K : Set (Space n × ℝ) := ⋃ j ∈ I, (data j).compactSet
  have hdataEq (i : Fin N) (hi : i.val < nstar) : data (indices i) = dataSrc i := by
    dsimp [data, dataSrc]
    simp only [hqbarSelected (indices i) (hIindex i hi)]
  have hKeq : K = Ksrc := by
    classical
    ext z
    simp only [K, Ksrc, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj, hz⟩
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
      have hilt : i.val < nstar := (Finset.mem_filter.mp hi).2
      subst j
      refine ⟨i, ?_⟩
      simp only [if_pos hilt]
      rw [hdataEq i hilt] at hz
      exact hz
    · rintro ⟨i, hz⟩
      by_cases hilt : i.val < nstar
      · refine ⟨indices i, hIindex i hilt, ?_⟩
        rw [hdataEq i hilt]
        simpa only [if_pos hilt] using hz
      · have hzempty : z ∈ (∅ : Set (Space n × ℝ)) := by
          simpa only [if_neg hilt] using hz
        cases hzempty
  have hKcompact : IsCompact K := by rw [hKeq]; exact hKcompactSrc
  have hKΘ : K ⊆ Θᶜ := by rw [hKeq]; exact hKΘSrc
  have hKregion : K ⊆
      (euclideanBall (n := n) d ×ˢ Ioo (-τ) τ) ∩
        {z : Space n × ℝ | z.2 < 0} := by rw [hKeq]; exact hKregionSrc
  have hKcylinder : K ⊆ PParabolic.spaceTimeCylinder
      (euclideanBall (n := n) d) (-τ) τ := by
    intro z hz
    rcases hKregion hz with ⟨⟨hzx, hzt⟩, _⟩
    exact ⟨hzx, hzt.1, hzt.2⟩
  let dBall : CapacityDatum n :=
    { radius := d, bottom := -τ, top := τ, height := H, compactSet := K,
      radius_pos := hd, bottom_lt_top := by linarith, height_pos := lt_trans ha hH,
      isCompact := hKcompact, subset := hKcylinder }
  let dReference : GeneralReference.CapacityDatum n := GeneralReference.ofBall dBall
  rcases hOsrc with ⟨O, hOopen, hO0, hOregion, hOKsrc, hOlowerSrc, hOcontinuousSrc⟩
  have hOK : Disjoint O K := by rw [hKeq]; exact hOKsrc
  have hOlower : ∀ z ∈ O, (H - a : EReal) ≤
      balayage p d (-τ) (K.indicator (fun _ => H)) z := by
    intro z hz
    have heq : K.indicator (fun _ => H) = Ksrc.indicator (fun _ => H) := by
      rw [hKeq]
    rw [heq]
    exact hOlowerSrc z hz
  have hOcontinuous :
      ContinuousOn (fun z => balayage p d (-τ) (K.indicator (fun _ => H)) z) O := by
    have heq : K.indicator (fun _ => H) = Ksrc.indicator (fun _ => H) := by
      rw [hKeq]
    simpa only [heq] using hOcontinuousSrc
  refine ⟨d, τ, hd, hτ, hinnerQ, I, qbar, hqbar, hI, ?_⟩
  refine ⟨hselected, hKcompact, hKΘ, hKregion, dBall, ?_, ?_, ?_, ?_, ?_,
    dReference, rfl, O, hOopen, hO0, hOregion, hOK, hOlower, hOcontinuous⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative

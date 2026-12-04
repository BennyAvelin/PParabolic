/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Infrastructure.Necessity.HorizonFamilyMass
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialOfBall
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall
public import PParabolic.Capacity.WholeSpace.Balayage.CapacitaryPotentialLeWholeSpaceCompactBalayage
public import PParabolic.Wiener.Reception.ExistsReceptionWholeSpaceCompactBalayageLeCumulativeSingular
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The cumulative upper estimate for finite complementary tails.-/

@[expose] public section
noncomputable section

open Set MeasureTheory PParabolic PParabolic.GeneralReference
open scoped BigOperators Topology

namespace PParabolic.Manuscript.Necessity

/-- (manuscript, `thm:upper-main`): The degenerate (`p > 2`) whole-space clause
compares the family potential through its stabilized finite-ball slices.
-/
private theorem upper_main_degenerate_part {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hp₂ : 2 < p.val) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      0 < C ∧ CapacitaryReception hn p hp L Cstar c₀ η hL ∧
      ∃ A : ℝ, ∃ hA : 1 < A,
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        let K := ⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4*intrinsicTime j) (-2*intrinsicTime j))
        ∀ (hK : IsCompact K)
          (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p, hp₂⟩ K (a/A) hK
            (div_pos ha (lt_trans zero_lt_one hA))),
          F.potential 0 (0,0) ≤
            min (a/A) (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) := by
  obtain ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4, hC, hrec,
      _hC7, _hsing, hdeg⟩ :=
    PParabolic.GeneralReference.exists_reception_saturation_finite_cumulative hn p hp
  have hReception : CapacitaryReception hn p hp L Cstar c₀ η hL := by
    intro q R hq hR
    dsimp only
    intro K hK hKsmall a ha
    let s : ℝ := q ^ (2 - p.val) * R ^ p.val
    have hs : 0 < s :=
      mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hR _)
    have hrec' := hrec q R hq hR
    dsimp only at hrec'
    obtain ⟨hKQ, hestimate⟩ := hrec' K hK hKsmall a ha
    refine ⟨hKQ, ?_⟩
    intro hcapacity
    let d : PParabolic.CapacityDatum n :=
      { radius := 8 * L * R
        bottom := -5 * s
        top := s
        height := a
        compactSet := K
        radius_pos := by positivity
        bottom_lt_top := by linarith
        height_pos := ha
        isCompact := hK
        subset := hKQ }
    have hcapacity' : Cstar * (q * R ^ n) <
        (GeneralReference.parabolicCapacity hn p hp (GeneralReference.ofBall d)).toReal := by
      rw [GeneralReference.parabolicCapacity_ofBall]
      exact hcapacity
    have hbounds := hestimate hcapacity'
    constructor
    · intro hpdeg x hx t ht
      obtain ⟨hzRef, hpotential⟩ := hbounds.1 hpdeg x hx t ht
      have hzCapacity : (x, t) ∈ PParabolic.Capacity.cylinder d := by
        change spatialLength x < d.radius ∧ d.bottom < t ∧ t < d.top
        have hLRpos : 0 < L * R := mul_pos (by linarith) hR
        have hLR : L * R < 8 * L * R := by nlinarith [hLRpos]
        have hbottom : -5 * s < -s := by linarith
        have htop : s / 2 < s := by linarith
        exact ⟨lt_trans hx hLR, hbottom.trans_le ht.1, lt_of_le_of_lt ht.2 htop⟩
      refine ⟨hzCapacity, ?_⟩
      have hbridge := GeneralReference.capacitaryPotential_ofBall hn p hp d
        ⟨(x, t), hzRef⟩
      have hpotentialE : (q : EReal) ≤
          (GeneralReference.capacitaryPotential hn p hp (GeneralReference.ofBall d)
            ⟨(x, t), hzRef⟩ : EReal) := EReal.coe_le_coe_iff.mpr hpotential
      rw [hbridge] at hpotentialE
      exact hpotentialE
    · intro hpsing
      exact (lt_asymm hp₂ hpsing).elim
  obtain ⟨A, hA, hdeg⟩ := hdeg hp₂
  refine ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
    hC, hReception, A, hA, ?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a R₀ ha hR₀ N m hN hm hK F
  let K := ⋃ j ∈ Finset.Icc N m,
      Θᶜ ∩ (closure (euclideanBall (n := n) R₀) ×ˢ Icc (-4*intrinsicTime j) (-2*intrinsicTime j))
  have haA : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
  have hKneg : ∀ z ∈ K, z.2 < 0 := by
    intro z hz
    simp only [K, mem_iUnion] at hz
    obtain ⟨j, _, hz⟩ := hz
    have ht : 0 < intrinsicTime j := by dsimp [intrinsicTime]; positivity
    linarith [hz.2.2.2]
  obtain ⟨Rst, hRst⟩ := F.finite_horizon_stabilization 0 hKneg
  have hspaceCompact := (hK.image continuous_fst).image (HilbertVec.ofVecL n).continuous
  obtain ⟨B, hB⟩ := hspaceCompact.isBounded.subset_closedBall (0 : HilbertVec n)
  let R := max Rst (max B 0) + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right Rst (max B 0), le_max_right B 0]
  have hRst' : Rst ≤ R := by
    dsimp [R]
    linarith [le_max_left Rst (max B 0)]
  have hKR (z : Space n × ℝ) (hz : z ∈ K) : z.1 ∈ euclideanBall R := by
    have hv := hB ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
    have hl : spatialLength z.1 ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right,
        PParabolic.Analysis.spatialLength_eq_norm, HilbertVec.ofVecL_apply] using hv
    change spatialLength z.1 < R
    dsimp [R]
    linarith [le_max_left B 0, le_max_right Rst (max B 0)]
  have hz0R : (0 : Space n) ∈ euclideanBall R := by
    change spatialLength (0 : Space n) < R
    have hzeroLength : spatialLength (0 : Space n) = 0 := by simp [spatialLength]
    rw [hzeroLength]
    exact hR
  by_cases h0 : F.sourceStart < 0
  · let e : PParabolic.CapacityDatum n :=
      ⟨R, F.sourceStart, 1, a/A, K, hR, by linarith, haA, hK,
        by intro z hz; exact ⟨hKR z hz, F.sourceStart_before_K z hz, by linarith [hKneg z hz]⟩⟩
    have hstab := ((hRst e rfl rfl rfl hRst' (by norm_num)).1 (0,0) le_rfl).2 h0 hz0R
    have hz : (0 : Space n × ℝ) ∈ cylinder (ofBall e).toReferenceCylinder :=
      ⟨hz0R, h0, show (0 : ℝ) < 1 by norm_num⟩
    have hbr := PParabolic.GeneralReference.capacitaryPotential_ofBall hn p hp e ⟨0, hz⟩
    have hle := hdeg Θ hΘ hbΘ hzero a R₀ ha hR₀ N m hN hm (ofBall e) rfl rfl hz
    have hval : F.potential 0 (0,0) =
        GeneralReference.capacitaryPotential hn p hp (ofBall e) ⟨0, hz⟩ := by
      rw [hstab]
      have h2 : ((GeneralReference.capacitaryPotential hn p hp (ofBall e) ⟨0, hz⟩ : ℝ) : EReal) =
          PParabolic.balayage p e.radius e.bottom (PParabolic.Capacity.obstacle e) (0,0) := hbr
      rw [← h2, EReal.toReal_coe]
    rw [hval]
    exact hle
  · have hpot : F.potential 0 (0,0) = 0 :=
      F.zero_prehistory 0 (0,0) (by simpa using not_lt.mp h0)
    have hKempty : ∀ z ∈ K, False := by
      intro z hz
      have hsource := F.sourceStart_before_K z hz
      have hnegative := hKneg z hz
      exact h0 (by linarith)
    let e : PParabolic.CapacityDatum n :=
      ⟨R, -1, 1, a/A, K, hR, by norm_num, haA, hK,
        by intro z hz; exact (hKempty z hz).elim⟩
    have hz : (0 : Space n × ℝ) ∈ cylinder (ofBall e).toReferenceCylinder :=
      ⟨hz0R, show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩
    have hbr := PParabolic.GeneralReference.capacitaryPotential_ofBall hn p hp e ⟨0, hz⟩
    have hle := hdeg Θ hΘ hbΘ hzero a R₀ ha hR₀ N m hN hm (ofBall e) rfl rfl hz
    have hnonneg :=
      ((PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p e).2.2.2.2
        ⟨0, hz⟩).1
    rw [← hbr] at hnonneg
    rw [hpot]
    exact le_trans (EReal.coe_nonneg.mp hnonneg) hle

private theorem upper_main_singular_wholeSpace_congr {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K₁ K₂ : Set (Space n × ℝ)) (hK : K₁ = K₂)
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (a₁ a₂ : ℝ) (ha : a₁ = a₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (z : Space n × ℝ) :
    wholeSpaceCompactBalayage hn p hp hp₂ K₁ h₁ a₁ ha₁ z =
      wholeSpaceCompactBalayage hn p hp hp₂ K₂ h₂ a₂ ha₂ z := by
  subst hK
  subst ha
  rfl

/-- (manuscript, `thm:upper-main`): The singular (`p < 2`) clauses use one reception
frame and one constant for the whole-space bound and every GeneralReference
capacity datum with the prescribed compact set.
-/
private theorem upper_main_singular_part {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hp₂ : p.val < 2) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      CapacitaryReception hn p hp L Cstar c₀ η hL ∧ 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) ∧
        ∀ (d : GeneralReference.CapacityDatum n), d.height = a → d.compactSet = K →
        ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
          GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
            min a (C * ∑ j ∈ Finset.Icc N m, intrinsicWienerTerm hn p hp T a ha j) := by
  obtain ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4, hrec, hC, hmain⟩ :=
    exists_reception_wholeSpaceCompactBalayage_le_cumulative_singular hn p hp hp₂
  refine ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4, hrec, hC, ?_⟩
  intro Θ hΘ hbΘ hzero
  dsimp only
  intro a R₀ ha hR₀ N m hN hm
  obtain ⟨hK, hwhole⟩ := hmain Θ hΘ hbΘ hzero a R₀ ha hR₀ N m hN hm
  refine ⟨hK, hwhole, ?_⟩
  intro d hh hset hz
  have hle := capacitaryPotential_le_wholeSpaceCompactBalayage hn p hp hp₂ d ⟨0, hz⟩
  rw [upper_main_singular_wholeSpace_congr hn p hp hp₂ _ _ hset _ hK _ _ hh _ ha] at hle
  exact EReal.coe_le_coe_iff.mp (hle.trans hwhole)

/-- The complete cumulative upper estimate bounds the finite complementary tail
`E_{N,m}` (manuscript, `thm:upper-main`). The same reception frame and constant `C`
serve both exponent ranges. For `p < 2`, the reference-domain conclusion holds for
every `GeneralReference` cylinder, including every printed smooth reference cylinder.
The fixed reception constants are those of (manuscript, `lem:reception`).
-/
theorem upper_main_theorem {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) :
    ∃ (L Cstar c₀ η C : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
      (hLs : p.val < 2 → L = 8),
      0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      CapacitaryReception hn p hp L Cstar c₀ η hL ∧ 0 < C ∧
      (∀ (hp₂ : 2 < p.val),
        ∃ A : ℝ, ∃ hA : 1 < A,
          ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
            (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
          let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
          ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
          ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
          let K := ⋃ j ∈ Finset.Icc N m,
            Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
          ∃ hK : IsCompact K,
            Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn
              ⟨p, hp₂⟩ K (a/A) hK (div_pos ha (lt_trans zero_lt_one hA))) ∧
            ∀ (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn
                ⟨p, hp₂⟩ K (a/A) hK (div_pos ha (lt_trans zero_lt_one hA))),
              F.potential 0 (0,0) ≤
                min (a/A) (C * ∑ j ∈ Finset.Icc N m,
                  intrinsicWienerTerm hn p hp T a ha j)) ∧
      (∀ (hp₂ : p.val < 2),
        ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
          (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
        let T : IntrinsicData n p := ⟨Θ, L, Cstar, hΘ, hbΘ, hzero, hL, hCstar, hLs⟩
        ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
        ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
        let K := ⋃ j ∈ Finset.Icc N m,
          Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
        ∃ hK : IsCompact K,
          wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
            ((min a (C * ∑ j ∈ Finset.Icc N m,
              intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) ∧
          ∀ (d : GeneralReference.CapacityDatum n), d.height = a → d.compactSet = K →
          ∀ hz : (0 : Space n × ℝ) ∈ cylinder d.toReferenceCylinder,
            GeneralReference.capacitaryPotential hn p hp d ⟨0, hz⟩ ≤
              min a (C * ∑ j ∈ Finset.Icc N m,
                intrinsicWienerTerm hn p hp T a ha j)) := by
  have hpOriginal := hp
  rcases hp with ⟨hpc, hp₂⟩ | hp₂
  · obtain ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
      hrec, hC, hmain⟩ := upper_main_singular_part hn p hpOriginal hp₂
    refine ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
      hrec, hC, ?_, ?_⟩
    · intro hpdeg
      exact (lt_asymm hpdeg hp₂).elim
    · intro _
      exact hmain
  · obtain ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
      hC, hrec, A, hA, hmain⟩ := upper_main_degenerate_part hn p hpOriginal hp₂
    refine ⟨L, Cstar, c₀, η, C, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
      hrec, hC, ?_, ?_⟩
    · intro _
      refine ⟨A, hA, ?_⟩
      intro Θ hΘ hbΘ hzero
      dsimp only
      intro a R₀ ha hR₀ N m hN hm
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      let E : ℕ → Set (Space n × ℝ) := fun j =>
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      have hcompact (j : ℕ) : IsCompact (E j) := by
        have hbox : IsCompact (closure (euclideanBall (n := n) R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j)) :=
          PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall
            n R₀ |>.prod isCompact_Icc
        have hclosed : IsClosed (E j) :=
          hΘ.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)
        exact hbox.of_isClosed_subset hclosed inter_subset_right
      have hK : IsCompact K := by
        dsimp [K, E]
        exact (Finset.Icc N m).isCompact_biUnion (fun j _ => hcompact j)
      have haA : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
      have hfamily :=
        PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists
          hn ⟨p, hp₂⟩ K (a/A) hK haA
      have hbound := hmain Θ hΘ hbΘ hzero a R₀ ha hR₀ N m hN hm hK
      refine ⟨hK, hfamily, ?_⟩
      intro F
      exact hbound F
    · intro hpsing
      exact (lt_asymm hp₂ hpsing).elim

end PParabolic.Manuscript.Necessity
end

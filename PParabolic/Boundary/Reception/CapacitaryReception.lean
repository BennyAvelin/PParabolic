/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Reception.CapacitaryReceptionComplete
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Reception

/-- Capacity reception for the source compact potential and finite-cylinder capacity. -/
theorem _root_.PParabolic.exists_capacitaryReception (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha, isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) := by
  classical
  obtain ⟨L,Cmass,Cstar,r,t₀,t₁,d,hL,hCmass,hstar,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,_houter,hphysical⟩ :=
    PParabolic.Boundary.Internal.Reception.reception_outer_limit_and_scaled_receiver_source n hn p hp
  have hCstar : 0 < Cstar := lt_trans hCmass hstar
  have hdle : d ≤ 1 := by
    rcases hp with ⟨_,hp2⟩ | hp2
    · obtain ⟨_,_,η,c₁,_,_,_,hc₁,_,_,hd'⟩ := hsing hp2
      rw [hd']; linarith
    · obtain ⟨_,_,_,hd'⟩ := hdeg hp2
      linarith
  have hηexists : ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧
      (p.val < 2 → L = 8 ∧ r = 1 ∧ t₀ = -η ∧ t₁ = η) := by
    by_cases hp2 : p.val < 2
    · obtain ⟨hL8,hr1,η,c₁,hη,hη4,_,_,ht0,ht1,_⟩ := hsing hp2
      exact ⟨η,hη,hη4,fun _ => ⟨hL8,hr1,ht0,ht1⟩⟩
    · exact ⟨1/8,by norm_num,by norm_num,fun h => (hp2 h).elim⟩
  obtain ⟨η,hη,hη4,hηbranch⟩ := hηexists
  refine ⟨L,Cstar,d,η,hL,hCstar,hd,hdle,hη,hη4,fun hp2 => (hηbranch hp2).1,?_⟩
  intro q R hq hR
  dsimp only
  intro K hK hKsource a ha
  let s : ℝ := q ^ (2-p.val) * R ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hR _)
  obtain ⟨hKQ,hphysicalData⟩ := hphysical q R hq hR K hK hKsource a ha
  refine ⟨hKQ,?_⟩
  dsimp only at hphysicalData ⊢
  intro hM
  obtain ⟨hcommon,hdegOut,_hsingOut⟩ := hphysicalData hM
  constructor
  · intro hp2 x hx t ht
    have hz : (x,t) ∈ PParabolic.Capacity.cylinder
      ({ radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
         radius_pos := by positivity, bottom_lt_top := by linarith, height_pos := ha,
         isCompact := hK, subset := hKQ } : PParabolic.CapacityDatum n) := by
      change PParabolic.spatialLength x < 8*L*R ∧ -5*s < t ∧ t < s
      exact ⟨lt_trans hx (by nlinarith [hL,hR]), by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hz,?_⟩
    have hh := hdegOut hp2 x hx t ht
    change (q:EReal) ≤ PParabolic.balayage p (8*L*R) (-5*s) (K.indicator (fun _ => a)) (x,t)
    have hc : ((PParabolic.balayage p (8*L*R) (-5*s) (K.indicator (fun _ => a)) (x,t)).toReal : EReal) =
        PParabolic.balayage p (8*L*R) (-5*s) (K.indicator (fun _ => a)) (x,t) := by
      have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p _).2.2.2.2 ⟨(x,t),hz⟩
      apply EReal.coe_toReal
      · exact ne_top_of_le_ne_top (EReal.coe_ne_top a) hb.2
      · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1)
    rw [← hc]
    exact EReal.coe_le_coe_iff.mpr hh
  · intro hp2 x hx t ht
    obtain ⟨_,hr1,ht0,ht1⟩ := hηbranch hp2
    have hx' : x ∈ PParabolic.euclideanBall (r*R) := by simpa [hr1] using hx
    have ht' : t ∈ Icc (t₀*s) (t₁*s) := by simpa [ht0,ht1] using ht
    have hz : (x,t) ∈ PParabolic.Capacity.cylinder
      ({ radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
         radius_pos := by positivity, bottom_lt_top := by linarith, height_pos := ha,
         isCompact := hK, subset := hKQ } : PParabolic.CapacityDatum n) := by
      change PParabolic.spatialLength x < 8*L*R ∧ -5*s < t ∧ t < s
      exact ⟨lt_trans hx (by nlinarith [hL,hR]), by nlinarith [ht.1,hη4], by nlinarith [ht.2,hη4]⟩
    refine ⟨hz,?_⟩
    have hh := hcommon x hx' t ht'
    change (d*q:EReal) ≤ PParabolic.balayage p (8*L*R) (-5*s) (K.indicator (fun _ => a)) (x,t)
    have hc : ((PParabolic.balayage p (8*L*R) (-5*s) (K.indicator (fun _ => a)) (x,t)).toReal : EReal) =
        PParabolic.balayage p (8*L*R) (-5*s) (K.indicator (fun _ => a)) (x,t) := by
      have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p _).2.2.2.2 ⟨(x,t),hz⟩
      apply EReal.coe_toReal
      · exact ne_top_of_le_ne_top (EReal.coe_ne_top a) hb.2
      · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1)
    rw [← hc]
    exact EReal.coe_le_coe_iff.mpr hh
end Wiener.Reception
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CoreRemainderCoreCapacity
public import PParabolic.Boundary.Necessity.CoreRemainderSmallIntermediate
public import PParabolic.Boundary.Necessity.CoreRemainderLargeRadius
public import PParabolic.Boundary.Reception.CapacitaryReception
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity Wiener.Comparison
open scoped ENNReal Topology

/-- The source core and all-radius remainder bounds, with the reception
constants fixed before the source geometry and height. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_core_remainder_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val < 2 → L = 8) ∧
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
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
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd, (q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩) ∧
        (p.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd, (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p cd ⟨(x,t),hz⟩)) ∧
      ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
      ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
      ∀ (j : ℕ), 1 ≤ j → ∀ (q : ℝ) (hq : 0 < q),
        q < a → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q →
        let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
        let ρ := PParabolic.intrinsicRadius p j q hq
        let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
        let C := PParabolic.Capacity.Internal.Necessity.innerCore E ρ
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
        (∃ dC : PParabolic.CapacityDatum n,
          dC.radius = dK.radius ∧ dC.bottom = dK.bottom ∧ dC.top = dK.top ∧
          dC.height = a ∧ dC.compactSet = C ∧
          PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC < ⊤ ∧
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC).toReal ≤ Cstar*q*ρ^n) ∧
        (∀ hp2 : 2 < p.val, ∀ R : ℝ, 0 < R →
          let H := F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (univ : Set ℝ))
          ∃ hH : IsCompact H,
            PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ H a hH ha < ⊤ ∧
            (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ H a hH ha).toReal ≤
              B₀*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2)))) := by
  obtain ⟨L,Cstar,c₀,η,hL,hstar,hc₀,hc₀le,hη,hη4,hL8,hrec⟩ :=
    PParabolic.exists_capacitaryReception n hn p hp
  have hlarge : ∃ B : ℝ, 0 < B ∧ ∀ hp2 : 2 < p.val,
      ∀ (Θ : Set (PParabolic.Space n × ℝ)), IsOpen Θ →
      ∀ R₀ s ρ a R : ℝ, 0 < R₀ → 0 < s → ∀ (ha : 0 < a), 0 < R →
      a ^ ((p.val-2)/p.val) * s ^ (1/p.val) ≤ R →
      let Ej : Set (PParabolic.Space n × ℝ) := Θᶜ ∩
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      let Fj := PParabolic.Capacity.Internal.Necessity.outerRemainder Ej ρ
      let K := Fj ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ univ)
      ∃ hK : IsCompact K,
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ K a hK ha).toReal ≤
          B*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2))) := by
    by_cases hp2 : 2 < p.val
    · obtain ⟨C,B,hC,hB,h⟩ := PParabolic.Boundary.Internal.Necessity.core_remainder_large_radius_source hn p hp2
      refine ⟨B, by rw [hB]; positivity, ?_⟩
      intro hp2' Θ hΘ R₀ s ρ a R hR₀ hs ha hR hthreshold
      have heq : hp2' = hp2 := Subsingleton.elim _ _
      subst hp2'
      obtain ⟨hK,_hcap,_hraise,_hsecond,_hfirst,hbound⟩ :=
        h Θ hΘ R₀ s ρ a R hR₀ hs ha hR hthreshold
      exact ⟨hK,by simpa only [neg_div] using hbound⟩
    · refine ⟨1,by norm_num,?_⟩
      intro h
      exact (hp2 h).elim
  obtain ⟨B,hB,hlarge⟩ := hlarge
  refine ⟨L,Cstar,c₀,η,hL,hstar,hc₀,hc₀le,hη,hη4,hL8,hrec,Cstar+B+1,by positivity,?_⟩
  intro T _hscale hthreshold a R0 ha hR0 j hj q hq hqa hωq
  dsimp only
  let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
  let ρ := PParabolic.intrinsicRadius p j q hq
  let E : Set (PParabolic.Space n × ℝ) := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*s) (-2*s))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
  let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hcore := PParabolic.Boundary.Internal.Necessity.necessity_source_core_capacity hn p hp T a R0 ha j hj q hq hqa.le hωq
  have hcore' : ∃ dC : PParabolic.CapacityDatum n,
      dC.radius = dK.radius ∧ dC.bottom = dK.bottom ∧ dC.top = dK.top ∧
      dC.height = a ∧ dC.compactSet = PParabolic.Capacity.Internal.Necessity.innerCore E ρ ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC < ⊤ ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC).toReal ≤ Cstar*q*ρ^n := by
    obtain ⟨dC,hr,hb,ht,ha',hset,hbound⟩ := hcore
    have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp dC < ⊤ :=
      (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp dC).2.2.2.2.1
    exact ⟨dC,hr,hb,ht,ha',hset,hfin,by simpa only [hthreshold] using hbound⟩
  refine ⟨hcore',?_⟩
  intro hp2 R hR
  let H := F ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ (univ : Set ℝ))
  have hs : 0 < s := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _
  have hρeq : ρ = PParabolic.Capacity.Necessity.intrinsicRadius p.val q (j : ℤ) := by
    have hh := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha j hj q hq hqa.le hωq
    exact hh.2
  have hωq' : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < q := by
    simpa only using hωq
  let W : ℝ := R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2))
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hs.le _)
  by_cases hsmall : R < ρ
  · obtain ⟨_hempty,hH,hzero⟩ := PParabolic.Boundary.Internal.Necessity.necessity_small_remainder_capacity hn ⟨p,hp2⟩ a ha E ρ R hsmall
    refine ⟨hH,(PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp2⟩ H a hH ha).2.2,?_⟩
    rw [hzero,ENNReal.toReal_zero]
    exact mul_nonneg (by positivity) hW
  · have hlow : PParabolic.Capacity.Necessity.intrinsicRadius p.val q (j : ℤ) ≤ R := by rw [← hρeq]; exact le_of_not_gt hsmall
    by_cases hmid : R ≤ a^((p.val-2)/p.val)*s^(1/p.val)
    · obtain ⟨_hq',hH,_hbq,_hqa,_hω,_hr,_hsub,_hcap,_heq,hbound⟩ :=
        (PParabolic.Boundary.Internal.Necessity.necessity_remainder_small_and_intermediate hn p hp2 T a q R R0 ha j hj
          hωq' hqa hR).2 hlow hmid
      have hH' : IsCompact H := by simpa only [H,F,hρeq] using hH
      refine ⟨hH',(PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp2⟩ H a hH' ha).2.2,?_⟩
      have hbound' : (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ H a hH' ha).toReal ≤ T.threshold*W := by
        simpa only [H,F,hρeq,W,s] using hbound
      have hc : T.threshold ≤ Cstar+B+1 := by rw [hthreshold]; linarith [hB]
      exact hbound'.trans (mul_le_mul_of_nonneg_right hc hW)
    · have hthr : a^((p.val-2)/p.val)*s^(1/p.val) ≤ R := le_of_not_ge hmid
      obtain ⟨hH,hbound⟩ := hlarge hp2 T.theta T.isOpen R0 s ρ a R hR0 hs ha hR hthr
      refine ⟨hH,(PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp2⟩ H a hH ha).2.2,?_⟩
      have hc : B ≤ Cstar+B+1 := by linarith [hstar]
      exact hbound.trans (mul_le_mul_of_nonneg_right hc hW)

end Wiener.Necessity

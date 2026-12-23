/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.GrowthNeighborhood
public import PParabolic.Capacity.Infrastructure.Necessity.CoreRemainderDecomposition
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Boundary.Reception.CapacitaryReception
public import PParabolic.Boundary.Necessity.RemainderCapacityDisplay
import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

/-- The outer-growth lemma applied to the original remainders and dyadic bands. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.remainder_growth_neighborhood_use {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
 :
    ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L),
      (0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      (p.val.val < 2 → L = 8) ∧
      ∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val.val) * R ^ p.val.val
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
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) cd).toReal →
        (2 < p.val.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩) ∧
        (p.val.val < 2 → ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
          ∃ hz : (x,t) ∈ PParabolic.Capacity.cylinder cd,
            (c₀*q : EReal) ≤ PParabolic.capacitaryPotential p.val cd ⟨(x,t),hz⟩)) ∧
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ C : ℝ, C = (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1) ∧ 0 < C ∧
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a) (_hR₀ : 0 < R₀) (j : ℕ), 1 ≤ j →
      ∀ (q : ℝ) (hq : 0 < q), q < a →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j q hq
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
          F ⊆ interior G ∧
          G ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
          (∀ z ∈ G, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
          ∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  obtain ⟨L,Cstar,c₀,η,hL,hCs,hc,hcle,hη,hη4,hL8,hrecv,B₀,hB₀,hrem⟩ :=
    PParabolic.Boundary.Internal.Necessity.necessity_remainder_capacity_display hn p.val (Or.inr p.property)
  refine ⟨L,Cstar,c₀,η,hL,⟨hCs,hc,hcle,hη,hη4,hL8,hrecv⟩,B₀,hB₀,(2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val + 1),rfl,by positivity,?_⟩
  intro T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  let s := PParabolic.intrinsicTime j
  let ρ := PParabolic.intrinsicRadius p.val j q hq
  let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
  let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).1
  have hρ : 0 < ρ := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).2.1
  have hball : IsCompact (closure (PParabolic.euclideanBall (n := n) R₀)) :=
    (PParabolic.Analysis.isBounded_euclideanBall R₀).isCompact_closure
  have hE : IsCompact E := by
    have hb : IsCompact (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s)) :=
      hball.prod isCompact_Icc
    have hclosed : IsClosed E := T.isOpen.isClosed_compl.inter hb.isClosed
    exact hb.of_isClosed_subset hclosed inter_subset_right
  have hspace : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hF : IsCompact F := hE.inter_right (isClosed_le continuous_const hspace)
  have hFbox : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall ρ) ×ˢ Icc (-4*s) (-2*s) := by
    intro z hz
    have hzE : z ∈ E := hz.1
    have hzρ : ρ ≤ PParabolic.spatialLength z.1 := hz.2
    refine ⟨⟨hzE.2.1,?_⟩,hzE.2.2⟩
    change ¬ PParabolic.spatialLength z.1 < ρ
    linarith
  have hcap : ∀ R : ℝ, 0 < R →
      PParabolic.wholeSpaceCapacity hn p (F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
        ENNReal.ofReal (B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
    intro R hR
    have hsource := (hrem T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω).2 p.property R hR
    obtain ⟨hcompact,hfinite,hreal⟩ := hsource
    have hset0 : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have hset : closure (PParabolic.euclideanBall (n := n) R) = {x | PParabolic.spatialLength x ≤ R} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by
      simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
    have hfinite' : PParabolic.wholeSpaceCapacity hn p
        (F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha < ⊤ := by
      simpa only [F, E, s, ρ, hset0, hset, htime] using hfinite
    have hnu : PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val = (n : ℝ) + p.val.val / (p.val.val-2) := by
      unfold PParabolic.Capacity.Internal.Necessity.growthNu PParabolic.Capacity.Internal.Necessity.growthLambda
      have hpne : p.val.val - 2 ≠ 0 := ne_of_gt (sub_pos.mpr p.property)
      field_simp [hpne]
    have hreal' : (PParabolic.wholeSpaceCapacity hn p
        (F ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
        (hF.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
        B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by
      simpa only [F, E, s, ρ, hset0, hset, htime, hnu, PParabolic.Capacity.Internal.Necessity.growthDelta,
        neg_div, mul_assoc] using hreal
    exact (ENNReal.ofReal_toReal (ne_of_lt hfinite')).symm.le.trans
      (ENNReal.ofReal_le_ofReal hreal')
  let W : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (3*R₀) ×ˢ Ioo (-9*s/2) (-3*s/2)
  have hW : IsOpen W := (PParabolic.Analysis.isOpen_euclideanBall (n := n) _).prod isOpen_Ioo
  have hFW : F ⊆ W := by
    intro z hz
    have hzR := (hFbox hz).1.1
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀] at hzR
    change PParabolic.spatialLength z.1 ≤ R₀ at hzR
    have ht := (hFbox hz).2
    refine ⟨?_, ?_, ?_⟩
    · change PParabolic.spatialLength z.1 < 3*R₀
      linarith
    · linarith [ht.1]
    · linarith [ht.2]
  have hWbc : W ⊆ univ ×ˢ Ioo (-9*s/2) (-3*s/2) := fun z hz => ⟨mem_univ _, hz.2⟩
  have hFbox' : F ⊆ (closure (PParabolic.euclideanBall R₀) \ PParabolic.euclideanBall ρ) ×ˢ univ :=
    fun z hz => ⟨(hFbox hz).1, mem_univ _⟩
  obtain ⟨ε, _hε, hG, hFG, hGW, hfar, hcapG⟩ :=
    PParabolic.Boundary.Internal.Necessity.growth_neighborhood_thickening hn p a ha F hF ρ R₀ B₀ s
      (-9*s/2) (-3*s/2) hρ hB₀ hs hFbox' (fun i => hcap _ (by positivity)) W hW hFW hWbc
  refine ⟨Metric.cthickening ε F, hG, hFG, ?_, ?_, by positivity, hcapG⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := hGW hz
    exact ⟨h1, h2.1.le, h2.2.le⟩
  · intro z hz
    exact (hfar z hz).le

end Wiener.Necessity
end

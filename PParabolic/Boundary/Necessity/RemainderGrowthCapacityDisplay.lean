/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemainderGrowthNeighborhood
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

theorem _root_.PParabolic.Boundary.Internal.Necessity.remainder_growth_capacity_display {n : ℕ} (hn : 2 ≤ n)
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
          (∀ R : ℝ, 0 < R →
            PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
              ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
          (∀ R : ℝ, 0 < R →
            (PParabolic.wholeSpaceCapacity hn p (G ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
              (hG.inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  obtain ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,hdata⟩ :=
    PParabolic.Boundary.Internal.Necessity.remainder_growth_neighborhood_use hn p
  refine ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCpos,?_⟩
  intro T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  dsimp only at hdata ⊢
  obtain ⟨G,hG,hFG,hbox,hfar,hρ,hcap⟩ := hdata T hTL hTC a R₀ ha hR₀ j hj q hq hqa hω
  refine ⟨G,hG,hFG,hbox,hfar,hρ,hcap,?_⟩
  intro R hR
  have hspos : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p.val j q hq).1
  have hnonneg : 0 ≤ C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val) := by positivity
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcap R hR)
  simpa only [ENNReal.toReal_ofReal hnonneg] using hh
end Wiener.Necessity

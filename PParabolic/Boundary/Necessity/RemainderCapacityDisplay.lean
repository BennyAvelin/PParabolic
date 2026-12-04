/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CoreRemainderSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity Wiener.Comparison
open scoped ENNReal Topology

theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_remainder_capacity_display {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
              B₀*(R^((n:ℝ)+p.val/(p.val-2))*s^(-1/(p.val-2)))) :=
  PParabolic.Boundary.Internal.Necessity.necessity_core_remainder_source hn p hp

end Wiener.Necessity

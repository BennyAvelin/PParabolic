/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.UpperMainFixedSourceSetup
public import PParabolic.Boundary.Necessity.RemainderWaitingWitness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

private theorem upper_main_outer_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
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
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j → q j < a) →
      ∃ (G : ℕ → Set (PParabolic.Space n × ℝ)) (hG : ∀ j, IsCompact (G j)),
      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val)) := by
  classical
  intro T hTL hTC a R₀ ha hR₀ q hq hqbound
  have hx : ∀ j, ∃ (G : Set (PParabolic.Space n × ℝ)) (hG : IsCompact G),
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (q j) (hq j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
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
    intro j
    by_cases hj : 1 ≤ j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j
    · obtain ⟨G,hG,hprop⟩ := hdata T hTL hTC a R₀ ha hR₀ j hj.1 (q j) (hq j)
        (hqbound j hj.1 hj.2) hj.2
      exact ⟨G,hG,fun _ _ => hprop⟩
    · exact ⟨∅,isCompact_empty,fun hj' hω => (hj ⟨hj',hω⟩).elim⟩
  choose G hG hprop using hx
  exact ⟨G,hG,hprop⟩



private theorem upper_main_neighborhoods_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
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
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) := by
  classical
  intro T hTL hTC a R₀ ha hR₀ η₀ hη₀
  obtain ⟨b,hbounds,hsum⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation hn p.val p.property T a ha η₀ hη₀
  have hb : ∀ j, 0 < b j := fun j => (hbounds j).1
  have hqa : ∀ j, b j ≤ a := fun j => (hbounds j).2.2.1
  obtain ⟨O,hO,hcore⟩ := PParabolic.Boundary.Internal.Necessity.source_core_neighborhood_family_allow_saturation hn p.val p.property T a R₀ ha b hb hqa
  have hqbound : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j → b j < a := by
    intro j _hj hωb
    have hωa : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a := lt_of_lt_of_le hωb (hqa j)
    exact ((hbounds j).2.2.2 hωa).2
  obtain ⟨G,hG,houter⟩ := (upper_main_outer_for_fixed_reception hn p L Cstar B₀ C hdata) T hTL hTC a R₀ ha hR₀ b hb hqbound
  refine ⟨b,hb,O,G,hO,hG,?_,hsum,hcore,houter⟩
  intro j
  exact (hbounds j).2


private theorem upper_main_obstacles_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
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
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ h : ℝ) (ha : 0 < a), 0 < R₀ → 0 ≤ h → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) := by
  classical
  intro T hTL hTC a R₀ h ha hR₀ hh η₀ hη₀
  obtain ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter⟩ :=
    (upper_main_neighborhoods_for_fixed_reception hn p L Cstar B₀ C hdata) T hTL hTC a R₀ ha hR₀ η₀ hη₀
  have hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro j hj hω
    obtain ⟨_hOQ,hc,_he,hband,_hfinite,_hcap⟩ := hcore j hj hω
    have hg := houter j hj hω
    have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
    refine ⟨?_,hg.1,?_,?_⟩
    · simpa only [hball,htime] using hc
    · intro z hz
      have ht := hband hz
      exact ⟨mem_univ _, by simpa only [htime] using ht.2.1.le,
        by simpa only [htime] using ht.2.2.le⟩
    · intro z hz
      exact ⟨mem_univ _, (hg.2.1 hz).2⟩
  obtain ⟨θ,ψ,hobs⟩ := PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families hn p.val p.property T a R₀ h ha hh b hb O G hsource
  exact ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter,θ,ψ,hobs⟩


private theorem upper_main_setup_for_fixed_reception {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (L Cstar B₀ C : ℝ)
    (hdata : ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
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
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) :
      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ h : ℝ) (ha : 0 < a), 0 < R₀ → ∀ (hh : 0 < h), h ≤ a → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) ∧
      (    ∀ (N m : ℕ), N ≤ m →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j))) := by
  classical
  intro T hTL hTC a R₀ h ha hR₀ hpos hha η₀ hη₀
  have hh : 0 ≤ h := hpos.le
  obtain ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter⟩ :=
    (upper_main_neighborhoods_for_fixed_reception hn p L Cstar B₀ C hdata) T hTL hTC a R₀ ha hR₀ η₀ hη₀
  have hsource : ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (G j) ∧
      O j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
      G j ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc (-9*s/2) (-3*s/2) := by
    intro j hj hω
    obtain ⟨_hOQ,hc,_he,hband,_hfinite,_hcap⟩ := hcore j hj hω
    have hg := houter j hj hω
    have hball : closure (PParabolic.euclideanBall (n := n) R₀) = {x | PParabolic.spatialLength x ≤ R₀} :=
      PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀
    have htime : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j : ℤ) := by simp [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime]
    refine ⟨?_,hg.1,?_,?_⟩
    · simpa only [hball,htime] using hc
    · intro z hz
      have ht := hband hz
      exact ⟨mem_univ _, by simpa only [htime] using ht.2.1.le,
        by simpa only [htime] using ht.2.2.le⟩
    · intro z hz
      exact ⟨mem_univ _, (hg.2.1 hz).2⟩
  obtain ⟨θ,ψ,hobs⟩ := PParabolic.Boundary.Internal.Necessity.source_fixed_obstacle_families hn p.val p.property T a R₀ h ha hh b hb O G hsource
  refine ⟨b,hb,O,G,hO,hG,hbounds,hsum,hcore,houter,⟨θ,ψ,hobs⟩,?_⟩
  intro N m hNm
  exact PParabolic.Boundary.Internal.Necessity.upper_main_source_height_saturation_exists hn p.val p.property T a R₀ ha hR₀ N m hNm h hpos hha

/-- The source paragraph with its structural waiting height and a single
family of increments, neighborhoods and obstacles for all finite tails. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.upper_main_fixed_source_setup_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let c₀ := w.c₀
    let η := w.η
    let B₀ := w.B₀
    let C := w.C
    let A := w.A
    let hA : 1 < A := w.body.2.2.2.2.2.1
    (L = w.L ∧ Cstar = w.Cstar ∧ c₀ = w.c₀ ∧ η = w.η ∧ B₀ = w.B₀ ∧ C = w.C ∧ A = w.A ∧
      (∀ a : ℝ, a / A = a / w.A)) ∧
    PParabolic.Boundary.Internal.Necessity.RemainderWaitingBody hn p w.L w.Cstar w.c₀ w.η w.hL w.B₀ w.C w.A ∧
    (      ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      let h := a/A
      let hh : 0 < h := div_pos ha (by linarith)
      ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
        (O G : ℕ → Set (PParabolic.Space n × ℝ)) (hO : ∀ j, IsCompact (O j))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j ≤ b j ∧ b j ≤ a ∧
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a →
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j ∧ b j < a)) ∧
      (∀ I : Finset ℕ, (∑ j ∈ I, b j) ≤
        (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η₀) ∧
      (    ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
      let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (b j) (hb j)
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ Icc (-4*s) (-2*s))
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder d,
        PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O j) ∧
        (PParabolic.Capacity.Internal.Necessity.innerCore E ρ = ∅ → O j = ∅) ∧
        O j ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*s/2) (-3*s/2) ∧
        let dO : PParabolic.CapacityDatum n :=
          { d with compactSet := O j, isCompact := hO j, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) dO)
          (Subtype.val ⁻¹' O j)).toReal ≤ 2*T.threshold*(b j)*ρ^n) ∧
      (      ∀ j, 1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
        let s := PParabolic.intrinsicTime j
        let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
        let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
        let F := PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ
        F ⊆ interior (G j) ∧
        G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*s/2) (-3*s/2) ∧
        (∀ z ∈ G j, ρ/2 ≤ PParabolic.spatialLength z.1) ∧ 0 < ρ/2 ∧
        (∀ R : ℝ, 0 < R →
          PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
            ENNReal.ofReal (C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
        (∀ R : ℝ, 0 < R →
          (PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
            ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha).toReal ≤
            C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      (    ∃ θ ψ : ℕ → PParabolic.Space n × ℝ → ℝ, ∀ j,
      1 ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < b j →
      let s := PParabolic.intrinsicTime j
      let ρ := PParabolic.intrinsicRadius p.val j (b j) (hb j)
      let E := T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*s) (-2*s))
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
       tsupport (θ j) ⊆ O j ∧ (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.innerCore E ρ), θ j z = h) ∧
       (∀ z ∈ tsupport (θ j), z.2 < -s)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
       tsupport (ψ j) ⊆ G j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       (∀ᶠ z in 𝓝ˢ (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ), ψ j z = h) ∧
       (∀ z ∈ tsupport (ψ j), z.2 < -s))) ∧
      (    ∀ (N m : ℕ), N ≤ m →
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let K : Set (PParabolic.Space n × ℝ) := ⋃ j ∈ Finset.Icc N m, E j
    ∃ hK : IsCompact K,
      ∃ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p K h hK hh,
        (∀ z, 0 ≤ F.potential 0 z ∧ F.potential 0 z ≤ h) ∧
        ((∃ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j = a) →
          F.potential 0 (0,0) ≤ min h (∑ j ∈ Finset.Icc N m,
            PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)))) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, w.body, ?_⟩
  intro T hTL hTC a R₀ ha hR₀ h hh η₀ hη₀
  have hA : 1 < w.A := w.body.2.2.2.2.2.1
  have hha : h ≤ a := div_le_self ha.le (le_of_lt hA)
  exact Wiener.Necessity.upper_main_setup_for_fixed_reception hn p w.L w.Cstar w.B₀ w.C
    w.body.2.2.2.2.1 T hTL hTC a R₀ h ha hR₀ hh hha η₀ hη₀

end Wiener.Necessity

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.StagedRemainderWaitingStatement
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity
namespace Wiener.Necessity.RemainderWaitingStatement
end Wiener.Necessity.RemainderWaitingStatement
namespace Wiener.Necessity.RemainderWaitingWitness
end Wiener.Necessity.RemainderWaitingWitness

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency
open scoped ENNReal Topology

@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.RemainderWaitingBody {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (L Cstar c₀ η : ℝ) (hL : 4 < L) (B₀ C A : ℝ) : Prop :=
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
    0 < B₀ ∧ C = 2*(4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) ∧ 0 < C ∧
      (∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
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
              C * B₀ * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) * s^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
    1 < A ∧
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
      (hC : 0 < Cstar) (hLs : p.val.val < 2 → L = 8),
    let T : PParabolic.IntrinsicData n p.val := ⟨Θ,L,Cstar,hΘ,hbΘ,hzero,hL,hC,hLs⟩
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (I : Finset ℕ), (∀ j ∈ I, 1 ≤ j) →
      ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
      (∀ j ∈ I, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
      let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        PParabolic.Capacity.Internal.Necessity.outerRemainder (Θᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)))
          (PParabolic.intrinsicRadius p.val j (q j) (hq j))
      let h := a / A
      ∀ (G : ℕ → Set (PParabolic.Space n × ℝ))
        (hG : ∀ j, IsCompact (G j)),
      (∀ j ∈ I, F j ⊆ interior (G j)) →
      (∀ j ∈ I, G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ
        Icc (-(9/2:ℝ)*PParabolic.intrinsicTime j) (-(3/2:ℝ)*PParabolic.intrinsicTime j)) →
      (∀ j ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ G j, r ≤ PParabolic.spatialLength z.1) →
      (∀ j ∈ I, ∀ R, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal ((C * B₀) * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) →
      ∀ ψi : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi j)) →
      (∀ j ∈ I, ∀ z, 0 ≤ ψi j z ∧ ψi j z ≤ h) →
      (∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn (ψi j) (fun _ => h) O) →
      (∀ j ∈ I, tsupport (ψi j) ⊆ G j) →
        let ψ : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψi else 0
        let H : ℝ := if I.Nonempty then h else 0
        ∃ b t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
          tsupport ψ ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc t₁ t₂ ∧
          ∃ U : PParabolic.Space n × ℝ → ℝ,
            (∀ T : ℝ,
              let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val
                (3*R₀) H b (max T t₂ + 1) + 3
              ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
                (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                    (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
            U (0,0) = 0 ∧ (∀ z, U z ≤ h) ∧
            ∀ j ∈ I, ∃ O, IsOpen O ∧ F j ⊆ O ∧ EqOn U (fun _ => h) O


private theorem remainderWaitingStatement_iff {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p ↔
      ∃ (L Cstar c₀ η : ℝ) (hL : 4 < L) (B₀ C A : ℝ),
        PParabolic.Boundary.Internal.Necessity.RemainderWaitingBody hn p L Cstar c₀ η hL B₀ C A := by
  constructor
  · rintro ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCp,hgrowth,A,hA,hwait⟩
    exact ⟨L,Cstar,c₀,η,hL,B₀,C,A,hrec,hB,hC,hCp,hgrowth,hA,hwait⟩
  · rintro ⟨L,Cstar,c₀,η,hL,B₀,C,A,hrec,hB,hC,hCp,hgrowth,hA,hwait⟩
    exact ⟨L,Cstar,c₀,η,hL,hrec,B₀,hB,C,hC,hCp,hgrowth,A,hA,hwait⟩

structure _root_.PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) where
  L : ℝ
  Cstar : ℝ
  c₀ : ℝ
  η : ℝ
  hL : 4 < L
  B₀ : ℝ
  C : ℝ
  A : ℝ
  body : PParabolic.Boundary.Internal.Necessity.RemainderWaitingBody hn p L Cstar c₀ η hL B₀ C A

theorem _root_.PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement.witness_exists {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (h : PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p) :
    Nonempty (PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) := by
  obtain ⟨L,Cstar,c₀,η,hL,B₀,C,A,hbody⟩ := (Wiener.Necessity.remainderWaitingStatement_iff hn p).mp h
  exact ⟨⟨L,Cstar,c₀,η,hL,B₀,C,A,hbody⟩⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness.statement {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    PParabolic.Boundary.Internal.Necessity.RemainderWaitingStatement hn p := by
  exact (Wiener.Necessity.remainderWaitingStatement_iff hn p).mpr
    ⟨w.L,w.Cstar,w.c₀,w.η,w.hL,w.B₀,w.C,w.A,w.body⟩
end Wiener.Necessity

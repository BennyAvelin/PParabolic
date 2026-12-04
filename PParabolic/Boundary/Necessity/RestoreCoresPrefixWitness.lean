/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RestoreCoresPrefix
public import PParabolic.Boundary.Necessity.RemainderWaitingWitness
public import PParabolic.Boundary.Necessity.UpperMainRestoreCoresWitness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology BigOperators

theorem _root_.PParabolic.Boundary.Internal.Necessity.restore_cores_prefix_display_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := (w.C * w.B₀)
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/w.A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by have := w.body.2.2.2.2.2.1; linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0)
    (∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → q j < a → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j →
        Site G O ψ θ hG hO j) ∧
      ∀ m : ℕ, N ≤ m →
        (∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
        (∀ j ∈ Finset.Icc N m, Site G O ψ θ hG hO j) ∧ Outcome G O ψ θ m) ∧
    ∀ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      ∀ m : ℕ, N ≤ m →
        (∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j) →
        (∀ j ∈ Finset.Icc N m, Site G O ψ θ hG hO j) → Outcome G O ψ θ m := by
  exact PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_fixed_prefix_of_witness hn p w

theorem _root_.PParabolic.Boundary.Internal.Necessity.restore_cores_prefix_witness_identities {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let c₀ := w.c₀
    let η := w.η
    let B₀ := w.B₀
    let C := w.C
    let A := w.A
    let B := C * B₀
    L = w.L ∧ Cstar = w.Cstar ∧ c₀ = w.c₀ ∧ η = w.η ∧
    B₀ = w.B₀ ∧ C = w.C ∧ A = w.A ∧ B = w.C * w.B₀ ∧
    0 < Cstar ∧ 0 < B₀ ∧ 0 < C ∧ 1 < A ∧ ∀ a : ℝ, a / A = a / w.A := by
  exact PParabolic.Boundary.Internal.Necessity.upper_main_witness_constant_identities hn p w
end Wiener.Necessity
end

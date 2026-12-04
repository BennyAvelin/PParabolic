/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularSmallTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Necessity

/-- Choose the actual fixed source neighborhoods and the small tail together. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_data_with_smallness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) (R0 : ℝ) (hR0 : 0 < R0) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < ε*a ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k + N0)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       C * (∑' k : ℕ, bseq k) < ε*a/2 ∧
       (∑' k : ℕ, bseq k) ≤
         K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) / (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) *
           (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧
         PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k + 1) ∧
         bseq (k + 1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N0 ≤ i),
          let dseq : ℕ → ℝ := fun k => dSource (k + N0)
          let base : ℤ := (N0 : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i - N0)
          ω i < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) = ρ ∧
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N0 ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) := by
  classical
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let K : ℝ := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let F : ℝ := K * ((1 + α) / (1 - α))
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hK : 0 < K := by dsimp [K, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  let δ : ℝ := min (ε * a / 2) ((ε * a / 2) / (C * F + 1))
  have hden : 0 < C * F + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : δ * (C * F + 1) ≤ ε * a / 2 := by
    calc
      δ * (C * F + 1) ≤ ((ε * a / 2) / (C * F + 1)) * (C * F + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
      _ = ε * a / 2 := div_mul_cancel₀ _ (ne_of_gt hden)
  obtain ⟨N, hN, hsmall, hseq, O, L, R, ψ, hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω δ hδ R0 hR0
  refine ⟨N,hN,?_,?_,O,L,R,ψ,hR,hgeo,hobs⟩
  · exact hsmall.trans_le ((min_le_left _ _).trans (by nlinarith [mul_pos hε ha]))
  · refine ⟨hseq.1,?_,hseq.2⟩
    have h1 := mul_le_mul_of_nonneg_left hseq.2.1 hC
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt hsmall) (mul_nonneg hC hF.le)
    have hstrict : C * F * δ < ε * a / 2 := by nlinarith [hδbound]
    calc
      C * (∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence α K
          (fun j : ℕ => (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha (j + N) +
            (1 / 2 : ℝ) ^ (j + N))) k) ≤
          C * (F * (∑' j : ℕ, (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha (j + N) +
            (1 / 2 : ℝ) ^ (j + N)))) := h1
      _ ≤ C * F * δ := by nlinarith
      _ < ε * a / 2 := hstrict
end Wiener.Necessity
end

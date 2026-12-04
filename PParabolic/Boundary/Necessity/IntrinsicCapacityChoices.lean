/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Boundary.Necessity.IntrinsicCapacityApplications
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set

/-- The statement that finite-cylinder Riesz mass is monotone under compact-set
inclusion and under an increase in height, with the other capacity data fixed. -/
def _root_.PParabolic.Boundary.Internal.Necessity.necExtCapacitySetHeightStatement {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) : Prop :=
  (∀ (dsmall dlarge : PParabolic.CapacityDatum n),
    dsmall.radius = dlarge.radius → dsmall.bottom = dlarge.bottom →
    dsmall.top = dlarge.top → dsmall.height = dlarge.height →
    dsmall.compactSet ⊆ dlarge.compactSet →
    ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dsmall)
      (Subtype.val ⁻¹' dsmall.compactSet)).toReal ≤
    ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dlarge)
      (Subtype.val ⁻¹' dlarge.compactSet)).toReal) ∧
  (∀ (dsmall dlarge : PParabolic.CapacityDatum n),
    dsmall.radius = dlarge.radius → dsmall.bottom = dlarge.bottom →
    dsmall.top = dlarge.top → dsmall.compactSet = dlarge.compactSet →
    dsmall.height ≤ dlarge.height →
    ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dsmall)
      (Subtype.val ⁻¹' dsmall.compactSet)).toReal ≤
    ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dlarge)
      (Subtype.val ⁻¹' dlarge.compactSet)).toReal)

/-- For intrinsic compact data, `capc_a` equals the Riesz mass of the associated
finite-cylinder compact reduction. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.capc_a_generic_CompactData_bridge {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (q : ℝ) (hq : 0 < q) :
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq =
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d)
        (Subtype.val ⁻¹' d.compactSet)).toReal := by
  rfl

theorem _root_.PParabolic.Boundary.Internal.Necessity.regularized_sequence_le_tsum {α K : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (j : ℕ) :
    PParabolic.Capacity.Necessity.regularizedSequence α K d j ≤ K * ∑' i : ℕ, d i := by
  have hterm (i : ℕ) :
      0 ≤ PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i + 1) ∧
      PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i + 1) ≤ 1 := by
    unfold PParabolic.Capacity.Internal.Necessity.regularizationKernel
    exact ⟨pow_nonneg hα.le _, pow_le_one₀ hα.le hα1.le⟩
  have hrow : Summable (fun i : ℕ => PParabolic.Capacity.Internal.Necessity.regularizationKernel α j (i + 1) * d i) :=
    hs.of_nonneg_of_le
      (fun i => mul_nonneg (hterm i).1 (hd i))
      (fun i => mul_le_of_le_one_left (hd i) (hterm i).2)
  have hsum := Summable.tsum_le_tsum
    (fun i => mul_le_of_le_one_left (hd i) (hterm i).2) hrow hs
  unfold PParabolic.Capacity.Necessity.regularizedSequence
  exact mul_le_mul_of_nonneg_left hsum hK.le

/-- Assuming `hd`, `hs`, `hne`, `hidx`, `hdi`, `hωd`, and `hsmall`, the
regularized increment and wider radius satisfy the stated scale and failed-test
capacity estimates. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_source_choice_facts {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (base : ℤ) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (i j : ℕ) (hj : 1 ≤ j)
    (hidx : base + (i + 1) = (j : ℤ)) (hdi : 0 < d i)
    (hωd : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j < d i)
    (hsmall : PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) < a) :
    ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i =
        PParabolic.Capacity.Necessity.regularizationGamma p.val * PParabolic.Capacity.Necessity.regularizedSequence
          (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i ∧
      2 * d i ≤ PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
      PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i ≤
        K * (∑' k : ℕ, d k) ∧
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ≤
        PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j <
        PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ∧
      PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i < a ∧
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
        2 * PParabolic.Capacity.Necessity.intrinsicRadius p.val
          (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base + i) ∧
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
        PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) (j : ℤ) ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j
          (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq ≤
        T.threshold * PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i *
          (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) (j : ℤ)) ^ n := by
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inl ⟨hpc, hp2⟩
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let γ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  have hα : 0 < α := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hγ : 0 < γ := by
    dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]
    positivity
  have hdom := PParabolic.Capacity.Internal.Necessity.regularized_dominates_d base p.val K p.pos hp2 hK hKlarge
    d hd hs i hdi
  have hqpos : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i :=
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) hdi) hdom.2.2.2
  have hsmallSeq := PParabolic.Boundary.Internal.Necessity.regularized_sequence_le_tsum hα hα1 hK d hd hs i
  have hscale := PParabolic.Capacity.Internal.Necessity.regularized_wider_scale base p.val K p.pos hp2 hK d hd hs hne i
  have hqsum : PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i ≤
      PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) := by
    rw [hscale.2]
    calc
      γ * PParabolic.Capacity.Necessity.regularizedSequence α K d i ≤ γ * (K * ∑' k : ℕ, d k) :=
        mul_le_mul_of_nonneg_left hsmallSeq hγ.le
      _ = PParabolic.Capacity.Necessity.regularizationGamma p.val * K * (∑' k : ℕ, d k) := by
        dsimp [γ, α]
        ring
  have hqa : PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i < a := lt_of_le_of_lt hqsum hsmall
  have hreg := PParabolic.Capacity.Internal.Necessity.regularized_wider_radius_eq_intrinsic hn p hp hp2 T a ha
    base K hK hKlarge d hd hs hne i j hj hidx hdi hωd hqa.le
  rcases hreg with ⟨hq, hωq, hradius, _hcap⟩
  have hdirect := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha j hj
    (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq hqa.le hωq
  have hfailed := PParabolic.Boundary.Internal.Necessity.intrinsic_capacity_failed_test hn p hp T a ha j hj
    (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) (PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) (j : ℤ)) hq hqa.le hωq hdirect.2.symm
  have hsourceRho : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i =
      2 * PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i)
        (base + i) := rfl
  exact ⟨hq, hscale.2, hdom.2.2.2, hsmallSeq, hqsum, hωq, hqa,
    hsourceRho, hradius.trans hdirect.2,
    hfailed⟩

private theorem intrinsic_omega_nonneg_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j := by
  classical
  change 0 ≤ sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0})
  have hB : BddAbove
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  exact le_csSup hB (Or.inr (Set.mem_singleton 0))

/-- Assuming `hzero`, `hsSource`, `hωd`, and `hbudget`, the regularized increments
on the present indices satisfy the stated size, radius, threshold, and
failed-test capacity bounds. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_source_present_choice_facts {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (N : ℕ) (hN : 1 ≤ N) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K)
    (present : Set ℕ) (dSource : ℕ → ℝ)
    (hzero : ∀ k, k ∉ present → dSource (N + k) = 0)
    (hsSource : Summable (fun k : ℕ => dSource (N + k)))
    (hωd : ∀ k, k ∈ present →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha (N + k) <
        dSource (N + k))
    (hbudget : (∑' k : ℕ, dSource (N + k)) ≤
      a / (2 * PParabolic.Capacity.Necessity.regularizationGamma p.val * K)) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
    let K : ℝ := K
    let base : ℤ := (N : ℤ) - 1
    let d : ℕ → ℝ := fun k => dSource (N + k)
    (∀ k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence α K d k ≤ K * (∑' i : ℕ, d i)) ∧
    ∀ i : ℕ, i ∈ present →
      let j : ℕ := N + i
      let q : ℝ := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
      let ρ : ℝ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
      dSource (N + i) ≤ α * a / 4 ∧ dSource (N + i) < a ∧
      ∃ hq : 0 < q,
        q = γ * PParabolic.Capacity.Necessity.regularizedSequence α K d i ∧
        2 * dSource (N + i) ≤ q ∧
        PParabolic.Capacity.Necessity.regularizedSequence α K d i ≤ K * (∑' k : ℕ, d k) ∧
        q ≤ γ * K * (∑' k : ℕ, d k) ∧
        ω (N + i) < q ∧ q < a ∧
        ρ = 2 * PParabolic.Capacity.Necessity.intrinsicRadius p.val
          (PParabolic.Capacity.Necessity.regularizedSequence α K d i) (base + i) ∧
        ρ = PParabolic.Capacity.Necessity.intrinsicRadius p.val q (j : ℤ) ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq ≤
          T.threshold * q * (PParabolic.Capacity.Necessity.intrinsicRadius p.val q (j : ℤ)) ^ n := by
  classical
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inl ⟨hpc, hp2⟩
  let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
  let α : ℝ := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let γ : ℝ := PParabolic.Capacity.Necessity.regularizationGamma p.val
  let K : ℝ := K
  let base : ℤ := (N : ℤ) - 1
  let d : ℕ → ℝ := fun k => dSource (N + k)
  have hα : 0 < α := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    positivity
  have hγ : 0 < γ := by
    dsimp [γ, PParabolic.Capacity.Necessity.regularizationGamma]
    positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith [hp2]))
  have hK : 0 < K := hK
  have hKlarge : 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val) ≤ K :=
    hKlarge
  have hdeq (k : ℕ) : d k = dSource (N + k) := rfl
  have hdSource (k : ℕ) : 0 ≤ dSource (N + k) := by
    by_cases hk : k ∈ present
    · have hω0 := Wiener.Necessity.intrinsic_omega_nonneg_source hn p hp T a ha (N + k)
      exact le_trans hω0 (hωd k hk).le
    · rw [hzero k hk]
  have hs : Summable d := hsSource
  have hd (k : ℕ) : 0 ≤ d k := hdSource k
  have htail : (∑' k : ℕ, d k) ≤ a / (2 * γ * K) := by
    simpa only [d, γ, K] using hbudget
  have hGK : 0 < γ * K := mul_pos hγ hK
  have hprod : 2 ≤ K * (α * γ) := by
    apply (div_le_iff₀ (mul_pos hα hγ)).mp
    simpa only [α, γ] using hKlarge
  have hsmallCoefficient : 1 / (2 * γ * K) ≤ α / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * γ * K)).2
    nlinarith [hprod]
  have hdiSmall (i : ℕ) : dSource (N + i) ≤ α * a / 4 := by
    calc
      dSource (N + i) = d i := rfl
      _ ≤ ∑' k : ℕ, d k := hs.le_tsum i (fun k _ => hd k)
      _ ≤ a / (2 * γ * K) := htail
      _ = (1 / (2 * γ * K)) * a := by ring
      _ ≤ (α / 4) * a := mul_le_mul_of_nonneg_right hsmallCoefficient ha.le
      _ = α * a / 4 := by ring
  have hdiLess (i : ℕ) : dSource (N + i) < a := by
    have hαa : α * a < a := by nlinarith [mul_lt_mul_of_pos_right hα1 ha]
    exact lt_of_le_of_lt (hdiSmall i) (by nlinarith)
  have hsmall : γ * K * (∑' k : ℕ, d k) < a := by
    calc
      γ * K * (∑' k : ℕ, d k) ≤ γ * K * (a / (2 * γ * K)) :=
        mul_le_mul_of_nonneg_left htail hGK.le
      _ = a / 2 := by field_simp [ne_of_gt hGK]
      _ < a := by linarith
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k
    exact PParabolic.Boundary.Internal.Necessity.regularized_sequence_le_tsum hα hα1 hK d hd hs k
  · intro i hi
    let j : ℕ := N + i
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hidx : base + (i + 1) = (j : ℤ) := by dsimp [base, j]; omega
    have hdpos : 0 < d i := by
      have hω0 := Wiener.Necessity.intrinsic_omega_nonneg_source hn p hp T a ha (N + i)
      exact lt_of_le_of_lt hω0 (hωd i hi)
    have hωdi : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < d i := by
      dsimp [j, d]
      exact hωd i hi
    have hne : ∃ k : ℕ, 0 < d k := ⟨i, hdpos⟩
    have hfacts := PParabolic.Boundary.Internal.Necessity.singular_source_choice_facts hn p hpc hp2 T a ha
      base K hK hKlarge d hd hs hne i j hj hidx hdpos hωdi hsmall
    dsimp [j, ω, α, γ, base, d] at hfacts ⊢
    refine ⟨hdiSmall i, hdiLess i, ?_⟩
    simpa only [d] using hfacts
/-- Assuming `hpresent1`, `hωb`, and `hba`, each present index in the degenerate
range satisfies the failed-test capacity bound with increment `bSource j` and
the corresponding intrinsic radius. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.regular_source_present_choice_facts {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (present : Set ℕ)
    (bSource : ℕ → ℝ)
    (hpresent1 : ∀ j, j ∈ present → 1 ≤ j)
    (hωb : ∀ j, j ∈ present →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j < bSource j)
    (hba : ∀ j, j ∈ present → bSource j < a) :
    let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inr hp2
    ∀ j : ℕ, j ∈ present →
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < bSource j ∧
      bSource j < a ∧
      ∃ hq : 0 < bSource j,
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j (bSource j) hq ≤
          T.threshold * bSource j * (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bSource j) (j : ℤ)) ^ n ∧
        PParabolic.intrinsicRadius p j (bSource j) hq =
          PParabolic.Capacity.Necessity.intrinsicRadius p.val (bSource j) (j : ℤ) := by
  let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    Or.inr hp2
  dsimp only
  intro j hj
  have hω0 := Wiener.Necessity.intrinsic_omega_nonneg_source hn p hp T a ha j
  have hωq := hωb j hj
  have hqa := hba j hj
  have hq : 0 < bSource j := lt_of_le_of_lt hω0 hωq
  have hdirect := PParabolic.Capacity.Internal.Necessity.direct_source_radius_and_cap_bound hn p hp T a ha j
    (hpresent1 j hj) (bSource j) hq hqa.le hωq
  exact ⟨hωq, hqa, hq,
    (by simpa only [hdirect.2] using hdirect.1), hdirect.2⟩

/-- The inner core of the truncated complement lies in the intrinsic compact;
the corresponding failed-test capacity estimate holds for the same `q` and
intrinsic radius. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_innerCore_in_intrinsicCompact_and_failed_test {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (R0 : ℝ) (q : ℝ) (hq : 0 < q)
    (hqa : q ≤ a)
    (hωq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q) :
    PParabolic.Capacity.Internal.Necessity.innerCore
        (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ))))
        (PParabolic.intrinsicRadius p j q hq) ⊆
      PParabolic.intrinsicTestSet T j q hq ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a ha j q hq ≤
      T.threshold * q * (PParabolic.intrinsicRadius p j q hq) ^ n := by
  let ρ := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)
  have hρ : 0 < ρ := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have htime : PParabolic.intrinsicTime j = s := by
    simp [s, PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have hcore :
      PParabolic.Capacity.Internal.Necessity.innerCore
          (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4 * s) (-2 * s))) ρ ⊆
        PParabolic.intrinsicTestSet T j q hq := by
    intro z hz
    have hE : z ∈ T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * s) (-2 * s)) := hz.1
    have hx : PParabolic.spatialLength z.1 ≤ ρ := hz.2
    have hclose : z.1 ∈ closure (PParabolic.euclideanBall ρ) := by
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source ρ hρ]
      exact hx
    change z ∈ T.thetaᶜ ∧ z.1 ∈ closure (PParabolic.euclideanBall ρ) ∧
      z.2 ∈ Icc (-4 * PParabolic.intrinsicTime j)
        (-2 * PParabolic.intrinsicTime j)
    refine ⟨hE.1, hclose, ?_⟩
    simpa only [htime] using hE.2.2
  have hfail := PParabolic.Boundary.Internal.Necessity.intrinsic_capacity_failed_test hn p hp T a ha j hj q ρ hq hqa hωq rfl
  exact ⟨by simpa only [ρ] using hcore, by simpa only [ρ] using hfail⟩


/-- Assuming `hCapacity` gives set and height monotonicity of finite-cylinder
Riesz mass, the inner core has compact data with the intrinsic cylinder
parameters and satisfies the failed-test capacity bound. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_innerCore_capacity_estimate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a R0 : ℝ)
    (ha : 0 < a) (_hR0 : 0 < R0)
    (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q)
    (hqa : q ≤ a)
    (hωq : PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j < q)
    (hCapacity : PParabolic.Boundary.Internal.Necessity.necExtCapacitySetHeightStatement hn p hp) :
    let ρ := PParabolic.intrinsicRadius p j q hq
    let E := T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    let C := PParabolic.Capacity.Internal.Necessity.innerCore E ρ
    let dK := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    ∃ dC : PParabolic.CapacityDatum n,
      dC.radius = dK.radius ∧ dC.bottom = dK.bottom ∧
      dC.top = dK.top ∧ dC.height = dK.height ∧ dC.compactSet = C ∧
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dC)
        (Subtype.val ⁻¹' dC.compactSet)).toReal ≤
        T.threshold * q * ρ ^ n := by
  classical
  dsimp only
  let ρ := PParabolic.intrinsicRadius p j q hq
  let E : Set (PParabolic.Space n × ℝ) := T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
      Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
  let C : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.Internal.Necessity.innerCore E ρ
  let dK : PParabolic.CapacityDatum n :=
    PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hclosedBall_eq :
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} =
        (PParabolic.HilbertVec.continuousLinearEquivVec n) ''
          Metric.closedBall (0 : PParabolic.HilbertVec n) R0 := by
    ext x
    constructor
    · intro hx
      change PParabolic.spatialLength x ≤ R0 at hx
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVec_toVec] using hx
    · rintro ⟨x, hx, rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec x) ≤ R0
      simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVec_toVec] using hx
  have hballCompact : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} := by
    rw [hclosedBall_eq]
    exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) R0).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hbandCompact : IsCompact
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ))) :=
    hballCompact.prod isCompact_Icc
  have hEclosed : IsClosed E :=
    T.isOpen.isClosed_compl.inter hbandCompact.isClosed
  have hEcompact : IsCompact E :=
    hbandCompact.of_isClosed_subset hEclosed inter_subset_right
  have hspaceContinuous : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hCcompact : IsCompact C := by
    apply hEcompact.inter_right
    exact isClosed_le hspaceContinuous continuous_const
  have hsource := PParabolic.Boundary.Internal.Necessity.source_innerCore_in_intrinsicCompact_and_failed_test
    hn p hp T a ha j hj R0 q hq hqa hωq
  have hCsubK : C ⊆ dK.compactSet := by
    simpa only [C, E, ρ, dK, PParabolic.Capacity.Sufficiency.intrinsicCapacityData] using hsource.1
  have hCsubQ : C ⊆ PParabolic.Capacity.cylinder dK :=
    hCsubK.trans dK.subset
  let dC : PParabolic.CapacityDatum n :=
    { dK with compactSet := C, isCompact := hCcompact, subset := hCsubQ }
  have hmono := hCapacity.1 dC dK rfl rfl rfl rfl hCsubK
  have hfailed :
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dK)
        (Subtype.val ⁻¹' dK.compactSet)).toReal ≤ T.threshold * q * ρ ^ n := by
    simpa only [dK, PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a,
      PParabolic.Capacity.Sufficiency.intrinsicCapacityData] using hsource.2
  have hcap :
      ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dC)
        (Subtype.val ⁻¹' dC.compactSet)).toReal ≤ T.threshold * q * ρ ^ n :=
    hmono.trans hfailed
  exact ⟨dC, rfl, rfl, rfl, rfl, rfl, hcap⟩

end Wiener.Necessity

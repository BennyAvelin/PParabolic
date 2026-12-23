/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.WholeSpace.Geometry
public import PParabolic.Coefficient.Wiener.Singular.Definitions
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
import PParabolic.Boundary.Necessity.IntrinsicNecessityComplementDyadicCover
import PParabolic.Coefficient.Obstacle.LowerPoisson
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Wiener.Sufficiency.Upper
import PParabolic.Coefficient.WholeSpace.ExhaustionProofs
import PParabolic.Coefficient.Wiener.Sufficiency.Perron
import PParabolic.Coefficient.WholeSpace.Restoration
import PParabolic.Coefficient.Wiener.Singular.Perron
import PParabolic.Coefficient.Wiener.Singular.Scales
import PParabolic.Coefficient.Wiener.Singular.Obstacles
import PParabolic.Coefficient.Wiener.Singular.Iteration
import PParabolic.Coefficient.Penalty.Approximation

/-! Heights, complementary pieces, small tails, and fixed obstacles for intrinsic necessity. -/

public section

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology
open PParabolic.Capacity.Necessity (regularizationAlpha regularizationGamma)

open PParabolic.Capacity.Internal.Necessity (regularizedWiderRadius regularizedIntrinsicQ)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

-- The source fixes the trial parameters and convergent series before choosing the height.
set_option linter.unusedVariables false in
/-- The necessity height uses the supplied cumulative upper-bound ratio `Ared` for `p > 2`
and the full trial height for `p < 2`, with the same complementary strips in both cases. -/
theorem necessity_height_and_pieces (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ared : ℝ) (hAred : 1 < Ared) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hsum : Summable (fun k : ℕ =>
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨k + 1, Nat.succ_pos k⟩)) :
    ∃ h : ℝ, 0 < h ∧ (2 < p.val → h = a / Ared) ∧ (p.val < 2 → h = a) ∧
      ∀ j : {j : ℕ // 0 < j}, Internal.finiteComplementPiece Θ.carrier R₀ j =
        Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4 * intrinsicTime j.val) (-2 * intrinsicTime j.val)) := by
  have hpieces := Internal.finiteComplementPiece_eq Θ.carrier Θ.isOpen hzero R₀ hR₀
  rcases (isWienerExponent_iff n p).mp hp with ⟨_, hp_lt⟩ | hp_gt
  · exact ⟨a, ha, fun h => (lt_asymm hp_lt h).elim, fun _ => rfl, hpieces⟩
  · exact ⟨a / Ared, div_pos ha (lt_trans zero_lt_one hAred), fun _ => rfl,
      fun h => (lt_asymm hp_gt h).elim, hpieces⟩

set_option linter.unusedVariables false in
/-- A convergent intrinsic Wiener series has a strictly dominating regularized
tail with both the height budget and the pointwise iteration budget. -/
theorem singular_small_tail (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (C : ℝ) (hCpos : 0 < C) (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (a : ℝ) (ha : 0 < a)
    (hsum : Summable (fun k : ℕ =>
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨k + 1, Nat.succ_pos k⟩)) :
    ∃ (N : ℕ) (hN : 0 < N) (d : ℕ → ℝ), let b := regularizedTail p N K d
      Summable d ∧
        (∀ i : ℕ, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
          ⟨N + i, by omega⟩ < d i) ∧
        (∑' i, d i) ≤ ε * a ∧
        (∀ j : ℤ, (N : ℤ) - 1 ≤ j → 0 < b j ∧
          regularizationAlpha p.val * b j ≤ b (j + 1) ∧
          b (j + 1) ≤ (regularizationAlpha p.val)⁻¹ * b j) ∧
        Summable (fun k : ℕ => b ((N : ℤ) - 1 + (k : ℤ))) ∧
        C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) < a / 4 := by
  let ω := intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
  have hω (j : {j : ℕ // 0 < j}) : 0 ≤ ω j := by
    unfold ω intrinsicWienerTerm
    apply le_csSup
    · refine ⟨a, ?_⟩
      rintro q (⟨_, hqa, _⟩ | hq)
      · exact hqa
      · rw [Set.mem_singleton_iff.mp hq]
        exact ha.le
    · exact Or.inr rfl
  let padded (k : ℕ) : ℝ := ω ⟨k + 1, Nat.succ_pos k⟩ + (1 / 2 : ℝ) ^ k
  have hpadded : Summable padded :=
    hsum.add (summable_geometric_of_abs_lt_one (by norm_num))
  let α := regularizationAlpha p.val
  have hα : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁ : α < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hp₂)))
  let M := K * ((1 + α) / (1 - α))
  have hM : 0 < M :=
    mul_pos hK (div_pos (add_pos zero_lt_one hα) (sub_pos.mpr hα₁))
  let δ := min (ε * a) ((a / 4) / (C * M))
  have hδ : 0 < δ := lt_min (mul_pos hε ha) (div_pos (by positivity) (mul_pos hCpos hM))
  have htail : Tendsto (fun m : ℕ => ∑' i, padded (i + m)) atTop (𝓝 0) :=
    tendsto_sum_nat_add padded
  obtain ⟨m, hm⟩ := ((tendsto_order.1 htail).2 δ hδ).exists
  let d (i : ℕ) := padded (i + m)
  have hds : Summable d := (summable_nat_add_iff m).2 hpadded
  have hslack (i : ℕ) : 0 < (1 / 2 : ℝ) ^ (i + m) := pow_pos (by norm_num) _
  have hdpos (i : ℕ) : 0 < d i := add_pos_of_nonneg_of_pos (hω _) (hslack i)
  have hdnonneg (i : ℕ) : 0 ≤ d i := (hdpos i).le
  have hbudget : (∑' i, d i) < δ := hm
  obtain ⟨hratios, ⟨hbsum, hb_le⟩, _⟩ :=
    regularize_sequence hn p hp hp₂ (m + 1) K hK d hdnonneg hds
      (hds.tsum_pos hdnonneg 0 (hdpos 0))
  refine ⟨m + 1, Nat.succ_pos m, d, hds, ?_,
    hbudget.le.trans (min_le_left _ _), hratios, hbsum, ?_⟩
  · intro i
    have hindex : (⟨m + 1 + i, by omega⟩ : {j : ℕ // 0 < j}) =
        ⟨i + m + 1, Nat.succ_pos (i + m)⟩ :=
      Subtype.ext (show m + 1 + i = i + m + 1 by omega)
    change ω ⟨m + 1 + i, _⟩ < ω ⟨i + m + 1, _⟩ + (1 / 2 : ℝ) ^ (i + m)
    rw [hindex]
    exact lt_add_of_pos_right _ (hslack i)
  · have hsmall_sum : (∑' i, d i) < (a / 4) / (C * M) :=
      hbudget.trans_le (min_le_right _ _)
    have hmul := (lt_div_iff₀ (mul_pos hCpos hM)).mp hsmall_sum
    calc
      _ ≤ C * (M * ∑' i, d i) := mul_le_mul_of_nonneg_left hb_le hCpos.le
      _ = (∑' i, d i) * (C * M) := by rw [← mul_assoc, mul_comm (C * M)]
      _ < a / 4 := hmul

-- The restoration constant and admissible height ratio are fixed before the tail.
set_option linter.unusedVariables false in
/-- A convergent degenerate Wiener series admits strict trial increments below the
trial height whose tail fits the core restoration budget (`eq:small-tail`). -/
theorem degenerate_small_tail (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (C : ℝ) (hCpos : 0 < C) (Ared : ℝ) (hAred : 1 < Ared)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a)
    (hsum : Summable (fun k : ℕ =>
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨k+1, Nat.succ_pos k⟩)) :
    ∃ (N : ℕ) (hN : 0 < N) (d : ℕ → ℝ), Summable d ∧
      (∀ i : ℕ, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨N+i, by omega⟩ < d i) ∧ (∀ i : ℕ, d i < a) ∧
      C * (∑' i, d i) < (a/Ared)/4 := by
  let ω := intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
  have hω (j : {j : ℕ // 0 < j}) : 0 ≤ ω j := by
    unfold ω intrinsicWienerTerm
    apply le_csSup
    · refine ⟨a, ?_⟩
      rintro q (⟨_, hqa, _⟩ | hq)
      · exact hqa
      · rw [Set.mem_singleton_iff.mp hq]
        exact ha.le
    · exact Or.inr rfl
  let padded (k : ℕ) : ℝ := ω ⟨k + 1, Nat.succ_pos k⟩ + (1 / 2 : ℝ) ^ k
  have hpadded : Summable padded :=
    hsum.add (summable_geometric_of_abs_lt_one (by norm_num))
  have hheight : 0 < (a / Ared) / 4 :=
    div_pos (div_pos ha (lt_trans zero_lt_one hAred)) (by norm_num)
  let δ := min a (((a / Ared) / 4) / C)
  have hδ : 0 < δ := lt_min ha (div_pos hheight hCpos)
  have htail : Tendsto (fun m : ℕ => ∑' i, padded (i + m)) atTop (𝓝 0) :=
    tendsto_sum_nat_add padded
  obtain ⟨m, hm⟩ := ((tendsto_order.1 htail).2 δ hδ).exists
  let d (i : ℕ) := padded (i + m)
  have hds : Summable d := (summable_nat_add_iff m).2 hpadded
  have hdnonneg (i : ℕ) : 0 ≤ d i := add_nonneg (hω _) (pow_nonneg (by norm_num) _)
  have hbudget : (∑' i, d i) < δ := hm
  refine ⟨m + 1, Nat.succ_pos m, d, hds, ?_, ?_, ?_⟩
  · intro i
    have hindex : (⟨m + 1 + i, by omega⟩ : {j : ℕ // 0 < j}) =
        ⟨i + m + 1, Nat.succ_pos (i + m)⟩ :=
      Subtype.ext (show m + 1 + i = i + m + 1 by omega)
    change ω ⟨m + 1 + i, _⟩ < ω ⟨i + m + 1, _⟩ + (1 / 2 : ℝ) ^ (i + m)
    rw [hindex]
    exact lt_add_of_pos_right _ (pow_pos (by norm_num) _)
  · intro i
    have hi : d i ≤ ∑' j, d j := by
      simpa only [Finset.sum_singleton] using
        hds.sum_le_tsum {i} (fun j _ => hdnonneg j)
    exact hi.trans_lt (hbudget.trans_le (min_le_left _ _))
  · rw [mul_comm C]
    exact (lt_div_iff₀ hCpos).mp (hbudget.trans_le (min_le_right _ _))

/-- Enlarge a fixed reference to contain the past closure of the Perron domain. -/
private theorem exists_necessity_reference (Θ : PerronDomain n) (Q₀ : ReferenceCylinder n) :
    ∃ Q : ReferenceCylinder n, Q.bottom ≤ Q₀.bottom ∧ cylinder Q₀ ⊆ cylinder Q ∧
      closure Θ.carrier ∩ {z | z.2 ≤ 0} ⊆ cylinder Q := by
  let S : Set (Space n × ℝ) :=
    closure Θ.carrier ∪ (closure Q₀.domain.carrier ×ˢ Icc Q₀.bottom Q₀.top)
  have hS : IsCompact S := Θ.isBounded.isCompact_closure.union
    (Q₀.domain.isBounded.isCompact_closure.prod isCompact_Icc)
  obtain ⟨r, hr⟩ := hS.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  obtain ⟨t, ht⟩ := hS.bddBelow_image continuous_snd.continuousOn
  let R := max r 0 + 1
  let B := min t Q₀.bottom - 1
  let T := max Q₀.top 0 + 1
  have hR : max r 0 < R := lt_add_one _
  have hB : B < min t Q₀.bottom := sub_lt_self _ zero_lt_one
  have hT : max Q₀.top 0 < T := lt_add_one _
  have hbot : B < Q₀.bottom := hB.trans_le (min_le_right _ _)
  have htop : Q₀.top < T := (le_max_left _ _).trans_lt hT
  let Q : ReferenceCylinder n := ⟨ReferenceDomain.ofBall R ((le_max_right _ _).trans_lt hR),
    B, T, hbot.trans (Q₀.bottom_lt_top.trans htop)⟩
  have hspace (z : Space n × ℝ) (hz : z ∈ S) : spatialLength z.1 < R :=
    (hr ⟨z, hz, rfl⟩).trans_lt ((le_max_left _ _).trans_lt hR)
  refine ⟨Q, hbot.le, ?_, ?_⟩
  · intro z hz
    have hzS : z ∈ S := Or.inr ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    exact ⟨hspace z hzS, hbot.trans hz.2.1, hz.2.2.trans htop⟩
  · intro z hz
    have hzS : z ∈ S := Or.inl hz.1
    exact ⟨hspace z hzS, hB.trans_le ((min_le_left _ _).trans (ht ⟨z, hzS, rfl⟩)),
      hz.2.trans_lt ((le_max_right _ _).trans_lt hT)⟩

set_option linter.unusedVariables false in
/-- Fix the singular tail neighborhoods and their common reference before forming
the finite obstacle potentials. -/
theorem singular_fixed_obstacles (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i : ℕ, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
      a ha ⟨N+i, by omega⟩ < d i) (hsum : (∑' i, d i) ≤ ε*a) :
    let b := regularizedTail p N K d;
    let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
    let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
    ∃ (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
      (ψ : ℕ → Space n × ℝ → ℝ) (Q : ReferenceCylinder n)
      (hΘQ : closure Θ.carrier ∩ {z | z.2 ≤ 0} ⊆ cylinder Q) (V : ℕ → Space n × ℝ → ℝ),
      (∀ i : ℕ, (∃ (hqi : 0 < q i) (hqai : q i ≤ a),
        (inner i).toReferenceCylinder = (CapacityDatum.ofBall
          (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha
            ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧ tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i) ∧
      (0 ∈ cylinder Q ∧ Q.bottom < -10 * intrinsicTime N ∧
        (∀ i : ℕ, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q)) ∧
      (∀ m : ℕ, N ≤ m → ∃ ψmax : ObstacleDatum Q.domain Q.bottom,
        ψmax.function = finiteObstacle (Finset.range (m+1-N)) ψ ∧
        ∀ z : continuation Q.domain Q.bottom, (V m z.val : EReal) =
          balayage p A Q.domain Q.bottom ψmax z) := by
  classical
  intro b w q
  have hI : (univ : Set ℕ) = univ ∨ ∃ m : ℕ, (univ : Set ℕ) = Iic m := Or.inl rfl
  have hpad : ∀ i ∉ (univ : Set ℕ), d i = 0 := fun i hi => (hi (mem_univ i)).elim
  obtain ⟨inner, outer, ψ, hfamily, hbound, _⟩ :=
    singular_fixed_neighborhoods hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀ hR₀
      N hN univ hI K hK hKlarge ε hε hsmall d hd hds hdpos (fun i _ => habove i) hpad hsum
  obtain ⟨Q₀, _, hbottom, htrials, hslabs⟩ :=
    singular_reference_fit hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀ hR₀
      N hN univ hI K hK hKlarge ε hε hsmall d hd hds hdpos (fun i _ => habove i) hpad hsum
      inner outer ψ hfamily hbound
  obtain ⟨Q, hQbottom, hQQ, hΘQ⟩ := exists_necessity_reference Θ Q₀
  have hfit (i : ℕ) : closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q :=
    (htrials i (mem_univ i)).trans hQQ
  have hcutoff (i : ℕ) : Continuous (ψ i) ∧ (∀ z, ψ i z ≤ a) ∧
      IsCompact ((inner i).compactSet ∪ outer i) ∧
      tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i := by
    obtain ⟨_, _, _, _, _, _, hou, _, _, _, hsmooth, hψ, _, hsup⟩ := hfamily i (mem_univ i)
    exact ⟨hsmooth.continuous, fun z => (hψ z).2, (inner i).isCompact.union hou, hsup⟩
  have hmax (m : ℕ) : ∃ φ : ObstacleDatum Q.domain Q.bottom,
      φ.function = finiteObstacle (Finset.range (m+1-N)) ψ ∧ ∀ z, φ.function z ≤ a := by
    let J := Finset.range (m+1-N)
    obtain ⟨_, hheight, hsupport⟩ := Internal.finiteObstacle_properties J ψ a ha.le
      (fun i _ => (hcutoff i).1) (fun i _ => (hcutoff i).2.1)
    have hcompact : IsCompact (⋃ i ∈ J, (inner i).compactSet ∪ outer i) :=
      J.isCompact_biUnion (fun i _ => (hcutoff i).2.2.1)
    have hsub : tsupport (finiteObstacle J ψ) ⊆ ⋃ i ∈ J, (inner i).compactSet ∪ outer i := by
      intro z hz
      obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.mp (hsupport hz)
      exact mem_iUnion₂.mpr ⟨i, hi, (hcutoff i).2.2.2 hz'⟩
    have hq : (⋃ i ∈ J, (inner i).compactSet ∪ outer i) ⊆ cylinder Q := by
      intro z hz
      obtain ⟨i, _, hz'⟩ := mem_iUnion₂.mp hz
      exact hfit i (union_subset_union ((inner i).subset.trans subset_closure) Subset.rfl hz')
    exact ⟨⟨finiteObstacle J ψ, fun z => (hheight z).1,
      ⟨a, by rintro _ ⟨z, rfl⟩; exact (hheight z).2⟩,
      hcompact.of_isClosed_subset isClosed_closure hsub,
      hsub.trans (hq.trans (cylinder_subset_continuation Q))⟩, rfl, fun z => (hheight z).2⟩
  choose χ hχ using hmax
  let U := continuation Q.domain Q.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  let V (m : ℕ) (z : Space n × ℝ) : ℝ :=
    (Analysis.Comparison.lowerRegularization U
      (Internal.pointwiseReduction p A U (χ m).function) z).toReal
  have hz0 : (0 : Space n × ℝ) ∈ cylinder Q :=
    hΘQ ⟨frontier_subset_closure hzero, by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩
  refine ⟨inner, outer, ψ, Q, hΘQ, V, fun i => hfamily i (mem_univ i),
    ⟨hz0, hQbottom.trans_lt hbottom, hfit, fun j hj => (hslabs j hj).trans hQQ⟩, ?_⟩
  intro m _
  refine ⟨χ m, (hχ m).1, fun z => Internal.coe_toReal_of_mem_Icc (a := a) ?_⟩
  refine ⟨balayage_nonneg p A (χ m) z, ?_⟩
  let majorant : Internal.pointwiseMajorants p A U (χ m).function :=
    ⟨fun _ => (a : EReal), (Internal.realConstants hn p hp ν Λ ν₁ A U hU a).2.1.2,
      fun y _ => ⟨EReal.coe_nonneg.mpr ha.le, EReal.coe_le_coe_iff.mpr ((hχ m).2 y)⟩⟩
  have hminor := (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU
    (Internal.pointwiseReduction p A U (χ m).function)).2.1
  exact (hminor z.val z.property).trans (iInf_le (fun v => v.val z.val) majorant)

open PParabolic.Capacity.Necessity (dyadicTime)
open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta)

/-- The finite maximum is preserved when the positive paper indices are
viewed in the natural-number interval. -/
private theorem necessity_obstacle_maximum_eq (N : {j : ℕ // 0 < j}) (m : ℕ)
    (ξ : ℕ → Space n × ℝ → ℝ) (H : ℝ)
    (hH : 0 ≤ H) (hξ : ∀ j ∈ Finset.Icc N.val m, ∀ z, ξ j z ≤ H) :
    Internal.obstacleMaximum (Internal.positiveInterval N m) (fun j => ξ j.val) =
      finiteObstacle (Finset.Icc N.val m) ξ := by
  classical
  let J := Internal.positiveInterval N m
  have hmem {j : {i : ℕ // 0 < i}} : j ∈ J ↔ j.val ∈ Finset.Icc N.val m := by
    change j ∈ (Finset.Icc N.val m).attach.image _ ↔ _
    constructor
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact i.property
    · intro hj
      exact Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  funext z
  let values : Set ℝ := {v | ∃ i ∈ Finset.Icc N.val m, v = ξ i z} ∪ {0}
  have hzero : (0 : ℝ) ∈ values := Or.inr rfl
  have hbdd : BddAbove values := by
    refine ⟨H, ?_⟩
    rintro v (⟨j, hj, rfl⟩ | hv)
    · exact hξ j hj z
    · exact (mem_singleton_iff.mp hv).trans_le hH
  change J.fold max 0 (fun j => ξ j.val z) = sSup values
  apply le_antisymm
  · exact (Finset.fold_max_le (s := J) (sSup values)).2 ⟨le_csSup hbdd hzero, fun j hj =>
      le_csSup hbdd (Or.inl ⟨j.val, hmem.mp hj, rfl⟩)⟩
  · apply csSup_le ⟨0, hzero⟩
    rintro v (⟨j, hj, rfl⟩ | hv)
    · let i : {i : ℕ // 0 < i} := ⟨j, N.property.trans_le (Finset.mem_Icc.mp hj).1⟩
      exact (Finset.le_fold_max (s := J) (ξ j z)).2 (Or.inr ⟨i, hmem.mpr hj, le_rfl⟩)
    · exact (Finset.le_fold_max (s := J) v).2 (Or.inl (mem_singleton_iff.mp hv).le)

set_option linter.unusedVariables false in
/-- Fix the degenerate outer and inner neighborhoods and their cutoffs at one
earlier bottom before forming any of the finite obstacle potentials. -/
theorem degenerate_fixed_obstacles (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ)
    (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ (B₀ A₀ : ℝ), 0 < B₀ ∧ 1 < A₀ ∧
      ∀ (Ared : ℝ), A₀ ≤ Ared → ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
        (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
        (b : ℕ → ℝ) (hstrict : ∀ j : ℕ, N ≤ j → ∃ hj : 0 < j,
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
            ⟨j,hj⟩ < b j ∧ b j < a),
        ∃ tstart : ℝ, tstart < -9 * intrinsicTime N / 2 ∧
          ∃ (Fplus Kplus : ℕ → Set (Space n × ℝ)) (ψ θinner : ℕ → Space n × ℝ → ℝ)
            (V : ℕ → Space n × ℝ → ℝ),
            (∀ j : ℕ, N ≤ j → ∃ (hj : 0 < j) (hb : 0 < b j),
              let r := intrinsicRadius p j (b j) hb;
              let E := Internal.finiteComplementPiece Θ.carrier R₀ ⟨j,hj⟩;
              IsCompact (Fplus j) ∧ IsCompact (Kplus j) ∧
                Fplus j ∪ Kplus j ⊆ {z | tstart < z.2} ∧
                Fplus j ⊆ (euclideanBall (3 * R₀) \ euclideanBall (r / 2)) ×ˢ
                  Internal.enlargedBand (j : ℤ) ∧
                (∀ R : ℝ, 0 < R → ∃ mass : ℝ,
                  Internal.IsWholeSpaceCompactCapacity p A tstart (Fplus j ∩ Internal.closedAperture R) a mass ∧
                  mass ≤ (2 : ℝ) ^ (growthNu n p.val + 1) * B₀ * R ^ (growthNu n p.val) *
                    (intrinsicTime j) ^ (-(growthDelta p.val))) ∧
                (∃ mass : ℝ, Internal.IsWholeSpaceCompactCapacity p A tstart (Kplus j) (a / Ared) mass ∧
                  mass ≤ 2 * Cstar * b j * r ^ n) ∧
                Kplus j ⊆ euclideanBall (2 * r) ×ˢ Internal.enlargedBand (j : ℤ) ∧
                Internal.IsObstacleCutoff (a / Ared) (Internal.outerPiece E r) (Fplus j) (ψ j) ∧
                Internal.IsObstacleCutoff (a / Ared) (Internal.innerPiece E r) (Kplus j) (θinner j)) ∧
            (∀ m : ℕ, N ≤ m → Internal.IsWholeSpaceObstaclePotential p A tstart
              (finiteObstacle (Finset.Icc N m) (fun j z => max (ψ j z) (θinner j z))) (V m)) := by
  classical
  obtain ⟨B, C, hB, hCpos, houter⟩ :=
    Internal.exists_outerGrowthNeighborhood hn p hp₂ ν Λ ν₁ L Cstar hL hC
  -- The neighborhood lemma exports the aperture multiplier existentially.
  let D := (2 : ℝ) ^ (growthNu n p.val + 1)
  have hD : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  let B₀ := C * B / D
  have hDB : D * B₀ = C * B := by
    rw [mul_comm D, div_mul_cancel₀ _ hD.ne']
  obtain ⟨A₀, hA₀, hfixed⟩ :=
    Internal.exists_fixedUpperObstacles hn p hp₂ ν Λ ν₁ (C * B) (mul_pos hCpos hB)
  refine ⟨B₀, A₀, div_pos (mul_pos hCpos hB) hD, hA₀, ?_⟩
  intro Ared hAred A hA Θ hzero a ha R₀ hR₀ N hN b hstrict
  let h := a / Ared
  have hAred₁ : 1 < Ared := hA₀.trans_le hAred
  have hh : 0 < h := div_pos ha (zero_lt_one.trans hAred₁)
  have hha : h ≤ a := div_le_self ha.le hAred₁.le
  let tstart := -10 * intrinsicTime N
  have hspos : 0 < intrinsicTime N := by unfold intrinsicTime; positivity
  have htstart : tstart < -9 * intrinsicTime N / 2 := by dsimp [tstart]; linarith
  have htneg : tstart < 0 := by dsimp [tstart]; linarith
  let I : Set {j : ℕ // 0 < j} := {j | N ≤ j.val}
  have htime {j : ℕ} (hj : N ≤ j) : intrinsicTime j ≤ intrinsicTime N := by
    unfold intrinsicTime
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hbandPast {j : {j : ℕ // 0 < j}} (hj : j ∈ I) {t : ℝ}
      (ht : t ∈ Internal.enlargedBand (j.val : ℤ)) : tstart < t := by
    have heq : intrinsicTime j.val = dyadicTime (j.val : ℤ) := by
      simp only [intrinsicTime, dyadicTime, inv_pow, Int.cast_natCast,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [Internal.enlargedBand_eq, ← heq] at ht
    exact htstart.trans_le (by linarith only [ht.1, htime hj])
  let ω := intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
  have hstrict' (j : {j : ℕ // 0 < j}) (hj : j ∈ I) : ω j < b j.val ∧ b j.val < a := by
    obtain ⟨_, hjω, hja⟩ := hstrict j.val hj
    exact ⟨hjω, hja⟩
  have hbpos (j : {j : ℕ // 0 < j}) (hj : j ∈ I) : 0 < b j.val := by
    refine lt_of_le_of_lt ?_ (hstrict' j hj).1
    unfold ω intrinsicWienerTerm
    apply le_csSup
    · refine ⟨a, ?_⟩
      rintro q (⟨_, hqa, _⟩ | hq)
      · exact hqa
      · exact (mem_singleton_iff.mp hq).le.trans ha.le
    · exact Or.inr rfl
  let r (j : {j : ℕ // 0 < j}) :=
    if hj : j ∈ I then intrinsicRadius p j.val (b j.val) (hbpos j hj) else 0
  let E (j : {j : ℕ // 0 < j}) := Internal.finiteComplementPiece Θ.carrier R₀ j
  let F (j : {j : ℕ // 0 < j}) := Internal.outerPiece (E j) (r j)
  let K (j : {j : ℕ // 0 < j}) := Internal.innerPiece (E j) (r j)
  have hpieces (j : {j : ℕ // 0 < j}) : E j =
      Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
        Icc (-4 * intrinsicTime j.val) (-2 * intrinsicTime j.val)) :=
    Internal.finiteComplementPiece_eq Θ.carrier Θ.isOpen hzero R₀ hR₀ j
  have hcuts (j : {j : ℕ // 0 < j}) : IsCompact (K j) ∧ IsCompact (F j) ∧
      K j ∪ F j = E j := by
    apply Internal.coreRemainderCover
    rw [hpieces j]
    exact (Internal.pastStrip_isCompact n R₀ (intrinsicTime j.val)).of_isClosed_subset
      (Θ.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)) inter_subset_right
  have hafter (j : {j : ℕ // 0 < j}) (hj : j ∈ I) : E j ⊆ {z | tstart < z.2} := by
    rw [hpieces j]
    intro z hz
    change tstart < z.2
    exact htstart.trans_le (by linarith only [hz.2.2.1, htime hj, hspos])
  have hOuter (j : {j : ℕ // 0 < j}) (hj : j ∈ I) :
      ∃ S : Set (Space n × ℝ), IsCompact S ∧ S ⊆ {z | tstart < z.2} ∧
        F j ⊆ interior S ∧
        S ⊆ (euclideanBall (3 * R₀) \ euclideanBall (r j / 2)) ×ˢ
          Internal.enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R → ∃ mass : ℝ, Internal.IsWholeSpaceCompactCapacity p A tstart
          (S ∩ Internal.closedAperture R) a mass ∧
          mass ≤ C * B * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)) := by
    have hpast : F j ⊆ {z | tstart < z.2} := inter_subset_left.trans (hafter j hj)
    obtain ⟨ε, _, hc, ht, hint, hband, hmass⟩ := houter A Θ.carrier Θ.isOpen a ha R₀ hR₀ tstart j
      (b j.val) (hbpos j hj) (hstrict' j hj).1 (hstrict' j hj).2
      (by simpa only [F, E, r, dif_pos hj] using hpast)
    exact ⟨Internal.obstacleNeighborhood ε (F j), by
      simpa only [F, E, r, dif_pos hj] using ⟨hc, ht, hint, hband, hmass⟩⟩
  have hInner (j : {j : ℕ // 0 < j}) (hj : j ∈ I) :
      ∃ S : Set (Space n × ℝ), IsCompact S ∧ S ⊆ {z | tstart < z.2} ∧
        K j ⊆ interior S ∧ S ⊆ euclideanBall (2 * r j) ×ˢ Internal.enlargedBand (j.val : ℤ) ∧
        ∃ mass : ℝ, Internal.IsWholeSpaceCompactCapacity p A tstart S h mass ∧
          mass ≤ 2 * Cstar * b j.val * r j ^ n := by
    obtain ⟨ε, _, hc, hsub, hint, hband, ⟨mass, hm, hle⟩, hcap⟩ :=
      Internal.exists_coreCapacityNeighborhood hn p hp₂ ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
        a ha R₀ hR₀ j (b j.val) (hbpos j hj) (hstrict' j hj).1 (hstrict' j hj).2 h hh hha
    have hpast : _ ⊆ {z : Space n × ℝ | tstart < z.2} :=
      fun _ hz => hbandPast hj (hband hz).2
    -- The common bottom gives the same stabilized mass as the trial bottom.
    have hm' := ((Internal.wholeSpaceCompactCapacityInfimum hn p hp ν Λ ν₁ A hp₂
      _ hc h hh _ (fun z hz => (hsub hz).2.1) mass hm).1 tstart hpast).1
    refine ⟨Internal.obstacleNeighborhood ε (K j), ?_⟩
    simpa only [K, E, r, dif_pos hj] using
      And.intro hc (And.intro hpast (And.intro hint (And.intro hband
        (Exists.intro mass (And.intro hm' (hle.trans hcap))))))
  choose! Fplus hFplus using hOuter
  choose! Kplus hKplus using hInner
  obtain ⟨ψ, θ, hcutoff, hpotential⟩ :=
    @hfixed Ared hAred A hA a ha tstart htneg I F Fplus K Kplus (by
      intro j hj
      obtain ⟨hF, hFt, hFi, hFb, hFm⟩ := hFplus j hj
      obtain ⟨hK, hKt, hKi, _, _⟩ := hKplus j hj
      exact ⟨(hcuts j).2.1, (hcuts j).1, hF, hK, hFi, hKi, union_subset hFt hKt,
        hFb.trans (prod_mono (subset_univ _) Subset.rfl), hFm⟩)
  let extend {X : Type} (f : {j : ℕ // 0 < j} → X) (x : X) (j : ℕ) : X :=
    if hj : 0 < j then f ⟨j, hj⟩ else x
  let ψnat := extend ψ 0
  let θnat := extend θ 0
  let ξ (j : ℕ) (z : Space n × ℝ) := max (ψnat j z) (θnat j z)
  have hV (m : ℕ) (_ : N ≤ m) : ∃ V,
      Internal.IsWholeSpaceObstaclePotential p A tstart (finiteObstacle (Finset.Icc N m) ξ) V := by
    let Npos : {j : ℕ // 0 < j} := ⟨N, hN⟩
    let J := Internal.positiveInterval Npos m
    have hJI : (J : Set {j : ℕ // 0 < j}) ⊆ I := by
      intro j hj
      change j ∈ (Finset.Icc N m).attach.image _ at hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_Icc.mp i.property).1
    obtain ⟨_, V, _, hV, _⟩ := hpotential J hJI
    have hξ (j) (hj : j ∈ Finset.Icc N m) (z) : ξ j z ≤ h := by
      have hNj := (Finset.mem_Icc.mp hj).1
      have hjpos := hN.trans_le hNj
      obtain ⟨hψ, hθ⟩ := hcutoff ⟨j, hjpos⟩ hNj
      simpa only [ξ, ψnat, θnat, extend, dif_pos hjpos] using
        max_le (hψ.2.1 z).2 (hθ.2.1 z).2
    have heq := necessity_obstacle_maximum_eq Npos m ξ h hh.le hξ
    refine ⟨V, ?_⟩
    rw [← heq]
    convert hV using 1
    congr 1
    funext j z
    simp only [ξ, ψnat, θnat, extend, dif_pos j.property, Subtype.coe_eta]
  choose! V hV using hV
  refine ⟨tstart, htstart, extend Fplus ∅, extend Kplus ∅, ψnat, θnat, V, ?_, hV⟩
  intro j hj
  have hjpos := hN.trans_le hj
  let i : {j : ℕ // 0 < j} := ⟨j, hjpos⟩
  have hi : i ∈ I := hj
  obtain ⟨hF, hFt, _, hFb, hFm⟩ := hFplus i hi
  obtain ⟨hK, hKt, _, hKb, hKm⟩ := hKplus i hi
  obtain ⟨hψ, hθ⟩ := hcutoff i hi
  refine ⟨hjpos, hbpos i hi, ?_⟩
  simp only [ψnat, θnat, extend, dif_pos hjpos]
  change IsCompact (Fplus i) ∧ IsCompact (Kplus i) ∧ _
  have hr : r i = intrinsicRadius p j (b j) (hbpos i hi) := dif_pos hi
  rw [← hr]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Internal.IsObstacleCutoff h (F i) (Fplus i) (ψ i) ∧
    Internal.IsObstacleCutoff h (K i) (Kplus i) (θ i)
  refine ⟨hF, hK, union_subset hFt hKt, hFb, ?_, hKm, hKb, hψ, hθ⟩
  change ∀ R : ℝ, 0 < R → ∃ mass : ℝ, _ ∧ mass ≤ D * B₀ * _ * _
  rw [hDB]
  exact hFm

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open Equation.LocalEnergy.Weak (HasEnergyOn)

/-- The given singular penalization has zero source before the first
iteration time and zero closed energy section at that time. -/
theorem singular_zero_start (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
    (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Θ.carrier Θ.isOpen L Cstar hL hC a ha ⟨N+i, by omega⟩ < d i) (hpad : ∀ i ∉ I, d i = 0)
    (hsum : (∑' i, d i) ≤ ε*a)
    (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ))
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hfamily :
      let b := regularizedTail p N K d;
      let w := regularizedWiderRadius ((N : ℤ)-1) p.val K d;
      let q := regularizedIntrinsicQ ((N : ℤ)-1) p.val K d;
      ∀ i ∈ I,
        (∃ (hqi : 0 < q i) (hqai : q i ≤ a), (inner i).toReferenceCylinder =
          (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen
            L hL a ha ⟨N+i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
        (inner i).height = a ∧
        (inner i).compactSet ⊆ (euclideanBall (2*w i) ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2*Cstar*q i*(w i)^n) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
        IsCompact (outer i) ∧
        ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
        (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ∩
          {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
        outer i ⊆ ({x : Space n | (3/2 : ℝ)*(Capacity.Necessity.intrinsicRadius p.val
            (b ((N : ℤ)-1+(i : ℤ))) ((N : ℤ)-1+(i : ℤ))) < spatialLength x} ×ˢ
          Icc (-9*intrinsicTime (N+i)/2) (-3*intrinsicTime (N+i)/2)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
        (∀ z, ψ i z ∈ Icc 0 a) ∧
        (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
          interior {z | ψ i z = a} ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
    (Q : ReferenceCylinder n) (hQ :
      let b := regularizedTail p N K d;
      0 ∈ cylinder Q ∧
        Q.bottom < -10 * intrinsicTime N ∧
        (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
        (∀ j : ℤ, (N : ℤ)-1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I)
    (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hpen : ContinuousOn u (cylinder Q) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) u G f ∧
      HasEnergyOn p Q.domain.carrier Q.bottom Q.top u G ∧
      (∀ z ∈ cylinder Q, u z ∈ Icc 0 a ∧
        f z = (k : ℝ)*max (finiteObstacle J ψ z-u z) 0 ∧
        f z ∈ Icc 0 ((k : ℝ)*a)) ∧
      HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) u G ∧
      (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
        (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
          (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
            (P.interior t : Space n → ℝ)))) :
      (∀ᵐ z ∂volume.restrict (cylinder Q ∩ {z | z.2 ≤ (-8 * intrinsicTime N)}), f z = 0) ∧
      (∃ ht : (-8 * intrinsicTime N) ∈ Icc Q.bottom Q.top,
        ∃ P : HPath Q.domain.carrier Q.bottom Q.top,
          (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
            (fun x => u (x,t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
              (P.interior t : Space n → ℝ)) ∧ P ⟨(-8 * intrinsicTime N),ht⟩ = 0) := by
  obtain ⟨_, _, _, _, _, _, hstart⟩ :=
    singular_initial_terminal_data hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha
      R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall d hd hds hdpos habove hpad hsum
      inner outer ψ hfamily Q hQ J hJ
  obtain ⟨hf, hP, _⟩ := hstart k hk u f G hpen
  exact ⟨hf, hP⟩

open PParabolic.Boundary.Necessity (iterationTime)
open PParabolic.Boundary.Internal.Necessity (iteration_time_identities)

set_option linter.unusedVariables false in
/-- Apply restoration to the fixed finite degenerate obstacles. -/
theorem degenerate_finite_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ)
    (hL : 4 < L) (hC : 0 < Cstar) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ (A₀ C : ℝ), 1 < A₀ ∧ 0 < C ∧ ∀ (Ared : ℝ), A₀ ≤ Ared →
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
        (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
        (b : ℕ → ℝ) (hstrict : ∀ j : ℕ, N ≤ j → ∃ hj : 0 < j,
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
            ⟨j, hj⟩ < b j ∧ b j < a)
        (tstart : ℝ) (htstart : tstart < 0) (Fplus Kplus : ℕ → Set (Space n × ℝ))
        (ψ θinner : ℕ → Space n × ℝ → ℝ)
        (hcut : ∀ j : ℕ, N ≤ j → ∃ (hj : 0 < j) (hb : 0 < b j),
          let r := intrinsicRadius p j (b j) hb;
          let E := Internal.finiteComplementPiece Θ.carrier R₀ ⟨j, hj⟩;
          IsCompact (Fplus j) ∧ IsCompact (Kplus j) ∧ Fplus j ∪ Kplus j ⊆ {z | tstart < z.2} ∧
            Fplus j ⊆ (euclideanBall (3 * R₀) \ euclideanBall (r / 2)) ×ˢ
              Internal.enlargedBand (j : ℤ) ∧
            (∀ R : ℝ, 0 < R → ∃ mass : ℝ,
              Internal.IsWholeSpaceCompactCapacity p A tstart (Fplus j ∩ Internal.closedAperture R)
                a mass ∧
              mass ≤ (2 : ℝ) ^ (growthNu n p.val + 1) * B₀ * R ^ (growthNu n p.val) *
                (intrinsicTime j) ^ (-(growthDelta p.val))) ∧
            (∃ mass : ℝ, Internal.IsWholeSpaceCompactCapacity p A tstart (Kplus j) (a / Ared) mass ∧
              mass ≤ 2 * Cstar * b j * r ^ n) ∧
            Kplus j ⊆ euclideanBall (2 * r) ×ˢ Internal.enlargedBand (j : ℤ) ∧
            Internal.IsObstacleCutoff (a / Ared) (Internal.outerPiece E r) (Fplus j) (ψ j) ∧
            Internal.IsObstacleCutoff (a / Ared) (Internal.innerPiece E r) (Kplus j) (θinner j))
        (V : ℕ → Space n × ℝ → ℝ)
        (hV : ∀ m : ℕ, N ≤ m → Internal.IsWholeSpaceObstaclePotential p A tstart
          (finiteObstacle (Finset.Icc N m) (fun j z => max (ψ j z) (θinner j z))) (V m))
        (hbsum : Summable (fun i : ℕ => b (N + i)))
        (hsmall : C * (∑' i : ℕ, b (N + i)) < (a / Ared) / 4),
        ∀ m : ℕ, N ≤ m →
          V m 0 ≤ C * ∑ j ∈ Finset.Icc N m, b j ∧
            C * (∑ j ∈ Finset.Icc N m, b j) < (a / Ared) / 4 := by
  classical
  let B := (2 : ℝ) ^ (growthNu n p.val + 1) * B₀
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hB₀
  obtain ⟨Af, hAf, _⟩ := Internal.exists_fixedUpperObstacles hn p hp₂ ν Λ ν₁ B hB
  obtain ⟨At, C, _, hCpos, hrestore⟩ :=
    Internal.exists_restoreCoreTelescope hn p hp₂ ν Λ ν₁ B hB L Cstar hL hC
  refine ⟨max Af At, C, hAf.trans_le (le_max_left _ _), hCpos, ?_⟩
  intro Ared hAred A hA Θ _ a ha R₀ _ N hN b hstrict tstart htstart Fplus Kplus ψ θinner
    hcut V hV hbsum hsmall m hm
  let Npos : {j : ℕ // 0 < j} := ⟨N, hN⟩
  let J := Internal.positiveInterval Npos m
  let r (j : {j : ℕ // 0 < j}) :=
    if hj : N ≤ j.val then intrinsicRadius p j.val (b j.val) (hcut j.val hj).choose_spec.choose
    else 0
  let F (j : {j : ℕ // 0 < j}) :=
    Internal.outerPiece (Internal.finiteComplementPiece Θ.carrier R₀ j) (r j)
  let K (j : {j : ℕ // 0 < j}) :=
    Internal.innerPiece (Internal.finiteComplementPiece Θ.carrier R₀ j) (r j)
  have hc (j : {j : ℕ // 0 < j}) (hj : N ≤ j.val) :=
    (hcut j.val hj).choose_spec.choose_spec
  have hgrowth (j : {j : ℕ // 0 < j}) (hj : j ∈ J) :
      IsCompact (Fplus j.val) ∧ Fplus j.val ⊆ univ ×ˢ Internal.enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R →
          ∃ mass : ℝ, Internal.IsWholeSpaceCompactCapacity p A tstart
            (Fplus j.val ∩ Internal.closedAperture R) a mass ∧
            mass ≤ B * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)) := by
    obtain ⟨hF, _, _, hband, hmass, _⟩ := hc j (Internal.mem_positiveInterval_iff.mp hj).1
    exact ⟨hF, hband.trans (prod_mono (subset_univ _) Subset.rfl), hmass⟩
  obtain ⟨_, U, _, _, _, _, hU, _, _, _, _, hUbound⟩ :=
    @hrestore Ared ((le_max_right Af At).trans hAred) A hA tstart htstart a ha Npos m hm
      (fun j => b j.val) F (fun j => Fplus j.val) K (fun j => Kplus j.val)
      (fun j => ψ j.val) (fun j => θinner j.val) Θ.carrier Θ.isOpen
      (fun j hj => (hstrict j.val (Internal.mem_positiveInterval_iff.mp hj).1).choose_spec)
      hgrowth
      (fun j hj => by
        have hNj : N ≤ j.val := (Internal.mem_positiveInterval_iff.mp hj).1
        obtain ⟨hF, hK, ht, _, _, _, _, hψ, hθ⟩ := hc j hNj
        exact ⟨hF, hK, ht, by simpa only [F, r, dif_pos hNj] using hψ,
          by simpa only [K, r, dif_pos hNj] using hθ⟩)
      (fun j hj => by
        have hNj : N ≤ j.val := (Internal.mem_positiveInterval_iff.mp hj).1
        obtain ⟨_, _, _, _, _, hmass, hband, _⟩ := hc j hNj
        exact ⟨(hcut j.val hNj).choose_spec.choose, hmass, hband⟩)
  let ξ (j : ℕ) (z : Space n × ℝ) := max (ψ j z) (θinner j z)
  have hh : 0 < a / Ared := div_pos ha
    (zero_lt_one.trans (hAf.trans_le ((le_max_left Af At).trans hAred)))
  have hξ (j : ℕ) (hj : j ∈ Finset.Icc N m) (z : Space n × ℝ) : ξ j z ≤ a / Ared := by
    obtain ⟨hNj, _⟩ := Finset.mem_Icc.mp hj
    obtain ⟨_, _, _, _, _, _, _, hψ, hθ⟩ := hc ⟨j, hN.trans_le hNj⟩ hNj
    exact max_le (hψ.2.1 z).2 (hθ.2.1 z).2
  change Internal.IsWholeSpaceObstaclePotential p A tstart
    (Internal.obstacleMaximum J (fun j => ξ j.val)) U at hU
  rw [necessity_obstacle_maximum_eq Npos m ξ _ hh.le hξ] at hU
  have heq : U = V m := Internal.wholeSpaceObstaclePotential_unique hU (hV m hm)
  have hsum : (∑ j ∈ J, b j.val) = ∑ j ∈ Finset.Icc N m, b j := by
    refine Finset.sum_bij (fun j _ => j.val) (fun j hj => Finset.mem_Icc.mpr
      (Internal.mem_positiveInterval_iff.mp hj)) (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact ⟨⟨j, hN.trans_le hj'.1⟩, Internal.mem_positiveInterval_iff.mpr hj', rfl⟩
  rw [heq, hsum] at hUbound
  refine ⟨hUbound, lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hCpos.le) hsmall⟩
  have hshift : (∑ i ∈ Finset.range (m + 1 - N), b (N + i)) = ∑ j ∈ Finset.Icc N m, b j := by
    refine Finset.sum_bij (fun i _ => N + i) ?_ (fun _ _ _ _ e => Nat.add_left_cancel e) ?_
      (fun _ _ => rfl)
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
      exact ⟨j - N, Finset.mem_range.mpr (by omega), by omega⟩
  rw [← hshift]
  exact hbsum.sum_le_tsum _ (fun i _ => (hcut (N + i) (by omega)).choose_spec.choose.le)

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, pass the structural final-time estimate
to the fixed finite obstacle built from the smooth cutoffs and the summable nonnegative trial
increments satisfying the smallness and reference conditions. -/
theorem singular_finite_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ C > (0 : ℝ), ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
      (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
      (K : ℝ) (hK : 0 < K) (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
      (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1)
      (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
      (habove : ∀ i : ℕ, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨N + i, by omega⟩ < d i) (hsum : (∑' i, d i) ≤ ε * a)
      (inner : ℕ → CapacityDatum n) (outer : ℕ → Set (Space n × ℝ)) (ψ : ℕ → Space n × ℝ → ℝ)
      (hfamily :
        let b := regularizedTail p N K d;
        let w := regularizedWiderRadius ((N : ℤ) - 1) p.val K d;
        let q := regularizedIntrinsicQ ((N : ℤ) - 1) p.val K d;
        ∀ i : ℕ, (∃ (hqi : 0 < q i) (hqai : q i ≤ a),
          (inner i).toReferenceCylinder = (CapacityDatum.ofBall
            (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha
              ⟨N + i, by omega⟩ (q i) hqi hqai)).toReferenceCylinder) ∧
          (inner i).height = a ∧
          (inner i).compactSet ⊆ (euclideanBall (2 * w i) ×ˢ
            Icc (-9 * intrinsicTime (N + i) / 2) (-3 * intrinsicTime (N + i) / 2)) ∧
          (parabolicCapacity hn p hp ν Λ ν₁ A (inner i) ≤ 2 * Cstar * q i * (w i)^n) ∧
          ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) (N + i) ∩
            {z : Space n × ℝ | spatialLength z.1 ≤ w i}) ⊆ interior (inner i).compactSet ∧
          (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) (N + i) ∩
            {z : Space n × ℝ | spatialLength z.1 ≤ w i}) = ∅ → (inner i).compactSet = ∅) ∧
          IsCompact (outer i) ∧
          ((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) (N + i) ∩
            {z : Space n × ℝ | w i ≤ spatialLength z.1}) ⊆ interior (outer i) ∧
          (((fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) (N + i) ∩
            {z : Space n × ℝ | w i ≤ spatialLength z.1}) = ∅ → outer i = ∅) ∧
          outer i ⊆ ({x : Space n | (3/2 : ℝ) * (Capacity.Necessity.intrinsicRadius p.val
              (b ((N : ℤ) - 1 + (i : ℤ))) ((N : ℤ) - 1 + (i : ℤ))) < spatialLength x} ×ˢ
            Icc (-9 * intrinsicTime (N + i) / 2) (-3 * intrinsicTime (N + i) / 2)) ∧
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ (∀ z, ψ i z ∈ Icc 0 a) ∧
          (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) (N + i) ⊆
            interior {z | ψ i z = a} ∧ tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i)
      (Q : ReferenceCylinder n) (hΘQ : closure Θ.carrier ∩ {z | z.2 ≤ 0} ⊆ cylinder Q)
      (hfit :
        let b := regularizedTail p N K d;
        0 ∈ cylinder Q ∧ Q.bottom < -10 * intrinsicTime N ∧
          (∀ i : ℕ, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
          (∀ j : ℤ, (N : ℤ) - 1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q))
      (V : ℕ → Space n × ℝ → ℝ)
      (hV : ∀ m : ℕ, N ≤ m → ∃ ψmax : ObstacleDatum Q.domain Q.bottom,
        ψmax.function = finiteObstacle (Finset.range (m + 1 - N)) ψ ∧
        ∀ z : continuation Q.domain Q.bottom, (V m z.val : EReal) = balayage p A Q.domain Q.bottom ψmax z)
      (hsmallTail : let b := regularizedTail p N K d;
        C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) < a / 4),
      let b := regularizedTail p N K d;
      ∀ m : ℕ, N ≤ m →
        V m 0 ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) ∧
          C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) < a / 4 := by
  classical
  obtain ⟨C₀, _, hbudget⟩ := singular_local_budget hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
  obtain ⟨C, hCpos, hlevels⟩ := nested_final_time_iteration hn p hp hp₂ ν Λ ν₁ C₀
  refine ⟨C, hCpos, ?_⟩
  intro A hA Θ hzero a ha R₀ hR₀ N hN K hK hKlarge ε hε hsmall d hd hds hdpos
    habove hsum inner outer ψ hfamily Q _ hfit V hV hsmallTail b m hm
  let I : Set ℕ := univ
  have hI : I = univ ∨ ∃ l : ℕ, I = Iic l := Or.inl rfl
  have hpad : ∀ i ∉ I, d i = 0 := fun i hi => (hi (mem_univ i)).elim
  have haboveI (i : ℕ) (_ : i ∈ I) := habove i
  have hfamilyI (i : ℕ) (_ : i ∈ I) := hfamily i
  have hfitI : 0 ∈ cylinder Q ∧ Q.bottom < -10 * intrinsicTime N ∧
      (∀ i ∈ I, closure (cylinder (inner i).toReferenceCylinder) ∪ outer i ⊆ cylinder Q) ∧
      (∀ j : ℤ, (N : ℤ) - 1 ≤ j → iterationSlab (n := n) p b j ⊆ cylinder Q) :=
    ⟨hfit.1, hfit.2.1, fun i _ => hfit.2.2.1 i, hfit.2.2.2⟩
  let J := Finset.range (m + 1 - N)
  have hJ : (J : Set ℕ) ⊆ I := subset_univ _
  obtain ⟨φ, hφ, hvalue⟩ := hV m hm
  change φ.function = finiteObstacle J ψ at hφ
  have hdata (i : ℕ) :
      Continuous (ψ i) ∧ (∀ z, ψ i z ≤ a) ∧ tsupport (ψ i) ⊆ cylinder Q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsmooth, hheight, _, hsupport⟩ := hfamily i
    exact ⟨hsmooth.continuous, fun z => (hheight z).2, hsupport.trans
      ((union_subset_union ((inner i).subset.trans subset_closure) Subset.rfl).trans
        (hfit.2.2.1 i))⟩
  obtain ⟨hcontinuous, hheight, hsupport⟩ := Internal.finiteObstacle_properties J ψ a ha.le
    (fun i _ => (hdata i).1) (fun i _ => (hdata i).2.1)
  have hφc : Continuous φ.function := hφ ▸ hcontinuous
  have hφa (z : Space n × ℝ) : φ.function z ≤ a := by
    rw [hφ]
    exact (hheight z).2
  have hφQ : tsupport φ.function ⊆ cylinder Q := by
    rw [hφ]
    intro z hz
    obtain ⟨i, _, hzi⟩ := mem_iUnion₂.mp (hsupport hz)
    exact (hdata i).2.2 hzi
  obtain ⟨hrad, ⟨hbSum, _⟩, _⟩ :=
    regularize_sequence hn p hp hp₂ N K hK d hd hds hdpos
  obtain ⟨_, _, hiterate⟩ := hlevels N b (fun j hj => (hrad j hj).1)
    hbSum (fun j hj => (hrad j hj).2)
  have hmass := hbudget A Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall
    d hd hds hdpos haboveI hpad hsum inner outer ψ hfamilyI Q hfitI J hJ
  obtain ⟨τ, O, hτ, hO, hOzero, hOfit, hterminal⟩ :=
    singular_initial_terminal_data hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC
      Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall
      d hd hds hdpos haboveI hpad hsum inner outer ψ hfamilyI Q hfitI J hJ
  have hfirst : iterationTime ((N : ℤ) - 2) = -8 * intrinsicTime N := by
    have hclock : dyadicTime (N : ℤ) = intrinsicTime N := by
      simp only [dyadicTime, intrinsicTime, Int.cast_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, inv_pow]
    have hbase := (iteration_time_identities (N : ℤ)).2.2.2
    have hprev := (iteration_time_identities ((N : ℤ) - 1)).1
    rw [show (N : ℤ) - 2 = (N : ℤ) - 1 - 1 by omega, hprev, ← hbase, hclock]
    ring
  have hmem : ∀ᵐ z ∂volume.restrict (cylinder Q), z ∈ cylinder Q :=
    ae_restrict_mem (isOpen_cylinder Q).measurableSet
  have hOsub := hOfit.trans inter_subset_left
  obtain ⟨u, G, hu, horder, hclosed, v, _, hv, _, hlim, _⟩ :=
    Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q a ha.le φ hφc hφa hφQ
  have hestimate (k : Internal.PositiveIndex) : u k 0 ≤
      C * (∑' j : ℕ, b ((N : ℤ) - 1 + (j : ℤ))) := by
    let f := Internal.penaltySource k φ.function (u k)
    obtain ⟨hweak, hlateral, htrace⟩ := hu k Q.top Q.bottom_lt_top
    have hcont : ContinuousOn (u k) (cylinder Q) :=
      (hclosed k Q.top Q.bottom_lt_top).1.mono (prod_mono subset_closure Ioo_subset_Icc_self)
    have henergy : HasEnergyOn p Q.domain.carrier Q.bottom Q.top (u k) (G k) := by
      obtain ⟨w, hw, hrep⟩ := hlateral
      let incl := ZeroTraceClass.toSobolev p Q.domain.isOpen
      have hm : Equation.LocalEnergy.Weak.cylinderMeasure Q.domain.carrier Q.bottom Q.top =
          volume.restrict (cylinder Q) := by
        rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
        rfl
      exact Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile
        Q.domain.isOpen Q.domain.isBounded (fun t => incl (w t))
        (incl.toContinuousLinearMap.comp_memLp' hw)
        (hm.symm ▸ hweak.1.rawEnergy.1) (hm.symm ▸ hweak.1.rawEnergy.2.1) hrep
    have hf (z : Space n × ℝ) (hz : z ∈ cylinder Q) :
        u k z ∈ Icc 0 a ∧ f z = (k.val : ℝ) * max (finiteObstacle J ψ z - u k z) 0 ∧
          f z ∈ Icc 0 ((k.val : ℝ) * a) := by
      obtain ⟨h0k, hstep, hnext⟩ := horder k z (cylinder_subset_continuation Q hz)
      refine ⟨⟨h0k, hstep.trans hnext⟩, ?_, ?_⟩
      · simp only [f, Internal.penaltySource, hφ]
      · refine ⟨mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _), ?_⟩
        exact mul_le_mul_of_nonneg_left
          (max_le ((sub_le_self _ h0k).trans (hφa z)) ha.le) (Nat.cast_nonneg k.val)
    have hpen : ContinuousOn (u k) (cylinder Q) ∧
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (cylinder Q) (u k) (G k) f ∧
        HasEnergyOn p Q.domain.carrier Q.bottom Q.top (u k) (G k) ∧
        (∀ z ∈ cylinder Q, u k z ∈ Icc 0 a ∧
          f z = (k.val : ℝ) * max (finiteObstacle J ψ z - u k z) 0 ∧
          f z ∈ Icc 0 ((k.val : ℝ) * a)) ∧
        HasZeroLateralProfile p Q.domain (Ioo Q.bottom Q.top) (u k) (G k) ∧
        (∃ P : HPath Q.domain.carrier Q.bottom Q.top, HasInitialTrace P Q.bottom_lt_top.le 0 ∧
          (∀ᵐ t ∂timeMeasure Q.bottom Q.top,
            (fun x => u k (x, t.val)) =ᵐ[spatialMeasure Q.domain.carrier]
              (P.interior t : Space n → ℝ))) :=
      ⟨hcont, hweak, henergy, hf, hlateral, htrace⟩
    obtain ⟨_, hzeroSection⟩ := singular_zero_start hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC
      Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall
      d hd hds hdpos haboveI hpad hsum inner outer ψ hfamilyI Q hfitI J hJ
      k.val k.property (u k) f (G k) hpen
    obtain ⟨hfirstMem, P, hP, hPzero⟩ := hzeroSection
    obtain ⟨_, _, hfend, _⟩ := hterminal k.val k.property (u k) f (G k) hpen
    have ht (j : ℤ) (hj : (N : ℤ) - 2 ≤ j) : iterationTime j ∈ Icc Q.bottom Q.top := by
      have hdyadic : dyadicTime j ≤ dyadicTime ((N : ℤ) - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hj))
      have htmono : iterationTime ((N : ℤ) - 2) ≤ iterationTime j := by
        unfold iterationTime
        exact mul_le_mul_of_nonpos_left hdyadic (by norm_num)
      have htneg : iterationTime j ≤ 0 := by
        unfold iterationTime dyadicTime
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      exact ⟨hfirstMem.1.trans (hfirst ▸ htmono), htneg.trans hfit.1.2.2.le⟩
    have hstart : P ⟨iterationTime ((N : ℤ) - 2), ht _ le_rfl⟩ = 0 := by
      simpa only [hfirst] using hPzero
    exact (hiterate A Q.domain.carrier Q.domain.isOpen Q.bottom Q.top hfit.2.2.2
      (u k) f (G k) a hweak henergy (hmem.mono fun z hz => (hf z hz).1)
      (hmem.mono fun z hz => (hf z hz).2.2.1) P hP ht hstart
      (hmass k.val k.property (u k) f (G k) hpen)).2
      ⟨⟨τ, hτ, hfend⟩, ⟨O, hO, hOzero, hOsub, hcont.mono hOsub⟩⟩
  have h0 := cylinder_subset_continuation Q hfit.1
  refine ⟨EReal.coe_le_coe_iff.mp ?_, hsmallTail⟩
  rw [hvalue ⟨0, h0⟩, ← hv ⟨0, h0⟩]
  exact EReal.coe_le_coe_iff.mpr
    (le_of_tendsto_of_tendsto' (hlim.tendsto_at h0) tendsto_const_nhds hestimate)

set_option linter.unusedVariables false in
/-- Choose the fixed obstacle family on the branch continuation. -/
theorem fixed_tail_obstacles (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Ared : ℝ) (hAred : 1 < Ared) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (hsum : Summable (fun k : ℕ => intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
      L Cstar hL hC a ha ⟨k + 1, Nat.succ_pos k⟩)) :
    ∃ (N : ℕ) (h : ℝ), 0 < N ∧ 0 < h ∧ (2 < p.val → h = a / Ared) ∧ (p.val < 2 → h = a) ∧
      ∃ (S : Set (Space n × ℝ)) (χ : ℕ → Space n × ℝ → ℝ) (V : ℕ → Space n × ℝ → ℝ),
        (2 < p.val → S = univ ∧ ∃ tstart : ℝ, tstart < 0 ∧
          ∀ m ≥ N, Internal.IsWholeSpaceObstaclePotential p A tstart
            (finiteObstacle (Finset.Icc N m) χ) (V m)) ∧
        (p.val < 2 → ∃ Q : ReferenceCylinder n, S = continuation Q.domain Q.bottom ∧
          closure Θ.carrier ∩ {z | z.2 ≤ 0} ⊆ cylinder Q ∧
          (∀ m ≥ N, ∃ ψmax : ObstacleDatum Q.domain Q.bottom,
            ψmax.function = finiteObstacle (Finset.Icc N m) χ ∧
            ∀ z : continuation Q.domain Q.bottom,
              (V m z.val : EReal) = balayage p A Q.domain Q.bottom ψmax z)) ∧
        (∀ j ≥ N, Continuous (χ j) ∧ (∀ z, χ j z ∈ Icc 0 h) ∧
          (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j ⊆ interior {z | χ j z = h} ∧
          HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ S) := by
  classical
  rcases (isWienerExponent_iff n p).mp hp with ⟨_, hp₂⟩ | hp₂
  · let K := max 1 (2 / (regularizationAlpha p.val * regularizationGamma p.val))
    have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    have hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K :=
      le_max_right _ _
    obtain ⟨ε, hε, hεsmall⟩ := exists_small_budget hn p hp hp₂ K hK hKlarge
    obtain ⟨C, hCpos, _⟩ := singular_finite_bound hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
    obtain ⟨N, hN, d, hds, habove, hdsum, _⟩ :=
      singular_small_tail hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC K hK hKlarge ε hε hεsmall
        C hCpos Θ hzero a ha hsum
    have hdpos (i : ℕ) : 0 < d i := by
      refine lt_of_le_of_lt ?_ (habove i)
      unfold intrinsicWienerTerm
      apply le_csSup
      · refine ⟨a, ?_⟩
        rintro q (⟨_, hqa, _⟩ | hq)
        · exact hqa
        · exact (mem_singleton_iff.mp hq).le.trans ha.le
      · exact Or.inr rfl
    have htotal : 0 < ∑' i, d i := (hdpos 0).trans_le
      (by simpa only [Finset.sum_singleton] using
        hds.sum_le_tsum {0} (fun i _ => (hdpos i).le))
    obtain ⟨inner, outer, ψ, Q, hΘQ, V, hfamily, hfit, hV⟩ :=
      singular_fixed_obstacles hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀ hR₀
        N hN K hK hKlarge ε hε hεsmall d (fun i => (hdpos i).le) hds htotal habove hdsum
    let χ (j : ℕ) := ψ (j - N)
    refine ⟨N, a, hN, ha, fun h => (lt_asymm hp₂ h).elim, fun _ => rfl,
      continuation Q.domain Q.bottom, χ, V, fun h => (lt_asymm hp₂ h).elim,
      fun _ => ⟨Q, rfl, hΘQ, ?_⟩, ?_⟩
    · intro m hm
      obtain ⟨φ, hφ, hval⟩ := hV m hm
      refine ⟨φ, hφ.trans ?_, hval⟩
      funext z
      unfold finiteObstacle
      congr 2
      ext t
      simp only [mem_ofPred_eq, Finset.mem_range, Finset.mem_Icc, χ]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨N + i, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel_left]⟩
      · rintro ⟨j, ⟨hNj, hjm⟩, rfl⟩
        exact ⟨j - N, by omega, rfl⟩
    · intro j hj
      let i := j - N
      have hji : N + i = j := Nat.add_sub_of_le hj
      obtain ⟨_, _, _, _, _, _, houter, _, _, _, hc, hbound, hlevel, hsupport⟩ := hfamily i
      refine ⟨hc.continuous, hbound, ?_,
        ((inner i).isCompact.union houter).of_isClosed_subset isClosed_closure hsupport, ?_⟩
      · simpa only [χ, ← hji, Nat.add_sub_cancel_left] using hlevel
      · exact hsupport.trans (((union_subset_union
          ((inner i).subset.trans subset_closure) Subset.rfl).trans (hfit.2.2.1 i)).trans
            (cylinder_subset_continuation Q))
  · obtain ⟨B₀, Af, hB₀, hAf, hfixed⟩ :=
      degenerate_fixed_obstacles hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
    obtain ⟨At, C, _, hCpos, _⟩ := degenerate_finite_bound hn p hp hp₂ ν Λ ν₁ L Cstar hL hC B₀ hB₀
    let Afix := max Ared (max Af At)
    have hAfFix : Af ≤ Afix := (le_max_left _ _).trans (le_max_right _ _)
    have hAfix : 1 < Afix := hAf.trans_le hAfFix
    obtain ⟨N, hN, d, _, hd, hda, _⟩ :=
      degenerate_small_tail hn p hp hp₂ ν Λ ν₁ A C hCpos Afix hAfix
        L Cstar hL hC Θ hzero a ha hsum
    let b (j : ℕ) := d (j - N)
    have hstrict (j : ℕ) (hj : N ≤ j) :
        ∃ hjpos : 0 < j, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar
          hL hC a ha ⟨j, hjpos⟩ < b j ∧ b j < a := by
      refine ⟨hN.trans_le hj, ?_, hda (j - N)⟩
      have hidx : (⟨N + (j - N), by omega⟩ : {j : ℕ // 0 < j}) = ⟨j, hN.trans_le hj⟩ :=
        Subtype.ext (Nat.add_sub_of_le hj)
      simpa only [hidx] using hd (j - N)
    obtain ⟨tstart, htstart, Fplus, Kplus, ψ, θ, _, hcut, _⟩ :=
      hfixed Afix hAfFix A Θ hzero a ha R₀ hR₀ N hN b hstrict
    have ht : tstart < 0 := by
      have htime : 0 < intrinsicTime N := by unfold intrinsicTime; positivity
      linarith
    let h := a / Ared
    let h₀ := a / Afix
    have hh : 0 < h := div_pos ha (zero_lt_one.trans hAred)
    have hh₀ : 0 < h₀ := div_pos ha (zero_lt_one.trans hAfix)
    let c := h / h₀
    have hc : 0 ≤ c := (div_pos hh hh₀).le
    have hscale : c * h₀ = h := div_mul_cancel₀ _ hh₀.ne'
    let χ (j : ℕ) (z : Space n × ℝ) := c * max (ψ j z) (θ j z)
    let E (j : ℕ) := Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
      Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
    have hχ (j : ℕ) (hj : N ≤ j) :
        Continuous (χ j) ∧ (∀ z, χ j z ∈ Icc 0 h) ∧ E j ⊆ interior {z | χ j z = h} ∧
        IsCompact (Fplus j ∪ Kplus j) ∧ tsupport (χ j) ⊆ Fplus j ∪ Kplus j ∧
        Fplus j ∪ Kplus j ⊆ {z | tstart < z.2} := by
      obtain ⟨hjpos, hb, hF, hK, htFK, _, _, _, _, hψ, hθ⟩ := hcut j hj
      obtain ⟨hcψ, hψB, hψS, U, hU, hEU, hUeq⟩ := hψ
      obtain ⟨hcθ, hθB, hθS, W, hW, hEW, hWeq⟩ := hθ
      refine ⟨continuous_const.mul (hcψ.continuous.max hcθ.continuous), fun z =>
        ⟨mul_nonneg hc ((hψB z).1.trans (le_max_left _ _)), ?_⟩, ?_, hF.union hK, ?_, htFK⟩
      · exact (mul_le_mul_of_nonneg_left (max_le (hψB z).2 (hθB z).2) hc).trans_eq hscale
      · have hcover : E j ⊆ U ∪ W := by
          intro z hz
          have hzE : z ∈ Internal.finiteComplementPiece Θ.carrier R₀ ⟨j, hjpos⟩ := by
            rwa [Internal.finiteComplementPiece_eq Θ.carrier Θ.isOpen hzero R₀ hR₀]
          rcases le_total (intrinsicRadius p j (b j) hb) (spatialLength z.1) with hr | hr
          · exact Or.inl (hEU ⟨hzE, hr⟩)
          · exact Or.inr (hEW ⟨hzE, hr⟩)
        refine hcover.trans (interior_maximal ?_ (hU.union hW))
        intro z hz
        change c * max (ψ j z) (θ j z) = h
        rcases hz with hz | hz
        · rw [hUeq z hz, max_eq_left (hθB z).2, hscale]
        · rw [hWeq z hz, max_eq_right (hψB z).2, hscale]
      · refine tsupport_mul_subset_right.trans ?_
        exact (closure_minimal
          ((Function.support_max (ψ j) (θ j)).trans (union_subset_union subset_closure subset_closure))
          (isClosed_closure.union isClosed_closure)).trans (union_subset_union hψS hθS)
    have hexists (m : ℕ) : ∃ V,
        Internal.IsWholeSpaceObstaclePotential p A tstart (finiteObstacle (Finset.Icc N m) χ) V := by
      let J := Finset.Icc N m
      let S (j : ℕ) := Fplus j ∪ Kplus j
      have hJ (j : ℕ) (hj : j ∈ J) := hχ j (Finset.mem_Icc.mp hj).1
      obtain ⟨hcont, hbounds, hsupport⟩ := Internal.finiteObstacle_properties J χ h hh.le
        (fun j hj => (hJ j hj).1) (fun j hj z => ((hJ j hj).2.1 z).2)
      obtain ⟨_, _, _, _, _, V, hV, _⟩ :=
        Internal.obstaclePenaltiesWithLimit hn p hp₂ ν Λ ν₁ A (finiteObstacle J χ) (⋃ j ∈ J, S j)
          tstart ht h hh (J.isCompact_biUnion (fun j hj => (hJ j hj).2.2.2.1))
          (iUnion₂_subset fun j hj => (hJ j hj).2.2.2.2.2) hcont hbounds
          (hsupport.trans (iUnion₂_mono fun j hj => (hJ j hj).2.2.2.2.1))
      exact ⟨V, hV⟩
    choose V hV using hexists
    refine ⟨N, h, hN, hh, fun _ => rfl, fun h => (lt_asymm hp₂ h).elim,
      univ, χ, V, fun _ => ⟨rfl, tstart, ht, fun m _ => hV m⟩,
      fun h => (lt_asymm hp₂ h).elim, ?_⟩
    intro j hj
    obtain ⟨hcont, hbound, hlevel, hcompact, hsupport, _⟩ := hχ j hj
    exact ⟨hcont, hbound, hlevel, hcompact.of_isClosed_subset isClosed_closure hsupport,
      subset_univ _⟩

set_option linter.unusedVariables false in
/-- Choose one fixed tail family with small finite potentials at the origin. -/
theorem finite_potentials_small (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ (Ared : ℝ), A₀ ≤ Ared → ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
      (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀),
      Summable (fun k : ℕ => intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        L Cstar hL hC a ha ⟨k+1, Nat.succ_pos k⟩) →
      ∃ (N : ℕ) (h : ℝ), 0 < N ∧ 0 < h ∧ (2 < p.val → h = a/Ared) ∧ (p.val < 2 → h = a) ∧
        ∃ (S : Set (Space n × ℝ)) (χ : ℕ → Space n × ℝ → ℝ) (V : ℕ → Space n × ℝ → ℝ),
          (2 < p.val → S = univ ∧ ∃ tstart : ℝ, tstart < 0 ∧
            ∀ m ≥ N, Internal.IsWholeSpaceObstaclePotential p A tstart
              (finiteObstacle (Finset.Icc N m) χ) (V m)) ∧
          (p.val < 2 → ∃ Q : ReferenceCylinder n, S = continuation Q.domain Q.bottom ∧
            closure Θ.carrier ∩ {z | z.2 ≤ 0} ⊆ cylinder Q ∧
            (∀ m ≥ N, ∃ ψmax : ObstacleDatum Q.domain Q.bottom,
              ψmax.function = finiteObstacle (Finset.Icc N m) χ ∧
              ∀ z : continuation Q.domain Q.bottom,
                (V m z.val : EReal) = balayage p A Q.domain Q.bottom ψmax z)) ∧
          (∀ j ≥ N, Continuous (χ j) ∧ (∀ z, χ j z ∈ Icc 0 h) ∧
            (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
              Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) j ⊆ interior {z | χ j z = h} ∧
            HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ S) ∧
          (∀ m ≥ N, V m 0 < h/4) := by
  classical
  rcases (isWienerExponent_iff n p).mp hp with ⟨_, hp₂⟩ | hp₂
  · obtain ⟨C, hCpos, hbound⟩ := singular_finite_bound hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
    refine ⟨2, by norm_num, ?_⟩
    intro Ared _ A hA Θ hzero a ha R₀ hR₀ hsum
    let K := max 1 (2 / (regularizationAlpha p.val * regularizationGamma p.val))
    have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    have hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K :=
      le_max_right _ _
    obtain ⟨ε, hε, hεsmall⟩ := exists_small_budget hn p hp hp₂ K hK hKlarge
    obtain ⟨N, hN, d, hds, habove, hdsum, _, _, hsmall⟩ :=
      singular_small_tail hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC K hK hKlarge ε hε hεsmall
        C hCpos Θ hzero a ha hsum
    have hdpos (i : ℕ) : 0 < d i := by
      refine lt_of_le_of_lt ?_ (habove i)
      unfold intrinsicWienerTerm
      apply le_csSup
      · refine ⟨a, ?_⟩
        rintro q (⟨_, hqa, _⟩ | hq)
        · exact hqa
        · exact (mem_singleton_iff.mp hq).le.trans ha.le
      · exact Or.inr rfl
    have hd (i : ℕ) : 0 ≤ d i := (hdpos i).le
    have htotal : 0 < ∑' i, d i := hds.tsum_pos hd 0 (hdpos 0)
    obtain ⟨inner, outer, ψ, Q, hΘQ, V, hfamily, hfit, hV⟩ :=
      singular_fixed_obstacles hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀ hR₀
        N hN K hK hKlarge ε hε hεsmall d hd hds htotal habove hdsum
    have hVm := hbound A Θ hzero a ha R₀ hR₀ N hN K hK hKlarge ε hε hεsmall
      d hd hds htotal habove hdsum inner outer ψ hfamily Q hΘQ hfit V hV hsmall
    let χ (j : ℕ) := ψ (j - N)
    refine ⟨N, a, hN, ha, fun h => (lt_asymm hp₂ h).elim, fun _ => rfl,
      continuation Q.domain Q.bottom, χ, V, fun h => (lt_asymm hp₂ h).elim,
      fun _ => ⟨Q, rfl, hΘQ, ?_⟩, ?_, fun m hm => (hVm m hm).1.trans_lt (hVm m hm).2⟩
    · intro m hm
      obtain ⟨φ, hφ, hval⟩ := hV m hm
      refine ⟨φ, hφ.trans ?_, hval⟩
      funext z
      unfold finiteObstacle
      congr 2
      ext t
      simp only [mem_ofPred_eq, Finset.mem_range, Finset.mem_Icc, χ]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨N + i, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel_left]⟩
      · rintro ⟨j, ⟨hNj, hjm⟩, rfl⟩
        exact ⟨j - N, by omega, rfl⟩
    · intro j hj
      let i := j - N
      have hji : N + i = j := Nat.add_sub_of_le hj
      obtain ⟨_, _, _, _, _, _, houter, _, _, _, hc, hbound, hlevel, hsupport⟩ := hfamily i
      refine ⟨hc.continuous, hbound, ?_,
        ((inner i).isCompact.union houter).of_isClosed_subset isClosed_closure hsupport, ?_⟩
      · simpa only [χ, ← hji, Nat.add_sub_cancel_left] using hlevel
      · exact hsupport.trans (((union_subset_union
          ((inner i).subset.trans subset_closure) Subset.rfl).trans (hfit.2.2.1 i)).trans
            (cylinder_subset_continuation Q))
  · obtain ⟨B₀, Af, hB₀, hAf, hfixed⟩ :=
      degenerate_fixed_obstacles hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
    obtain ⟨At, C, _, hCpos, hbound⟩ :=
      degenerate_finite_bound hn p hp hp₂ ν Λ ν₁ L Cstar hL hC B₀ hB₀
    refine ⟨max Af At, hAf.trans_le (le_max_left _ _), ?_⟩
    intro Ared hAred A hA Θ hzero a ha R₀ hR₀ hsum
    have hAfRed : Af ≤ Ared := (le_max_left Af At).trans hAred
    have hAtRed : At ≤ Ared := (le_max_right Af At).trans hAred
    have hAred₁ : 1 < Ared := hAf.trans_le hAfRed
    obtain ⟨N, hN, d, hds, hd, hda, hsmall⟩ :=
      degenerate_small_tail hn p hp hp₂ ν Λ ν₁ A C hCpos Ared hAred₁
        L Cstar hL hC Θ hzero a ha hsum
    let b (j : ℕ) := d (j - N)
    have hstrict (j : ℕ) (hj : N ≤ j) :
        ∃ hjpos : 0 < j, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar
          hL hC a ha ⟨j, hjpos⟩ < b j ∧ b j < a := by
      refine ⟨hN.trans_le hj, ?_, hda (j - N)⟩
      have hidx : (⟨N + (j - N), by omega⟩ : {j : ℕ // 0 < j}) = ⟨j, hN.trans_le hj⟩ :=
        Subtype.ext (Nat.add_sub_of_le hj)
      simpa only [hidx] using hd (j - N)
    obtain ⟨tstart, htstart, Fplus, Kplus, ψ, θ, V, hcut, hV⟩ :=
      hfixed Ared hAfRed A Θ hzero a ha R₀ hR₀ N hN b hstrict
    have htime : 0 < intrinsicTime N := by unfold intrinsicTime; positivity
    have ht : tstart < 0 := by linarith only [htstart, htime]
    let h := a / Ared
    have hh : 0 < h := div_pos ha (zero_lt_one.trans hAred₁)
    let χ (j : ℕ) (z : Space n × ℝ) := max (ψ j z) (θ j z)
    have hshift (i : ℕ) : b (N + i) = d i := by
      simp only [b, Nat.add_sub_cancel_left]
    have hbsum : Summable (fun i => b (N + i)) := by simpa only [hshift] using hds
    have hbsmall : C * (∑' i, b (N + i)) < h / 4 := by simpa only [hshift] using hsmall
    have hVm := hbound Ared hAtRed A Θ hzero a ha R₀ hR₀ N hN b hstrict
      tstart ht Fplus Kplus ψ θ hcut V hV hbsum hbsmall
    refine ⟨N, h, hN, hh, fun _ => rfl, fun h => (lt_asymm hp₂ h).elim, univ, χ, V,
      fun _ => ⟨rfl, tstart, ht, hV⟩, fun h => (lt_asymm hp₂ h).elim, ?_,
      fun m hm => (hVm m hm).1.trans_lt (hVm m hm).2⟩
    intro j hj
    obtain ⟨hjpos, hb, hF, hK, _, _, _, _, _, hψ, hθ⟩ := hcut j hj
    obtain ⟨hcψ, hψB, hψS, U, hU, hEU, hUeq⟩ := hψ
    obtain ⟨hcθ, hθB, hθS, W, hW, hEW, hWeq⟩ := hθ
    refine ⟨hcψ.continuous.max hcθ.continuous,
      fun z => ⟨(hψB z).1.trans (le_max_left _ _), max_le (hψB z).2 (hθB z).2⟩,
      ?_, (hF.union hK).of_isClosed_subset isClosed_closure ?_, subset_univ _⟩
    · refine (show _ ⊆ U ∪ W from ?_).trans (interior_maximal ?_ (hU.union hW))
      · intro z hz
        have hzE : z ∈ Internal.finiteComplementPiece Θ.carrier R₀ ⟨j, hjpos⟩ := by
          rwa [Internal.finiteComplementPiece_eq Θ.carrier Θ.isOpen hzero R₀ hR₀]
        rcases le_total (intrinsicRadius p j (b j) hb) (spatialLength z.1) with hr | hr
        · exact Or.inl (hEU ⟨hzE, hr⟩)
        · exact Or.inr (hEW ⟨hzE, hr⟩)
      · intro z hz
        change max (ψ j z) (θ j z) = h
        rcases hz with hz | hz
        · rw [hUeq z hz, max_eq_left (hθB z).2]
        · rw [hWeq z hz, max_eq_right (hψB z).2]
    · exact (closure_minimal
        ((Function.support_max (ψ j) (θ j)).trans (union_subset_union subset_closure subset_closure))
        (isClosed_closure.union isClosed_closure)).trans (union_subset_union hψS hθS)

open Analysis.Comparison (comparisonBox lowerRegularization lowerRegularization_mono_on
  le_lowerRegularization_of_continuousOn)
open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)

/-- A bounded continuous obstacle is dominated by its regularized reduction, which
retains comparison with continuous tests. -/
private theorem continuous_reduction_properties {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {ψ : Space n × ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hconst : _root_.PParabolic.Coefficient.IsSuperparabolic p A U (fun _ => (h : EReal)))
    (hψc : Continuous ψ) (hψ : ∀ z, ψ z ≤ h) :
    let F := lowerRegularization U (Internal.pointwiseReduction p A U ψ)
    _root_.PParabolic.Coefficient.IsSuperparabolic p A U F ∧
      ∀ z ∈ U, F z ∈ Icc 0 (h : EReal) ∧ (ψ z : EReal) ≤ F z := by
  let R := Internal.pointwiseReduction p A U ψ
  let F := lowerRegularization U R
  obtain ⟨hlsc, hbelow, hgreat⟩ := lowerRegularization_is_lsc_envelope U hconst.1 R
  have hc : (fun _ => (h : EReal)) ∈ Internal.pointwiseMajorants p A U ψ :=
    ⟨hconst.2, fun z _ => ⟨EReal.coe_nonneg.mpr hh, EReal.coe_le_coe_iff.mpr (hψ z)⟩⟩
  have hB (z : Space n × ℝ) (hz : z ∈ U) : F z ∈ Icc 0 (h : EReal) :=
    ⟨hgreat (fun _ => 0) lowerSemicontinuousOn_const
        (fun y hy => le_iInf fun v => (v.property.2 y hy).1) z hz,
      (hbelow z hz).trans (iInf_le
        (fun v : Internal.pointwiseMajorants p A U ψ => v.val z) ⟨_, hc⟩)⟩
  refine ⟨⟨hconst.1, hlsc, fun z hz => (EReal.bot_lt_zero.trans_le (hB z hz).1).ne',
    fun z hz => subset_closure ⟨hz, ((hB z hz).2.trans_lt (EReal.coe_lt_top h)).ne⟩, ?_⟩,
    fun z hz => ⟨hB z hz, hgreat _ (continuous_coe_real_ereal.comp hψc).continuousOn.lowerSemicontinuousOn
      (fun y hy => le_iInf fun v => (v.property.2 y hy).2) z hz⟩⟩
  intro l r s t hlr hst hbox q hq hpar hbd
  let Q := comparisonBox l r s t
  have hQU : Q ⊆ U := subset_closure.trans hbox
  apply le_lowerRegularization_of_continuousOn U Q
    ((Equation.Internal.Comparison.spatialBox_isOpen l r).prod isOpen_Ioo)
    hQU R q (hq.mono subset_closure)
  intro z hz
  apply le_iInf
  intro v
  exact v.property.1.2.2.2 l r s t hlr hst hbox q hq hpar (fun y hy => by
    have hyU := hbox (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      l r s t hst hy)
    exact (hbd y hy).trans ((hbelow y hyU).trans
      (iInf_le (fun w : Internal.pointwiseMajorants p A U ψ => w.val y) v))) z hz

/-- In dimension at least two and the Wiener exponent range, a structural whole-space obstacle
potential on the common ray for a continuous obstacle bounded above by a nonnegative height
agrees pointwise on the ray with its lower-regularized reduction. -/
private theorem whole_space_potential_eq_ray_reduction
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {b h : ℝ} (hh : 0 ≤ h) {ψ V : Space n × ℝ → ℝ}
    (hψc : Continuous ψ) (hψ : ∀ z, ψ z ≤ h)
    (hV : Internal.IsWholeSpaceObstaclePotential p A b ψ V) :
    ∀ z ∈ {z : Space n × ℝ | b < z.2}, (V z : EReal) =
      lowerRegularization {y : Space n × ℝ | b < y.2}
        (Internal.pointwiseReduction p A {y : Space n × ℝ | b < y.2} ψ) z := by
  classical
  obtain ⟨_, hψ₀, hψbdd, hψcs, hpast, hval⟩ := hV
  let P : Set (Space n × ℝ) := {y | b < y.2}
  let U (R : ℝ) : Set (Space n × ℝ) := euclideanBall R ×ˢ Ioi b
  let F (R : ℝ) := lowerRegularization (U R) (Internal.pointwiseReduction p A (U R) ψ)
  let W (z : Space n × ℝ) := (V z : EReal)
  have hP : IsOpen P := isOpen_lt continuous_const continuous_snd
  have hU (R : ℝ) : IsOpen (U R) := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hUP (R : ℝ) : U R ⊆ P := fun _ hz => hz.2
  have hmono {R T : ℝ} (hRT : R ≤ T) : U R ⊆ U T := by
    rintro z ⟨hz, ht⟩
    exact ⟨(show spatialLength z.1 < R from hz).trans_le hRT, ht⟩
  have hF (R : ℝ) := continuous_reduction_properties hh
    (Internal.realConstants hn p hp ν Λ ν₁ A (U R) (hU R) h).2.1 hψc hψ
  have hfit (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKP : K ⊆ P) :
      ∃ R > (0 : ℝ), K ⊆ U R := by
    obtain ⟨s, hs⟩ := hK.bddAbove_image
      (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
    let R := max s 0 + 1
    have hr : max s 0 < R := lt_add_one _
    exact ⟨R, (le_max_right s 0).trans_lt hr,
      fun z hz => ⟨(hs ⟨z, hz, rfl⟩).trans_lt ((le_max_left s 0).trans_lt hr), hKP hz⟩⟩
  have hsample {R : ℝ} (hR : 0 < R) (hψR : tsupport ψ ⊆ U R)
      {z : Space n × ℝ} (hz : z ∈ U R) : F R z ≤ W z := by
    rw [show W z = _ from hval ⟨z, hUP R hz⟩]
    exact le_iSup_of_le ⟨⟨R, hR⟩, hψR, hz⟩ le_rfl
  have hlocal (R : ℝ) (hR : 0 < R) (hψR : tsupport ψ ⊆ U R) :
      _root_.PParabolic.Coefficient.IsSuperparabolic p A (U R) W := by
    let r (k : Internal.PositiveIndex) : ℝ := R + k.val
    let u (k : Internal.PositiveIndex) (z : Space n × ℝ) := (F (r k) z).toReal
    have hRr (k : Internal.PositiveIndex) : R ≤ r k := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hru (k : Internal.PositiveIndex) {z : Space n × ℝ} (hz : z ∈ U (r k)) :
        (u k z : EReal) = F (r k) z :=
      Internal.coe_toReal_of_mem_Icc ((hF (r k)).2 z hz).1
    have hu (k : Internal.PositiveIndex) :
        _root_.PParabolic.Coefficient.IsSuperparabolic p A (U R) (fun z => (u k z : EReal)) :=
      Internal.superparabolic_congrOn ((hF (r k)).1.restrict (hU R) (hmono (hRr k)))
        (fun _ hz => (hru k (hmono (hRr k) hz)).symm)
    have hb (k : Internal.PositiveIndex) (z : Space n × ℝ) (hz : z ∈ U R) :
        u k z ∈ Icc 0 h := by
      have hzr := hmono (hRr k) hz
      have hzB : F (r k) z ∈ Icc 0 (h : EReal) := ((hF (r k)).2 z hzr).1
      rw [← hru k hzr] at hzB
      exact ⟨EReal.coe_nonneg.mp hzB.1, EReal.coe_le_coe_iff.mp hzB.2⟩
    have hm (z : Space n × ℝ) (hz : z ∈ U R) : Monotone (fun k => u k z) := by
      intro i j hij
      have hrij : r i ≤ r j := add_le_add le_rfl (Nat.cast_le.mpr hij)
      apply EReal.coe_le_coe_iff.mp
      rw [hru i (hmono (hRr i) hz), hru j (hmono (hRr j) hz)]
      exact Internal.regularizedReduction_le_of_subset (hU (r i)) (hmono hrij)
        (fun _ _ => le_rfl) z
    refine Internal.superparabolic_congrOn
      (Internal.monotoneSuperparabolicLimit hn p hp ν Λ ν₁ A (U R) h u hu hb hm) ?_
    intro z hz
    have hbdd : BddAbove (range fun k => u k z) :=
      ⟨h, by rintro _ ⟨k, rfl⟩; exact (hb k z hz).2⟩
    apply le_antisymm
    · apply EReal.coe_le_coe_iff.mpr
      refine ciSup_le fun k => EReal.coe_le_coe_iff.mp ?_
      rw [hru k (hmono (hRr k) hz)]
      exact hsample (hR.trans_le (hRr k)) (hψR.trans (hmono (hRr k)))
        (hmono (hRr k) hz)
    · rw [show W z = _ from hval ⟨z, hUP R hz⟩]
      apply iSup_le
      intro T
      obtain ⟨i, hi⟩ := exists_nat_gt (T.val.val - R)
      let k : Internal.PositiveIndex := ⟨i + 1, Nat.succ_pos i⟩
      have hTr : T.val.val ≤ r k := by
        dsimp only [r, k]
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [hi]
      change F T.val.val z ≤ _
      exact (Internal.regularizedReduction_le_of_subset (hU T.val.val) (hmono hTr)
        (fun _ _ => le_rfl) z).trans ((hru k (hmono (hRr k) hz)).symm.trans_le
          (EReal.coe_le_coe_iff.mpr (le_ciSup hbdd k)))
  have hmajor (z : Space n × ℝ) (hz : z ∈ P) : 0 ≤ W z ∧ (ψ z : EReal) ≤ W z := by
    obtain ⟨R, hR, hRfit⟩ := hfit _ (hψcs.insert z)
      (insert_subset_iff.mpr ⟨hz, hpast⟩)
    have hzR := hRfit (mem_insert z _)
    have hle := hsample hR (fun _ hy => hRfit (mem_insert_of_mem _ hy)) hzR
    exact ⟨((hF R).2 z hzR).1.1.trans hle, ((hF R).2 z hzR).2.trans hle⟩
  have hsuper : _root_.PParabolic.Coefficient.IsSuperparabolic p A P W := by
    refine ⟨hP, ?_, fun z _ => EReal.coe_ne_bot _,
      fun z hz => subset_closure ⟨hz, EReal.coe_ne_top _⟩, ?_⟩
    · intro z hz c hc
      obtain ⟨R, hR, hRfit⟩ := hfit _ (hψcs.insert z)
        (insert_subset_iff.mpr ⟨hz, hpast⟩)
      have hzR := hRfit (mem_insert z _)
      have hl := (hlocal R hR (fun _ hy => hRfit (mem_insert_of_mem _ hy))).2.1 z hzR c hc
      rw [(hU R).nhdsWithin_eq hzR] at hl
      rwa [hP.nhdsWithin_eq hz]
    · intro l r s t hlr hst hbox q hq hpar hbd
      have hK : IsCompact (closure (comparisonBox l r s t)) := by
        rw [Equation.Internal.Comparison.comparisonBox_closure l r hst]
        exact (Equation.Internal.Comparison.spatialBox_closure_isCompact l r).prod isCompact_Icc
      obtain ⟨R, hR, hRfit⟩ := hfit _ (hK.union hψcs) (union_subset hbox hpast)
      exact (hlocal R hR (fun _ hy => hRfit (Or.inr hy))).2.2.2.2
        l r s t hlr hst (fun _ hy => hRfit (Or.inl hy)) q hq hpar hbd
  intro z hz
  change W z = lowerRegularization P (Internal.pointwiseReduction p A P ψ) z
  apply le_antisymm
  · rw [show W z = _ from hval ⟨z, hz⟩]
    apply iSup_le
    intro R
    exact Internal.regularizedReduction_le_of_subset (hU R.val.val) (hUP R.val.val)
      (fun _ _ => le_rfl) z
  · have hW : W ∈ Internal.pointwiseMajorants p A P ψ := ⟨hsuper.2, hmajor⟩
    exact ((lowerRegularization_is_lsc_envelope P hP _).2.1 z hz).trans
      (iInf_le (fun v : Internal.pointwiseMajorants p A P ψ => v.val z) ⟨W, hW⟩)

set_option linter.unusedVariables false in
/-- Each finite tail potential stays within the common height, dominates its
obstacle, and increases when the next piece is added. -/
theorem finite_family_order (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (N : ℕ) (hN : 0 < N) (h : ℝ) (hh : 0 < h) (S : Set (Space n × ℝ)) (hS : IsOpen S)
    (V : ℕ → Space n × ℝ → ℝ) (χ : ℕ → Space n × ℝ → ℝ)
    (hχ : ∀ j ≥ N, Continuous (χ j) ∧ (∀ z, χ j z ∈ Icc 0 h) ∧
      HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ S)
    (hV : (∀ m ≥ N, ∀ z ∈ S, (V m z : EReal) = Analysis.Comparison.lowerRegularization S
          (Internal.pointwiseReduction p A S (finiteObstacle (Finset.Icc N m) χ)) z) ∨
      (S = univ ∧ ∃ tstart : ℝ, tstart < 0 ∧
        ∀ m ≥ N, Internal.IsWholeSpaceObstaclePotential p A tstart
          (finiteObstacle (Finset.Icc N m) χ) (V m))) :
    ∀ m ≥ N, _root_.PParabolic.Coefficient.IsSuperparabolic p A S (fun z => (V m z : EReal)) ∧ ∀ z ∈ S,
      V m z ∈ Icc 0 h ∧ V m z ≤ V (m+1) z ∧ finiteObstacle (Finset.Icc N m) χ z ≤ V m z := by
  let ψ (m : ℕ) := finiteObstacle (Finset.Icc N m) χ
  have hψ (m : ℕ) : Continuous (ψ m) ∧ ∀ z, ψ m z ∈ Icc 0 h :=
    let H := Internal.finiteObstacle_properties (Finset.Icc N m) χ h hh.le
      (fun j hj => (hχ j (Finset.mem_Icc.mp hj).1).1)
      (fun j hj z => ((hχ j (Finset.mem_Icc.mp hj).1).2.1 z).2)
    ⟨H.1, H.2.1⟩
  have hψmono (m : ℕ) (z : Space n × ℝ) : ψ m z ≤ ψ (m + 1) z := by
    change sSup ({v : ℝ | ∃ j ∈ Finset.Icc N m, v = χ j z} ∪ {0}) ≤ ψ (m + 1) z
    refine csSup_le ⟨0, Or.inr rfl⟩ ?_
    rintro v hv
    refine le_csSup ⟨h, ?_⟩ ?_
    · rintro w (⟨j, hj, rfl⟩ | hw)
      · exact ((hχ j (Finset.mem_Icc.mp hj).1).2.1 z).2
      · exact (mem_singleton_iff.mp hw).trans_le hh.le
    · rcases hv with ⟨j, hj, rfl⟩ | hv
      · obtain ⟨hNj, hjm⟩ := Finset.mem_Icc.mp hj
        exact Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hNj, hjm.trans (Nat.le_succ m)⟩, rfl⟩
      · exact Or.inr hv
  have hlocal (U : Set (Space n × ℝ)) (hU : IsOpen U)
      (hval : ∀ m ≥ N, ∀ z ∈ U,
        (V m z : EReal) = lowerRegularization U (Internal.pointwiseReduction p A U (ψ m)) z)
      (m : ℕ) (hm : N ≤ m) :
      _root_.PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (V m z : EReal)) ∧ ∀ z ∈ U,
        V m z ∈ Icc 0 h ∧ V m z ≤ V (m + 1) z ∧ ψ m z ≤ V m z := by
    obtain ⟨hsuper, hb⟩ := continuous_reduction_properties hh.le
      (Internal.realConstants hn p hp ν Λ ν₁ A U hU h).2.1 (hψ m).1
      (fun z => ((hψ m).2 z).2)
    refine ⟨Internal.superparabolic_congrOn hsuper (fun z hz => (hval m hm z hz).symm), ?_⟩
    intro z hz
    have hzB := hb z hz
    rw [← hval m hm z hz] at hzB
    refine ⟨⟨EReal.coe_nonneg.mp hzB.1.1, EReal.coe_le_coe_iff.mp hzB.1.2⟩, ?_,
      EReal.coe_le_coe_iff.mp hzB.2⟩
    apply EReal.coe_le_coe_iff.mp
    rw [hval m hm z hz, hval (m + 1) (hm.trans (Nat.le_succ m)) z hz]
    exact lowerRegularization_mono_on U _ _
      (fun y _ => Internal.pointwiseReduction_mono (fun x _ => hψmono m x) y) z
  rcases hV with hval | ⟨rfl, b, _, hwhole⟩
  · exact hlocal S hS hval
  · let P : Set (Space n × ℝ) := {z | b < z.2}
    have hP : IsOpen P := isOpen_lt continuous_const continuous_snd
    have hval (m : ℕ) (hm : N ≤ m) := whole_space_potential_eq_ray_reduction hn p hp ν Λ ν₁ A
      hh.le (hψ m).1 (fun z => ((hψ m).2 z).2) (hwhole m hm)
    intro m hm
    obtain ⟨hsuper, horder⟩ := hlocal P hP hval m hm
    have hzero := (Internal.realConstants hn p hp ν Λ ν₁ A univ isOpen_univ 0).2.1.2
    have hPprod : (univ ×ˢ (univ ∩ Ioi b) : Set (Space n × ℝ)) = P := by
      ext z
      simp only [P, univ_inter, mem_prod, mem_univ, mem_Ioi, mem_ofPred_eq, true_and]
    have hext := Internal.isSuperparabolic_zero_extend_past (D := univ) (I := univ)
      hzero b (hPprod ▸ hsuper.2)
      (fun z hz => EReal.coe_nonneg.mpr (horder z (hPprod ▸ hz)).1.1)
    rw [univ_prod_univ] at hext
    refine ⟨Internal.superparabolic_congrOn ⟨isOpen_univ, hext⟩ ?_, ?_⟩
    · intro z _
      change (if b < z.2 then (V m z : EReal) else 0) = (V m z : EReal)
      by_cases hz : b < z.2
      · rw [if_pos hz]
      · rw [if_neg hz, (hwhole m hm).1 z (le_of_not_gt hz), EReal.coe_zero]
    · intro z _
      by_cases hz : b < z.2
      · exact horder z hz
      · have hz' := le_of_not_gt hz
        obtain ⟨hpre, _, _, _, hpast, _⟩ := hwhole m hm
        have hψzero : ψ m z = 0 := image_eq_zero_of_notMem_tsupport (fun hzψ => hz (hpast hzψ))
        change V m z ∈ Icc 0 h ∧ V m z ≤ V (m + 1) z ∧ ψ m z ≤ V m z
        rw [hpre z hz', (hwhole (m + 1) (hm.trans (Nat.le_succ m))).1 z hz', hψzero]
        exact ⟨⟨le_rfl, hh.le⟩, le_rfl, le_rfl⟩

set_option linter.unusedVariables false in
/-- The pointwise supremum of the increasing finite tail potentials is
superparabolic and retains their common height bound. -/
theorem increasing_tail_majorant (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (N : ℕ) (hN : 0 < N) (h : ℝ) (hh : 0 < h) (S : Set (Space n × ℝ)) (hS : IsOpen S)
    (V : ℕ → Space n × ℝ → ℝ)
    (hV : ∀ m ≥ N, _root_.PParabolic.Coefficient.IsSuperparabolic p A S (fun z => (V m z : EReal)) ∧
      (∀ z ∈ S, V m z ∈ Icc 0 h ∧ V m z ≤ V (m+1) z)) :
    _root_.PParabolic.Coefficient.IsSuperparabolic p A S (fun z => (tailSup N V z : EReal)) ∧
      ∀ z ∈ S, tailSup N V z ∈ Icc 0 h := by
  have htail (k : ℕ) := hV (N + k) (Nat.le_add_right N k)
  have hmono (z : Space n × ℝ) (hz : z ∈ S) : Monotone (fun k : ℕ => V (N + k) z) :=
    monotone_nat_of_le_succ fun k => (htail k).2 z hz |>.2
  let u (k : Internal.PositiveIndex) := V (N + (k.val - 1))
  have hu (k : Internal.PositiveIndex) : _root_.PParabolic.Coefficient.IsSuperparabolic p A S (fun z => (u k z : EReal)) :=
    (htail (k.val - 1)).1
  have hb (k : Internal.PositiveIndex) (z : Space n × ℝ) (hz : z ∈ S) : u k z ∈ Icc 0 h :=
    ((htail (k.val - 1)).2 z hz).1
  have hm (z : Space n × ℝ) (hz : z ∈ S) : Monotone (fun k => u k z) := by
    intro i j hij
    exact hmono z hz (Nat.sub_le_sub_right (show i.val ≤ j.val from hij) 1)
  have hindex : Function.Surjective (fun k : Internal.PositiveIndex => k.val - 1) := by
    intro k
    exact ⟨⟨k + 1, Nat.succ_pos k⟩, Nat.add_sub_cancel k 1⟩
  have hsup (z : Space n × ℝ) : (⨆ k, u k z) = tailSup N V z :=
    congrArg sSup (hindex.range_comp (fun k => V (N + k) z))
  refine ⟨Internal.superparabolic_congrOn
    (Internal.monotoneSuperparabolicLimit hn p hp ν Λ ν₁ A S h u hu hb hm)
    (fun z _ => congrArg (fun r : ℝ => (r : EReal)) (hsup z)), ?_⟩
  intro z hz
  have hbound (k : ℕ) : V (N + k) z ∈ Icc 0 h := ((htail k).2 z hz).1
  have hbdd : BddAbove (range fun k : ℕ => V (N + k) z) :=
    ⟨h, forall_mem_range.mpr fun k => (hbound k).2⟩
  exact ⟨(hbound 0).1.trans (le_ciSup hbdd 0), ciSup_le fun k => (hbound k).2⟩

set_option linter.unusedVariables false in
/-- Each complementary point in the past window has a fixed neighborhood on which
the tail supremum reaches the obstacle height. -/
theorem tail_past_contact (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N) (h : ℝ) (hh : 0 < h)
    (S : Set (Space n × ℝ)) (hS : IsOpen S)
    (V : ℕ → Space n × ℝ → ℝ) (χ : ℕ → Space n × ℝ → ℝ)
    (hχ : ∀ j ≥ N, Continuous (χ j) ∧ (∀ z, χ j z ∈ Icc 0 h) ∧
      (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
        Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) j ⊆ interior {z | χ j z = h} ∧
      HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ S)
    (hV : ∀ m ≥ N, ∀ z ∈ S, V m z ∈ Icc 0 h ∧
      finiteObstacle (Finset.Icc N m) χ z ≤ V m z) :
    ∀ z ∈ Θ.carrierᶜ ∩ pastWindow (n := n) R₀ N,
      z ∈ interior {y | y ∈ S ∧ tailSup N V y = h} := by
  intro z ⟨hzΘ, hzB, hzlo, hzhi⟩
  have hspace : spatialLength z.1 < R₀ :=
    (show spatialLength z.1 < R₀ / 2 from hzB).trans (half_lt_self hR₀)
  open PParabolic.Capacity.Necessity (dyadicTime) in
  have hband : ∃ j ≥ N, z.2 ∈ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j) := by
    have hclock (i : ℕ) : dyadicTime (i : ℤ) = intrinsicTime i := by
      simp only [dyadicTime, intrinsicTime, Int.cast_natCast,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
    obtain ⟨j, hj, hjz⟩ := Boundary.Internal.Necessity.necessity_complement_dyadic_tail_cover
      Θ.carrier R₀ N z hzΘ hspace.le (by rw [hclock]; exact hzlo) hzhi
    exact ⟨j, hj, by simpa only [hclock] using hjz.2.2⟩
  obtain ⟨j, hj, hjt⟩ := hband
  have hzE : z ∈ Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
      Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j)) :=
    ⟨hzΘ, subset_closure hspace, hjt⟩
  obtain ⟨_, _, hχcontact, _, hχsupport⟩ := hχ j hj
  refine interior_maximal ?_ isOpen_interior (hχcontact hzE)
  intro y hy
  have hyχ : χ j y = h := interior_subset (s := {x | χ j x = h}) hy
  have hyS : y ∈ S := hχsupport (subset_tsupport (χ j) (by
    change χ j y ≠ 0
    rw [hyχ]
    exact hh.ne'))
  have hupper (k : ℕ) : V (N + k) y ≤ h :=
    (hV _ (Nat.le_add_right N k) y hyS).1.2
  have hcontact (m : ℕ) (hjm : j ≤ m) : h ≤ V m y := by
    have hχle : χ j y ≤ finiteObstacle (Finset.Icc N m) χ y := by
      unfold finiteObstacle
      refine le_csSup ⟨h, ?_⟩ (Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hj, hjm⟩, rfl⟩)
      rintro v (⟨i, hi, rfl⟩ | hv)
      · exact ((hχ i (Finset.mem_Icc.mp hi).1).2.1 y).2
      · exact (mem_singleton_iff.mp hv).trans_le hh.le
    calc
      h = χ j y := hyχ.symm
      _ ≤ V m y := hχle.trans (hV m (hj.trans hjm) y hyS).2
  refine ⟨hyS, le_antisymm (ciSup_le hupper) ?_⟩
  have hjval : h ≤ V (N + (j - N)) y := by
    rw [Nat.add_sub_of_le hj]
    exact hcontact j le_rfl
  exact le_ciSup_of_le ⟨h, forall_mem_range.mpr hupper⟩ (j - N) hjval

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, a nonnegative bounded structural
superparabolic tail supremum on an open set containing the origin retains the finite smallness
bound at the origin and agrees there with its past essential lower limit. -/
theorem tail_canonical_past_recovery (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (N : ℕ) (hN : 0 < N) (h : ℝ) (hh : 0 < h) (S : Set (Space n × ℝ)) (hS : IsOpen S)
    (V : ℕ → Space n × ℝ → ℝ) (h0 : (0 : Space n × ℝ) ∈ S)
    (hU : _root_.PParabolic.Coefficient.IsSuperparabolic p A S (fun z => (tailSup N V z : EReal)) ∧
      ∀ z ∈ S, tailSup N V z ∈ Icc 0 h)
    (hfinite : ∀ m ≥ N, V m 0 < h/4) :
    tailSup N V 0 = (⨆ k : ℕ, V (N+k) 0) ∧ tailSup N V 0 ≤ h/4 ∧
      (tailSup N V 0 : EReal) = pastEssLiminf S (tailSup N V) ⟨0,h0⟩ := by
  have hbound : Internal.locallyBoundedValues S (tailSup N V) := by
    intro z _
    refine ⟨h, mem_of_superset self_mem_nhdsWithin fun y hy => ?_⟩
    change |tailSup N V y| ≤ h
    rw [abs_of_nonneg (hU.2 y hy).1]
    exact (hU.2 y hy).2
  exact ⟨rfl, ciSup_le (fun k => (hfinite (N + k) (Nat.le_add_right N k)).le),
    Internal.pastRepresentative hn p hp ν Λ ν₁ A S hS (tailSup N V) hbound hU.1 ⟨0,h0⟩⟩

open MeasureTheory in
set_option linter.unusedVariables false in
/-- Past recovery and complementary contact give small interior values converging to
the origin. -/
theorem past_interior_sequence (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N) (h : ℝ) (hh : 0 < h)
    (S : Set (Space n × ℝ)) (hS : IsOpen S) (h0 : (0 : Space n × ℝ) ∈ S)
    (U : Space n × ℝ → ℝ) (hrec : pastEssLiminf S U ⟨0,h0⟩ ≤ (↑(h/4) : EReal))
    (hcontact : ∀ z ∈ Θ.carrierᶜ ∩ pastWindow (n := n) R₀ N ∩ S, U z = h) :
    ∃ (z : ℕ → pastPart Θ) (hz : Tendsto (fun k => (z k).val) atTop (𝓝 0)),
      (∀ k, (z k).val ∈ S ∧ U (z k).val < h/2) ∧
        Filter.limsup (fun k => (U (z k).val : EReal)) atTop ≤ (↑(h/2) : EReal) := by
  let B : Set (Space n × ℝ) := euclideanBall (R₀ / 2) ×ˢ Ioi (-2 * intrinsicTime N)
  have hB : IsOpen B := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioi
  have hB0 : (0 : Space n × ℝ) ∈ B := by
    refine ⟨?_, ?_⟩
    · change spatialLength (0 : Space n) < R₀ / 2
      simpa [Analysis.spatialLength_eq_norm] using half_pos hR₀
    · change -2 * intrinsicTime N < 0
      have htime : 0 < intrinsicTime N := by unfold intrinsicTime; positivity
      exact mul_neg_of_neg_of_pos (by norm_num) htime
  let L : Set (Space n × ℝ) := (pastWindow R₀ N ∩ S) ∩ {y | U y < h / 2}
  have hclosure : (0 : Space n × ℝ) ∈ closure L := by
    apply mem_closure_iff.mpr
    intro o ho ho0
    by_contra hnone
    let V := o ∩ B
    let P := V ∩ {y : Space n × ℝ | y.2 < 0}
    have hV : IsOpen V := ho.inter hB
    have hP : IsOpen P := hV.inter (isOpen_lt continuous_snd continuous_const)
    have hfloor : ∀ᵐ y ∂((volume.restrict S).restrict P), (↑(h / 2) : EReal) ≤ (U y : EReal) := by
      rw [Measure.restrict_restrict hP.measurableSet]
      filter_upwards [ae_restrict_mem (hP.measurableSet.inter hS.measurableSet)] with y hy
      have hyWindow : y ∈ pastWindow R₀ N := ⟨hy.1.1.2.1, hy.1.1.2.2, hy.1.2⟩
      exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hyU =>
        hnone ⟨y, hy.1.1.1, ⟨⟨hyWindow, hy.2⟩, hyU⟩⟩)
    have hinf : essInf (fun y => (U y : EReal)) ((volume.restrict S).restrict P) ≤
        pastEssLiminf S U ⟨0,h0⟩ := by
      unfold pastEssLiminf
      exact le_iSup_of_le V (le_iSup_of_le (hV.mem_nhds ⟨ho0, hB0⟩) le_rfl)
    have hgap : (↑(h / 4) : EReal) < (↑(h / 2) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith only [hh])
    exact hgap.not_ge ((le_essInf_of_ae_le _ hfloor).trans (hinf.trans hrec))
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hclosure
  have hxPast (k : ℕ) : x k ∈ pastPart Θ := by
    have hxk := hx k
    refine ⟨?_, hxk.1.1.2.2⟩
    by_contra hk
    have heq := hcontact (x k) ⟨⟨hk, hxk.1.1⟩, hxk.1.2⟩
    have hlow : U (x k) < h / 2 := hxk.2
    linarith only [heq, hlow, hh]
  refine ⟨fun k => ⟨x k, hxPast k⟩, hlim, fun k => ⟨(hx k).1.2, (hx k).2⟩, ?_⟩
  refine limsup_le_of_le (h := ?_)
  exact Eventually.of_forall fun k => EReal.coe_le_coe_iff.mpr
    (show U (x k) < h / 2 from (hx k).2).le

set_option linter.unusedVariables false in
/-- Contact in the past window and a strict sequential deficit give irregularity
through the past-domain Perron criterion. -/
theorem apply_past_majorant_irregularity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N) (h : ℝ) (hh : 0 < h)
    (S : Set (Space n × ℝ)) (U : Space n × ℝ → ℝ)
    (hUs : _root_.PParabolic.Coefficient.IsSuperparabolic p A S (fun z => (U z : EReal)))
    (hUb : ∀ z ∈ S, U z ∈ Icc 0 h) (hfit : pastPart Θ ⊆ S)
    (hcontact : ∀ z ∈ Θ.carrierᶜ ∩ pastWindow (n := n) R₀ N,
      z ∈ interior {y | y ∈ S ∧ U y = h})
    (hseq : ∃ (z : ℕ → pastPart Θ) (hz : Tendsto (fun k => (z k).val) atTop (𝓝 0)),
      (∀ k, (z k).val ∈ S ∧ U (z k).val < h/2) ∧
        Filter.limsup (fun k => (U (z k).val : EReal)) atTop ≤ (↑(h/2) : EReal)) :
    ¬ _root_.PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0,hzero⟩ := by
  let O : Set (Space n × ℝ) := euclideanBall (R₀ / 2) ×ˢ Ioi (-2 * intrinsicTime N)
  have hO : IsOpen O := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioi
  have h0O : (0 : Space n × ℝ) ∈ O := by
    refine ⟨?_, ?_⟩
    · change spatialLength (0 : Space n) < R₀ / 2
      simpa [Analysis.spatialLength_eq_norm] using half_pos hR₀
    · change -2 * intrinsicTime N < 0
      have htime : 0 < intrinsicTime N := by unfold intrinsicTime; positivity
      exact mul_neg_of_neg_of_pos (by norm_num) htime
  have hpast : IsOpen (pastPart Θ) :=
    Θ.isOpen.inter (isOpen_lt continuous_snd continuous_const)
  have hbound : BddAbove (U '' pastPart Θ) := by
    refine ⟨h, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hUb y (hfit hy)).2
  refine irregular_from_past_majorant hn p hp ν Λ ν₁ A Θ hzero U
    (hUs.restrict hpast hfit) (fun y hy => (hUb y (hfit hy)).1) hbound h hh O hO h0O ?_ ?_
  · intro ζ hζO hζt
    have hζout : ζ.val ∈ Θ.carrierᶜ := fun hζΘ =>
      ζ.property.2 (mem_interior_iff_mem_nhds.mpr (Θ.isOpen.mem_nhds hζΘ))
    have hnear := hcontact ζ.val ⟨hζout, hζO.1, hζO.2, hζt⟩
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hnear)] with y hy
    have hyh : U y = h := (interior_subset (s := {x | x ∈ S ∧ U x = h}) hy).2
    exact EReal.coe_le_coe_iff.mpr hyh.ge
  · obtain ⟨z, hz, _, hlim⟩ := hseq
    exact ⟨z, hz, hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (half_lt_self hh))⟩

end PParabolic.Coefficient.Internal

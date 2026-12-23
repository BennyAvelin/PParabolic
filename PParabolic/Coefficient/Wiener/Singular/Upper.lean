/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Singular.Definitions
import PParabolic.Coefficient.Wiener.Singular.Iteration
import PParabolic.Coefficient.Wiener.Singular.Scales
import PParabolic.Coefficient.Penalty.Approximation
import PParabolic.Coefficient.WholeSpace.Geometry
import PParabolic.Coefficient.WholeSpace.Restoration
import PParabolic.Coefficient.Wiener.Singular.Obstacles

/-! The large-sum case, finite increment choice, and bounds for the penalty approximants and
continuous obstacle potential of the singular cumulative upper estimate (`thm:upper-main`). -/

public section

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The height bounds every centered-ball reduction in the compact exhaustion. -/
private theorem whole_space_compact_balayage_le_height (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (b : ℝ) (hb : b < 0) (K : Set (Space n × ℝ)) (hE : IsCompact K)
    (hEb : K ⊆ {z : Space n × ℝ | b < z.2}) (a : ℝ) (ha : 0 < a) :
    Internal.wholeSpaceCompactBalayage p A b K hE hEb a ha ⟨0, hb⟩ ≤ (a : EReal) := by
  let ψ := K.indicator (fun _ => a)
  have hsupport : tsupport ψ = K := by
    refine le_antisymm (closure_minimal Set.support_indicator_subset hE.isClosed) ?_
    intro z hz
    exact subset_closure (Function.mem_support.mpr (by
      simpa only [ψ, indicator_of_mem hz] using ha.ne'))
  obtain ⟨M, hM⟩ := (hE.image continuous_snd).bddAbove
  let T := max M b + 1
  have hMT : M < T := (le_max_left M b).trans_lt (lt_add_one _)
  have hbT : b < T := (le_max_right M b).trans_lt (lt_add_one _)
  unfold Internal.wholeSpaceCompactBalayage Internal.wholeSpaceBalayage
  refine iSup_le fun R => ?_
  let D : ReferenceDomain n := ReferenceDomain.ofBall R.val.val R.val.property
  have hKR : K ⊆ continuation D b := hsupport ▸ R.property.1
  let d : CapacityDatum n :=
    ⟨⟨D, b, T, hbT⟩, a, K, ha, hE, fun z hz =>
      ⟨(hKR hz).1, (hKR hz).2, (hM ⟨z, hz, rfl⟩).trans_lt hMT⟩⟩
  have hz := (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
    ⟨0, R.property.2⟩
  change Internal.continuationReduction p A d ⟨0, R.property.2⟩ ≤ (a : EReal)
  exact hz.1.ge.trans (EReal.coe_le_coe_iff.mpr hz.2.2)

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, the obstacle height bounds both
structural potential evaluations in the large-sum case on the stated compact tails and reference
cylinders. -/
theorem singular_large_sum_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (ε : ℝ) (hε : 0 < ε)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : N ≤ m)
    (hlarge : ε * a / 2 ≤ ∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) :
    (∀ (b : ℝ) (hb : b < 0)
      (hE : IsCompact (Internal.finiteComplementTail Θ.carrier R₀ N m))
      (hEb : Internal.finiteComplementTail Θ.carrier R₀ N m ⊆ {z : Space n × ℝ | b < z.2}),
      Internal.wholeSpaceCompactBalayage p A b (Internal.finiteComplementTail Θ.carrier R₀ N m)
        hE hEb a ha ⟨0, hb⟩ ≤ (a : EReal)) ∧
    a ≤ (2 / ε) * (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) ∧
    ∀ (dQ : CapacityDatum n)
      (hKQ : dQ.compactSet = Internal.finiteComplementTail Θ.carrier R₀ N m)
      (haQ : dQ.height = a) (hzQ : (0 : Space n × ℝ) ∈ cylinder dQ.toReferenceCylinder),
      compactPotential hn p hp ν Λ ν₁ A dQ (dQ.toReferenceCylinder.rayInclusion ⟨0, hzQ⟩) ≤ a := by
  have hpotential (d : CapacityDatum n) (z : continuation d.domain d.bottom) :=
    (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl z
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hE hEb
    exact whole_space_compact_balayage_le_height hn p hp ν Λ ν₁ A b hb _ hE hEb a ha
  · rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_comm a ε, mul_comm (2 : ℝ)]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hlarge
  · intro dQ _ haQ hzQ
    exact (hpotential dQ (dQ.toReferenceCylinder.rayInclusion ⟨0, hzQ⟩)).2.2.trans_eq haQ

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, choose strict nonnegative increments
above the finite structural Wiener terms, zero outside the finite interval, with sum at most the
original sum plus the available slack. -/
theorem singular_finite_increment_choice (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (ε : ℝ) (hε : 0 < ε)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : N ≤ m)
    (hsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) < ε * a / 2)
    (ξ : ℝ) (hξ : 0 < ξ)
    (hξsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) + ξ < ε * a) :
    ∃ d : ℕ → ℝ,
      (∀ i < m + 1 - N, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨N + i, by omega⟩ < d i) ∧
      (∀ i, m + 1 - N ≤ i → d i = 0) ∧
      0 < (∑ i ∈ Finset.range (m + 1 - N), d i) ∧
      (∑ i ∈ Finset.range (m + 1 - N), d i) ≤ (∑ j ∈ (Finset.Icc N m).attach,
        intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) + ξ ∧
      (∑ j ∈ (Finset.Icc N m).attach,
        intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) + ξ < ε * a := by
  let k := m + 1 - N
  have hk : 0 < k := by dsimp [k]; omega
  let ω (i : ℕ) := intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
    ⟨N + i, Nat.add_pos_left hN i⟩
  have hω (i : ℕ) : 0 ≤ ω i := by
    unfold ω intrinsicWienerTerm
    apply le_csSup
    · refine ⟨a, ?_⟩
      rintro q (⟨_, hqa, _⟩ | hq)
      · exact hqa
      · exact (Set.mem_singleton_iff.mp hq).le.trans ha.le
    · exact Or.inr (Set.mem_singleton 0)
  have hreindex : (∑ i ∈ Finset.range k, ω i) = ∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩ := by
    refine Finset.sum_bij (fun i hi => ⟨N + i, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩)
      (fun _ _ => Finset.mem_attach _ _) ?_ ?_ (fun _ _ => rfl)
    · have := Finset.mem_range.mp hi
      dsimp [k] at this
      omega
    · intro i _ j _ hij
      exact Nat.add_left_cancel (congrArg Subtype.val hij)
    · intro j _
      obtain ⟨hjN, hjm⟩ := Finset.mem_Icc.mp j.property
      refine ⟨j.val - N, Finset.mem_range.mpr ?_, Subtype.ext (Nat.add_sub_of_le hjN)⟩
      dsimp [k]
      omega
  have hkReal : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let δ := ξ / (k : ℝ)
  have hδ : 0 < δ := div_pos hξ hkReal
  let d (i : ℕ) := if i < k then ω i + δ else 0
  have hsum : (∑ i ∈ Finset.range k, d i) = (∑ i ∈ Finset.range k, ω i) + ξ := by
    calc
      (∑ i ∈ Finset.range k, d i) = ∑ i ∈ Finset.range k, (ω i + δ) :=
        Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
      _ = (∑ i ∈ Finset.range k, ω i) + ξ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_comm (k : ℝ) δ, div_mul_cancel₀ ξ hkReal.ne']
  refine ⟨d, ?_, ?_, ?_, ?_, hξsmall⟩
  · intro i hi
    change ω i < d i
    have hd : d i = ω i + δ := if_pos hi
    rw [hd]
    exact lt_add_of_pos_right _ hδ
  · intro i hi
    exact if_neg (not_lt_of_ge hi)
  · rw [hsum]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hω i) hξ
  · exact (hsum.trans (congrArg (· + ξ) hreindex)).le

open MeasureTheory FunctionSpaces FunctionSpaces.Evolution
open Equation.LocalEnergy.Weak (HasEnergyOn)
open Capacity.Necessity (dyadicTime regularizationAlpha regularizationGamma)
open Capacity.Internal.Necessity (regularizedWiderRadius regularizedIntrinsicQ)
open Boundary.Necessity (iterationTime)
open Boundary.Internal.Necessity (iteration_time_identities)

set_option linter.unusedVariables false in
/-- Uniform bound at the origin for the finite singular penalty approximants. -/
theorem singular_approximant_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1) :
    ∃ (C C' : ℝ), 0 < C ∧ 0 < C' ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m)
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
    (J : Finset ℕ) (hJ : (J : Set ℕ) ⊆ I) (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ)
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
            (P.interior t : Space n → ℝ)))),
    let b := regularizedTail p N K d;
    u 0 ≤ C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) ∧
      ((∀ i ∉ J, d i = 0) →
        C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ))) ≤ C' * ∑ i ∈ J, d i) := by
  obtain ⟨C₀, _, hbudget⟩ := singular_local_budget hn p hp hp₂ ν Λ ν₁ L Cstar hL hC
  obtain ⟨C, hCpos, hlevels⟩ := nested_final_time_iteration hn p hp hp₂ ν Λ ν₁ C₀
  let α := regularizationAlpha p.val
  have hα : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁ : α < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hp₂)))
  let B := K * ((1 + α) / (1 - α))
  have hB : 0 < B :=
    mul_pos hK (div_pos (add_pos one_pos hα) (sub_pos.mpr hα₁))
  refine ⟨C, C * B, hCpos, mul_pos hCpos hB, ?_⟩
  intro A _ Θ hzero a ha R₀ hR₀ N hN I hI d hd hds hdpos habove hpad hsum
    inner outer ψ hfamily Q hQ J hJ k hk u f G hpen b
  obtain ⟨hratios, ⟨hbs, hbsum⟩, _⟩ :=
    regularize_sequence hn p hp hp₂ N K hK d hd hds hdpos
  obtain ⟨_, _, hiterate⟩ := hlevels N b (fun j hj => (hratios j hj).1)
    hbs (fun j hj => (hratios j hj).2)
  have hmass := hbudget A Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall
    d hd hds hdpos habove hpad hsum inner outer ψ hfamily Q hQ J hJ k hk u f G hpen
  obtain ⟨τ, O, hτ, hO, hOzero, hOfit, hdata⟩ :=
    singular_initial_terminal_data hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC
      Θ hzero a ha R₀ hR₀ N hN I hI K hK hKlarge ε hε hsmall
      d hd hds hdpos habove hpad hsum inner outer ψ hfamily Q hQ J hJ
  obtain ⟨_, ⟨hfirstMem, P, hP, hPzero⟩, hfend, _⟩ := hdata k hk u f G hpen
  have hclock : dyadicTime (N : ℤ) = intrinsicTime N := by
    simp only [dyadicTime, intrinsicTime, Int.cast_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, inv_pow]
  have hfirst : iterationTime ((N : ℤ) - 2) = -8 * intrinsicTime N := by
    have hbase := (iteration_time_identities (N : ℤ)).2.2.2
    have hprev := (iteration_time_identities ((N : ℤ) - 1)).1
    rw [show (N : ℤ) - 2 = (N : ℤ) - 1 - 1 by omega, hprev, ← hbase, hclock]
    ring
  have ht (j : ℤ) (hj : (N : ℤ) - 2 ≤ j) : iterationTime j ∈ Icc Q.bottom Q.top := by
    have hdyadic : dyadicTime j ≤ dyadicTime ((N : ℤ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hj))
    have htmono : iterationTime ((N : ℤ) - 2) ≤ iterationTime j := by
      unfold iterationTime
      exact mul_le_mul_of_nonpos_left hdyadic (by norm_num)
    have htneg : iterationTime j ≤ 0 := by
      unfold iterationTime dyadicTime
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    exact ⟨hfirstMem.1.trans (hfirst ▸ htmono), htneg.trans hQ.1.2.2.le⟩
  have hstart : P ⟨iterationTime ((N : ℤ) - 2), ht _ le_rfl⟩ = 0 := by
    simpa only [hfirst] using hPzero
  have hmem : ∀ᵐ z ∂volume.restrict (cylinder Q), z ∈ cylinder Q :=
    ae_restrict_mem (isOpen_cylinder Q).measurableSet
  have hub := hmem.mono fun z hz => (hpen.2.2.2.1 z hz).1
  have hf := hmem.mono fun z hz => (hpen.2.2.2.1 z hz).2.2.1
  have hOsub := hOfit.trans inter_subset_left
  refine ⟨?_, ?_⟩
  · exact (hiterate A Q.domain.carrier Q.domain.isOpen Q.bottom Q.top hQ.2.2.2
      u f G a hpen.2.1 hpen.2.2.1 hub hf P hP ht hstart hmass).2
      ⟨⟨τ, hτ, hfend⟩, ⟨O, hO, hOzero, hOsub, hpen.1.mono hOsub⟩⟩
  · intro hzeroJ
    have hdJ : (∑' i, d i) = ∑ i ∈ J, d i := tsum_eq_sum hzeroJ
    calc
      C * (∑' j : ℕ, b ((N : ℤ) - 1 + (j : ℤ))) ≤ C * (B * ∑' i, d i) :=
        mul_le_mul_of_nonneg_left hbsum hCpos.le
      _ = (C * B) * ∑ i ∈ J, d i := by rw [hdJ, ← mul_assoc C B]

set_option linter.unusedVariables false in
/-- The uniform singular approximant estimate passes to the finite obstacle balayage. -/
theorem singular_continuous_obstacle_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmall : regularizationGamma p.val * K * ε < 1) :
    ∃ (C C' : ℝ), 0 < C ∧ 0 < C' ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m)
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
    (ψmax : ObstacleDatum Q.domain Q.bottom) (hψmax : ψmax.function = finiteObstacle J ψ)
    (h0 : (0 : Space n × ℝ) ∈ continuation Q.domain Q.bottom),
    let b := regularizedTail p N K d;
    (balayage p A Q.domain Q.bottom ψmax ⟨0,h0⟩) ≤
      (↑(C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ)))) : EReal) ∧
    ((∀ i ∉ J, d i = 0) →
      (↑(C * (∑' k : ℕ, b ((N : ℤ) - 1 + (k : ℤ)))) : EReal) ≤
        (↑(C' * ∑ i ∈ J, d i) : EReal)) ∧
    (∀ i ∈ J, (fun j : ℕ => Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
      Icc (-4*intrinsicTime j) (-2*intrinsicTime j))) (N+i) ⊆
        interior {z : Space n × ℝ | ∃ hz : z ∈ continuation Q.domain Q.bottom,
          balayage p A Q.domain Q.bottom ψmax ⟨z,hz⟩ = (a : EReal)}) := by
  obtain ⟨C, C', hCpos, hC'pos, hbound⟩ :=
    singular_approximant_bound hn p hp hp₂ ν Λ ν₁ L Cstar hL hC K hK hKlarge ε hε hsmall
  refine ⟨C, C', hCpos, hC'pos, ?_⟩
  intro A _ Θ hzero a ha R₀ hR₀ N hN I hI d hd hds hdpos habove hpad hsum
    inner outer ψ hfamily Q hQ J hJ ψmax hψmax h0 b
  have hψi (i : ℕ) (hi : i ∈ J) :
      Continuous (ψ i) ∧ (∀ z, ψ i z ≤ a) ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsmooth, hheight, _, hsupport⟩ :=
      hfamily i (hJ hi)
    exact ⟨hsmooth.continuous, fun z => (hheight z).2, hsupport⟩
  obtain ⟨hc, hheight, hsupport⟩ := Internal.finiteObstacle_properties J ψ a ha.le
    (fun i hi => (hψi i hi).1) (fun i hi => (hψi i hi).2.1)
  have hcmax : Continuous ψmax.function := hψmax ▸ hc
  have hmaxa (z : Space n × ℝ) : ψmax.function z ≤ a := by
    rw [hψmax]
    exact (hheight z).2
  have hfit (i : ℕ) (hi : i ∈ J) : tsupport (ψ i) ⊆ cylinder Q :=
    (hψi i hi).2.2.trans ((union_subset_union
      ((inner i).subset.trans subset_closure) Subset.rfl).trans (hQ.2.2.1 i (hJ hi)))
  have hmaxQ : tsupport ψmax.function ⊆ cylinder Q := by
    rw [hψmax]
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hsupport hz)
    exact hfit i hi hzi
  have hQray : cylinder Q ⊆ continuation Q.domain Q.bottom :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  obtain ⟨u, G, hu, horder, hclosed, v, _, hv, _, hlim, _⟩ :=
    Internal.penaltyApproximation hn p hp ν Λ ν₁ A Q a ha.le ψmax hcmax hmaxa hmaxQ
  have hvalues (k : Internal.PositiveIndex) (z : Space n × ℝ)
      (hz : z ∈ continuation Q.domain Q.bottom) : u k z ∈ Icc 0 a := by
    obtain ⟨h0k, hstep, hnext⟩ := horder k z hz
    exact ⟨h0k, hstep.trans hnext⟩
  -- Restrict the same convergent penalty rays to the horizon of the approximant bound.
  have hestimate (k : Internal.PositiveIndex) :
      u k 0 ≤ C * (∑' j : ℕ, b ((N : ℤ) - 1 + (j : ℤ))) ∧
      ((∀ i ∉ J, d i = 0) →
        C * (∑' j : ℕ, b ((N : ℤ) - 1 + (j : ℤ))) ≤ C' * ∑ i ∈ J, d i) := by
    let f := Internal.penaltySource k ψmax.function (u k)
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
      have hzu := hvalues k z (hQray hz)
      refine ⟨hzu, ?_, ?_⟩
      · simp only [f, Internal.penaltySource, hψmax]
      · refine ⟨mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _), ?_⟩
        exact mul_le_mul_of_nonneg_left
          (max_le ((sub_le_self _ hzu.1).trans (hmaxa z)) ha.le) (Nat.cast_nonneg k.val)
    exact hbound A Θ hzero a ha R₀ hR₀ N hN I hI d hd hds hdpos habove hpad hsum
      inner outer ψ hfamily Q hQ J hJ k.val k.property (u k) f (G k)
      ⟨hcont, hweak, henergy, hf, hlateral, htrace⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hv ⟨0, h0⟩]
    exact EReal.coe_le_coe_iff.mpr
      (le_of_tendsto_of_tendsto' (hlim.tendsto_at h0) tendsto_const_nhds fun k => (hestimate k).1)
  · intro hzeroJ
    exact EReal.coe_le_coe_iff.mpr ((hestimate ⟨1, Nat.one_pos⟩).2 hzeroJ)
  · intro i hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnear, _⟩ := hfamily i (hJ hi)
    refine hnear.trans (interior_mono ?_)
    intro z hz
    have hzi : ψ i z = a := hz
    have hzfit : z ∈ continuation Q.domain Q.bottom :=
      hQray (hfit i hi (subset_tsupport _ (show ψ i z ≠ 0 from hzi.symm ▸ ha.ne')))
    have hmax : ψmax.function z = a := by
      refine le_antisymm (hmaxa z) ?_
      rw [← hzi, hψmax]
      apply le_csSup
      · refine ⟨a, ?_⟩
        rintro t (⟨j, hj, rfl⟩ | ht)
        · exact (hψi j hj).2.1 z
        · exact (mem_singleton_iff.mp ht).trans_le ha.le
      · exact Or.inl ⟨i, hi, rfl⟩
    refine ⟨hzfit, le_antisymm ?_ ?_⟩
    · rw [← hv ⟨z, hzfit⟩]
      exact EReal.coe_le_coe_iff.mpr
        (le_of_tendsto_of_tendsto' (hlim.tendsto_at hzfit) tendsto_const_nhds
          fun k => (hvalues k z hzfit).2)
    · simpa only [hmax] using le_balayage_of_continuousOn p A ψmax hcmax.continuousOn ⟨z, hzfit⟩

set_option linter.unusedVariables false in
/-- Transfer the finite cutoff estimate to the compact potential in any reference
containing the closure of the construction cylinder. -/
theorem singular_compact_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmallBudget : regularizationGamma p.val * K * ε < 1) :
    ∃ Cupper > (0 : ℝ), ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : N ≤ m)
    (hsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) < ε*a/2)
    (ξ : ℝ) (hξ : 0 < ξ)
    (hξsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩)+ξ < ε*a),
    ∃ Qstar : ReferenceCylinder n, ∀ (dQ : CapacityDatum n)
    (hKQ : dQ.compactSet = (Internal.finiteComplementTail Θ.carrier R₀ N m))
    (haQ : dQ.height = a) (hzQ : (0 : Space n × ℝ) ∈ cylinder dQ.toReferenceCylinder)
    (hQstar : closure (cylinder Qstar) ⊆ cylinder dQ.toReferenceCylinder),
    (compactPotential hn p hp ν Λ ν₁ A dQ (dQ.toReferenceCylinder.rayInclusion ⟨0,hzQ⟩)) ≤
      Cupper * ((∑ j ∈ (Finset.Icc N m).attach,
        intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩)+ξ) := by
  obtain ⟨C, C', _, hC'pos, hbound⟩ :=
    singular_continuous_obstacle_bound hn p hp hp₂ ν Λ ν₁ L Cstar hL hC K hK
      hKlarge ε hε hsmallBudget
  refine ⟨C', hC'pos, ?_⟩
  intro A _ Θ hzero a ha R₀ hR₀ N hN m hm hsmall ξ hξ hξsmall
  obtain ⟨d, hstrict, hzero_d, hpos, hbudget, _⟩ :=
    singular_finite_increment_choice hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC ε hε
      Θ hzero a ha R₀ hR₀ N hN m hm hsmall ξ hξ hξsmall
  let I := Iic (m - N)
  let J := Finset.range (m + 1 - N)
  have hI : I = univ ∨ ∃ l : ℕ, I = Iic l := Or.inr ⟨m - N, rfl⟩
  have hIJ (i : ℕ) : i ∈ I ↔ i ∈ J := by
    change i ≤ m - N ↔ i ∈ Finset.range (m + 1 - N)
    rw [Finset.mem_range]
    omega
  have hpadJ (i : ℕ) (hi : i ∉ J) : d i = 0 :=
    hzero_d i (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h))
  have hpad (i : ℕ) (hi : i ∉ I) : d i = 0 := hpadJ i (fun hj => hi ((hIJ i).mpr hj))
  have habove (i : ℕ) (hi : i ∈ I) :
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨N + i, by omega⟩ < d i := hstrict i (Finset.mem_range.mp ((hIJ i).mp hi))
  have hd (i : ℕ) : 0 ≤ d i := by
    by_cases hi : i ∈ I
    · refine le_trans ?_ (habove i hi).le
      unfold intrinsicWienerTerm
      apply le_csSup
      · refine ⟨a, ?_⟩
        rintro q (⟨_, hqa, _⟩ | hq)
        · exact hqa
        · exact (mem_singleton_iff.mp hq).le.trans ha.le
      · exact Or.inr (mem_singleton 0)
    · rw [hpad i hi]
  have hds : Summable d := summable_of_ne_finset_zero hpadJ
  have htsum : (∑' i, d i) = ∑ i ∈ J, d i := tsum_eq_sum hpadJ
  have hdpos : 0 < ∑' i, d i := htsum.symm ▸ hpos
  have hsum : (∑' i, d i) ≤ ε*a := by
    rw [htsum]
    exact hbudget.trans hξsmall.le
  obtain ⟨inner, outer, ψ, hfamily, hspace, _⟩ :=
    singular_fixed_neighborhoods hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀
      hR₀ N hN I hI K hK hKlarge ε hε hsmallBudget d hd hds hdpos habove hpad hsum
  obtain ⟨Qstar, hstar0, hstarb, hstarfit, hstarslab⟩ :=
    singular_reference_fit hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀ hR₀
      N hN I hI K hK hKlarge ε hε hsmallBudget d hd hds hdpos habove hpad hsum
      inner outer ψ hfamily hspace
  have hψi (i : ℕ) (hi : i ∈ J) :
      Continuous (ψ i) ∧ (∀ z, ψ i z ≤ a) ∧
        tsupport (ψ i) ⊆ (inner i).compactSet ∪ outer i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsmooth, hheight, _, hsupport⟩ :=
      hfamily i ((hIJ i).mpr hi)
    exact ⟨hsmooth.continuous, fun z => (hheight z).2, hsupport⟩
  obtain ⟨_, hheight, hsupport⟩ := Internal.finiteObstacle_properties J ψ a ha.le
    (fun i hi => (hψi i hi).1) (fun i hi => (hψi i hi).2.1)
  have hsupportStar : tsupport (finiteObstacle J ψ) ⊆ cylinder Qstar := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hsupport hz)
    exact hstarfit i ((hIJ i).mpr hi) ((union_subset_union
      ((inner i).subset.trans subset_closure) Subset.rfl) ((hψi i hi).2.2 hzi))
  have hstarClosure :
      closure (cylinder Qstar) =
        closure Qstar.domain.carrier ×ˢ Icc Qstar.bottom Qstar.top := by
    change closure (Qstar.domain.carrier ×ˢ Ioo Qstar.bottom Qstar.top) = _
    rw [closure_prod_eq, closure_Ioo Qstar.bottom_lt_top.ne]
  have hcompactStar : IsCompact (closure (cylinder Qstar)) := by
    rw [hstarClosure]
    exact Qstar.domain.isBounded.isCompact_closure.prod isCompact_Icc
  refine ⟨Qstar, ?_⟩
  intro dQ hKQ haQ hzQ hQstar
  let Q := dQ.toReferenceCylinder
  have hfit : cylinder Qstar ⊆ cylinder Q := subset_closure.trans hQstar
  have hbottom : Q.bottom < -10 * intrinsicTime N := by
    have hz : ((0 : Space n), Qstar.bottom) ∈ closure (cylinder Qstar) := by
      rw [hstarClosure]
      exact ⟨subset_closure hstar0.1, le_rfl, Qstar.bottom_lt_top.le⟩
    exact (hQstar hz).2.1.trans hstarb
  let ψmax : ObstacleDatum Q.domain Q.bottom :=
    ⟨finiteObstacle J ψ, fun z => (hheight z).1,
      ⟨a, by rintro _ ⟨z, rfl⟩; exact (hheight z).2⟩,
      hcompactStar.of_isClosed_subset isClosed_closure (hsupportStar.trans subset_closure),
      hsupportStar.trans (hfit.trans (cylinder_subset_continuation Q))⟩
  let z0 := Q.rayInclusion ⟨0, hzQ⟩
  obtain ⟨hvalue, hfinite, _⟩ :=
    hbound A Θ hzero a ha R₀ hR₀ N hN I hI d hd hds hdpos habove hpad hsum
      inner outer ψ hfamily Q
      ⟨hzQ, hbottom, fun i hi => (hstarfit i hi).trans hfit,
        fun j hj => (hstarslab j hj).trans hfit⟩
      J (fun i hi => (hIJ i).mpr hi) ψmax rfl z0.property
  have hmono : Internal.continuationReduction p A dQ z0 ≤
      balayage p A Q.domain Q.bottom ψmax z0 := by
    apply balayage_mono
    intro z _
    change dQ.compactSet.indicator (fun _ => dQ.height) z ≤ finiteObstacle J ψ z
    by_cases hz : z ∈ dQ.compactSet
    · rw [indicator_of_mem hz, haQ]
      rw [hKQ, Internal.finiteComplementTail] at hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      let i := j.val - N
      have hindex : N + i = j.val := Nat.add_sub_of_le j.property.2.1
      have hi : i ∈ I := Nat.sub_le_sub_right j.property.2.2 N
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hplateau, _⟩ := hfamily i hi
      have hpiece : z ∈ Θ.carrierᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4*intrinsicTime (N+i)) (-2*intrinsicTime (N+i))) := by
        rw [hindex]
        exact hj
      have hmem : z ∈ {y : Space n × ℝ | ψ i y = a} := interior_subset (hplateau hpiece)
      have heq : ψ i z = a := hmem
      rw [← heq]
      apply le_csSup
      · refine ⟨a, ?_⟩
        rintro t (⟨l, hl, rfl⟩ | ht)
        · exact (hψi l hl).2.1 z
        · exact (mem_singleton_iff.mp ht).trans_le ha.le
      · exact Or.inl ⟨i, (hIJ i).mp hi, rfl⟩
    · rw [indicator_of_notMem hz]
      exact (hheight z).1
  apply EReal.coe_le_coe_iff.mp
  rw [((compactPotential_characterization hn p hp ν Λ ν₁ A dQ _).mpr rfl z0).1]
  exact hmono.trans (hvalue.trans ((hfinite hpadJ).trans
    (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hbudget hC'pos.le))))

set_option linter.unusedVariables false in
/-- Exhaust the compact estimate at fixed slack and at each admissible bottom. -/
theorem singular_whole_space_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmallBudget : regularizationGamma p.val * K * ε < 1) :
    ∃ Cupper > (0 : ℝ), ∀ (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : N ≤ m)
    (hsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) < ε*a/2)
    (ξ : ℝ) (hξ : 0 < ξ)
    (hξsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩)+ξ < ε*a),
    (∀ (b : ℝ) (hb : b < 0)
      (hE : IsCompact (Internal.finiteComplementTail Θ.carrier R₀ N m))
      (hEb : (Internal.finiteComplementTail Θ.carrier R₀ N m) ⊆ {z : Space n × ℝ | b < z.2}),
      Internal.wholeSpaceCompactBalayage p A b (Internal.finiteComplementTail Θ.carrier R₀ N m)
        hE hEb a ha ⟨0,hb⟩ ≤ (↑(Cupper * ((∑ j ∈ (Finset.Icc N m).attach,
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
            ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩)+ξ)) : EReal)) := by
  -- The monotonicity parameter is a function on an empty domain in the singular range.
  obtain ⟨Cupper, hCupper, hbound⟩ :=
    singular_compact_bound hn p hp hp₂ ν Λ (fun _ => 0) L Cstar hL hC K hK
      hKlarge ε hε hsmallBudget
  refine ⟨Cupper, hCupper, ?_⟩
  intro ν₁ A _ Θ hzero a ha R₀ hR₀ N hN m hm hsmall ξ hξ hξsmall
  have hν₁ : ν₁ = fun _ => 0 := funext fun h => ((not_lt_of_ge hp₂.le) h).elim
  subst ν₁
  obtain ⟨Qstar, hcompactBound⟩ :=
    hbound A Θ hzero a ha R₀ hR₀ N hN m hm hsmall ξ hξ hξsmall
  intro b hb hE hEb
  let E := Internal.finiteComplementTail Θ.carrier R₀ N m
  let ψ := E.indicator (fun _ => a)
  have hsupport : tsupport ψ = E := by
    refine le_antisymm (closure_minimal Set.support_indicator_subset hE.isClosed) ?_
    intro z hz
    exact subset_closure (Function.mem_support.mpr (by
      simpa only [ψ, indicator_of_mem hz] using ha.ne'))
  obtain ⟨S, hS⟩ := Qstar.domain.isBounded.isCompact_closure.bddAbove_image
    Analysis.continuous_spatialLength.continuousOn
  obtain ⟨H, hH⟩ := (hE.image continuous_snd).bddAbove
  let T := max (max H 0) Qstar.top + 1
  have hT : max (max H 0) Qstar.top < T := lt_add_one _
  have hHT : H < T := ((le_max_left H 0).trans (le_max_left _ _)).trans_lt hT
  have h0T : 0 < T := ((le_max_right H 0).trans (le_max_left _ _)).trans_lt hT
  have hstarT : Qstar.top < T := (le_max_right _ _).trans_lt hT
  -- Each ball at bottom b embeds into an auxiliary reference containing the construction.
  let b' := min b Qstar.bottom - 1
  have hb' : b' < min b Qstar.bottom := sub_lt_self _ zero_lt_one
  have hb'b : b' < b := hb'.trans_le (min_le_left _ _)
  have hb'star : b' < Qstar.bottom := hb'.trans_le (min_le_right _ _)
  unfold Internal.wholeSpaceCompactBalayage Internal.wholeSpaceBalayage
  refine iSup_le fun R => ?_
  let D := ReferenceDomain.ofBall (n := n) R.val.val R.val.property
  have hER : E ⊆ continuation D b := hsupport ▸ R.property.1
  let d : CapacityDatum n :=
    ⟨⟨D, b, T, hb.trans h0T⟩, a, E, ha, hE, fun z hz =>
      ⟨(hER hz).1, hEb hz, (hH ⟨z, hz, rfl⟩).trans_lt hHT⟩⟩
  let r := max R.val.val S + 1
  have hr : max R.val.val S < r := lt_add_one _
  have hRr : R.val.val < r := (le_max_left _ _).trans_lt hr
  have hSr : S < r := (le_max_right _ _).trans_lt hr
  let D' := ReferenceDomain.ofBall (n := n) r (R.val.property.trans hRr)
  have hsub : continuation D b ⊆ continuation D' b' :=
    fun _ hz => ⟨hz.1.trans hRr, hb'b.trans hz.2⟩
  let d' : CapacityDatum n :=
    ⟨⟨D', b', T, hb'b.trans (hb.trans h0T)⟩, a, E, ha, hE, fun z hz =>
      ⟨(hsub (hER hz)).1, (hsub (hER hz)).2, (hH ⟨z, hz, rfl⟩).trans_lt hHT⟩⟩
  have hfit : closure (cylinder Qstar) ⊆ cylinder d'.toReferenceCylinder := by
    change closure (Qstar.domain.carrier ×ˢ Ioo Qstar.bottom Qstar.top) ⊆ _
    rw [closure_prod_eq, closure_Ioo Qstar.bottom_lt_top.ne]
    intro z hz
    exact ⟨(hS ⟨z.1, hz.1, rfl⟩).trans_lt hSr,
      hb'star.trans_le hz.2.1, hz.2.2.trans_lt hstarT⟩
  have hz' : (0 : Space n × ℝ) ∈ cylinder d'.toReferenceCylinder :=
    ⟨(hsub R.property.2).1, (hsub R.property.2).2, h0T⟩
  have hcompare : Internal.continuationReduction p A d ⟨0, R.property.2⟩ ≤
      Internal.continuationReduction p A d' (d'.toReferenceCylinder.rayInclusion ⟨0,hz'⟩) :=
    Internal.compactBalayageMonoReference hn p hp ν Λ (fun _ => 0) A d
      (continuation D' b') (isOpen_continuation D' b') hsub ⟨0, R.property.2⟩
  have hvalue :=
    (compactPotential_characterization hn p hp ν Λ (fun _ => 0) A d' _).mpr rfl
      (d'.toReferenceCylinder.rayInclusion ⟨0,hz'⟩)
  change Internal.continuationReduction p A d ⟨0, R.property.2⟩ ≤ _
  exact hcompare.trans (hvalue.1.ge.trans
    (EReal.coe_le_coe_iff.mpr (hcompactBound d' rfl rfl hz' hfit)))

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- Domain monotonicity transfers the whole-space singular upper bound to the finite
reference. -/
theorem _root_.PParabolic.Coefficient.Internal.upperMainSingularReferenceEnlargement
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hp₂ : p.val < 2)
    (d : PParabolic.Coefficient.CapacityDatum n) (hzero : 0 ∈ cylinder d.toReferenceCylinder)
    (b : ℝ) (hb : b ≤ d.bottom) (hb0 : b < 0) (Wsum ξ C : ℝ) (hξ : 0 < ξ) (hC : 0 < C)
    (hK : d.compactSet ⊆ {z | b < z.2})
    (hW : wholeSpaceCompactBalayage p A b d.compactSet d.isCompact hK d.height d.height_pos
      ⟨0,hb0⟩ ≤ (C * (Wsum + ξ) : ℝ)) :
    (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
      (d.toReferenceCylinder.rayInclusion ⟨0,hzero⟩) : EReal) ≤
      wholeSpaceCompactBalayage p A b d.compactSet d.isCompact hK d.height d.height_pos ⟨0,hb0⟩ ∧
    (PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
      (d.toReferenceCylinder.rayInclusion ⟨0,hzero⟩) : EReal) ≤ (C * (Wsum + ξ) : ℝ) := by
  obtain ⟨S, hS⟩ := d.domain.isBounded.isCompact_closure.bddAbove_image
    Analysis.continuous_spatialLength.continuousOn
  let R := max S 0 + 1
  have hR : max S 0 < R := lt_add_one _
  let D := ReferenceDomain.ofBall (n := n) R ((le_max_right S 0).trans_lt hR)
  have hsub : continuation d.domain d.bottom ⊆ continuation D b := by
    intro y hy
    exact ⟨(hS ⟨y.1, subset_closure hy.1, rfl⟩).trans_lt ((le_max_left S 0).trans_lt hR),
      hb.trans_lt hy.2⟩
  let z := d.toReferenceCylinder.rayInclusion ⟨0, hzero⟩
  have hcompare : continuationReduction p A d z ≤
      wholeSpaceCompactBalayage p A b d.compactSet d.isCompact hK d.height d.height_pos
        ⟨0, hb0⟩ := by
    unfold wholeSpaceCompactBalayage wholeSpaceBalayage
    exact le_iSup_of_le
      ⟨⟨R, (le_max_right S 0).trans_lt hR⟩,
        (compactObstacle d).support_subset.trans hsub, hsub z.property⟩
      (Internal.compactBalayageMonoReference hn p hp ν Λ ν₁ A d
        (continuation D b) (isOpen_continuation D b) hsub z)
  have hvalue := ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl z).1
  exact ⟨hvalue.le.trans hcompare, hvalue.le.trans (hcompare.trans hW)⟩

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Capacity.Necessity (regularizationAlpha regularizationGamma)

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- Remove the slack from the small-sum estimate in whole space and in every
finite reference containing the compact tail and the origin. -/
theorem singular_exhaustion_bound (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hsmallBudget : regularizationGamma p.val * K * ε < 1) :
    ∃ C > (0 : ℝ), ∀ (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (m : ℕ) (hm : N ≤ m)
    (hsmall : (∑ j ∈ (Finset.Icc N m).attach,
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
        ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩) < ε*a/2),
    (∀ (b : ℝ) (hb : b < 0)
      (hE : IsCompact (Internal.finiteComplementTail Θ.carrier R₀ N m))
      (hEb : (Internal.finiteComplementTail Θ.carrier R₀ N m) ⊆ {z : Space n × ℝ | b < z.2}),
      Internal.wholeSpaceCompactBalayage p A b (Internal.finiteComplementTail Θ.carrier R₀ N m)
        hE hEb a ha ⟨0,hb⟩ ≤ (↑(min a (C*(∑ j ∈ (Finset.Icc N m).attach,
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
            ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩))) : EReal)) ∧
    ∀ (dQ : CapacityDatum n)
      (hKQ : dQ.compactSet = (Internal.finiteComplementTail Θ.carrier R₀ N m))
      (haQ : dQ.height = a) (hzQ : (0 : Space n × ℝ) ∈ cylinder dQ.toReferenceCylinder),
      (compactPotential hn p hp ν Λ ν₁ A dQ (dQ.toReferenceCylinder.rayInclusion ⟨0,hzQ⟩)) ≤
        min a (C*(∑ j ∈ (Finset.Icc N m).attach,
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
            ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩)) := by
  obtain ⟨C, hCpos, hwhole⟩ :=
    singular_whole_space_bound hn p hp hp₂ ν Λ L Cstar hL hC K hK hKlarge ε hε hsmallBudget
  refine ⟨C, hCpos, ?_⟩
  intro ν₁ A _ Θ hzero a ha R₀ hR₀ N hN m hm hsmall
  let E := Internal.finiteComplementTail Θ.carrier R₀ N m
  let W := ∑ j ∈ (Finset.Icc N m).attach,
    intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha
      ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
  change W < ε * a / 2 at hsmall
  have hlimit (v : EReal)
      (hv : ∀ ξ : ℝ, 0 < ξ → W + ξ < ε * a → v ≤ (↑(C * (W + ξ)) : EReal)) :
      v ≤ (↑(C * W) : EReal) := by
    refine EReal.le_of_forall_lt_iff_le.mp fun y hy => ?_
    let ξ := min (ε * a / 2) ((y - C * W) / C)
    have hξ : 0 < ξ :=
      lt_min (half_pos (mul_pos hε ha)) (div_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy)) hCpos)
    have hξle : ξ ≤ ε * a / 2 := min_le_left _ _
    have hξsmall : W + ξ < ε * a := by linarith only [hsmall, hξle]
    have hmul : ξ * C ≤ y - C * W := (le_div_iff₀ hCpos).mp (min_le_right _ _)
    refine (hv ξ hξ hξsmall).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [mul_add, mul_comm C ξ]
    linarith only [hmul]
  refine ⟨?_, ?_⟩
  · intro b hb hE hEb
    change Internal.wholeSpaceCompactBalayage p A b E hE hEb a ha ⟨0,hb⟩ ≤
      (↑(min a (C * W)) : EReal)
    have hheight := whole_space_compact_balayage_le_height hn p hp ν Λ ν₁ A b hb E hE hEb a ha
    have hsum := hlimit _ fun ξ hξ hξsmall =>
      hwhole ν₁ A Θ hzero a ha R₀ hR₀ N hN m hm hsmall ξ hξ hξsmall b hb hE hEb
    have hcoe : Monotone (fun s : ℝ => (s : EReal)) :=
      fun _ _ h => EReal.coe_le_coe_iff.mpr h
    rw [hcoe.map_min]
    exact le_min hheight hsum
  · intro dQ hKQ haQ hzQ
    let z := dQ.toReferenceCylinder.rayInclusion ⟨0,hzQ⟩
    change compactPotential hn p hp ν Λ ν₁ A dQ z ≤ min a (C * W)
    have hb : dQ.bottom < 0 := hzQ.2.1
    have hKb : dQ.compactSet ⊆ {z : Space n × ℝ | dQ.bottom < z.2} :=
      fun _ hz => (dQ.subset hz).2.1
    have hheight := ((compactPotential_characterization hn p hp ν Λ ν₁ A dQ _).mpr rfl z).2.2
    refine le_min (hheight.trans_eq haQ) (EReal.coe_le_coe_iff.mp (hlimit _ ?_))
    intro ξ hξ hξsmall
    have hfixed (F : Set (Space n × ℝ)) (hF : IsCompact F)
        (hFb : F ⊆ {z : Space n × ℝ | dQ.bottom < z.2})
        (s : ℝ) (hs : 0 < s) (hFE : F = E) (hsa : s = a) :
        Internal.wholeSpaceCompactBalayage p A dQ.bottom F hF hFb s hs ⟨0,hb⟩ ≤
          (↑(C * (W + ξ)) : EReal) := by
      subst F
      subst s
      exact hwhole ν₁ A Θ hzero a ha R₀ hR₀ N hN m hm hsmall ξ hξ hξsmall dQ.bottom hb hF hFb
    exact (Internal.upperMainSingularReferenceEnlargement hn p hp ν Λ ν₁ A hp₂ dQ hzQ
      dQ.bottom le_rfl hb W ξ C hξ hCpos hKb
      (hfixed dQ.compactSet dQ.isCompact hKb dQ.height dQ.height_pos hKQ haQ)).2

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open Capacity.Necessity (regularizationAlpha regularizationGamma)

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- The singular cumulative upper estimate in whole space and in every finite
reference cylinder containing the compact tail and the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.upperMainSingularFinalTime
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (ν Λ : ℝ) (w : IntrinsicConstants) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      (∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb a ha ⟨0,hb⟩ ≤ (min a (C * S) : ℝ)) ∧
      ∀ (Q : ReferenceCylinder n) (hK : IsCompact K) (hKQ : K ⊆ cylinder Q)
        (hz : 0 ∈ cylinder Q),
        let d : PParabolic.Coefficient.CapacityDatum n := ⟨Q,a,K,ha,hK,hKQ⟩
        PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
          (Q.rayInclusion ⟨0,hz⟩) ≤ min a (C * S) := by
  let M : ℝ := 2 / (regularizationAlpha p.val * regularizationGamma p.val)
  have hα : 0 < regularizationAlpha p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hγ : 0 < regularizationGamma p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hM : 0 < M := div_pos (by norm_num) (mul_pos hα hγ)
  obtain ⟨ε, hε, hbudget⟩ := Internal.exists_small_budget hn p hp hp₂ M hM le_rfl
  obtain ⟨Csmall, hCsmall, hexhaust⟩ := Internal.singular_exhaustion_bound hn p hp hp₂ ν Λ
    w.L w.Cstar w.four_lt_L w.Cstar_pos M hM le_rfl ε hε hbudget
  let C := max Csmall (2 / ε)
  refine ⟨C, hCsmall.trans_le (le_max_left _ _), ?_⟩
  intro ν₁ A _ Ω hzero a ha R hR N m hN hNm K S
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro j _
    unfold intrinsicWienerTerm
    refine le_csSup ⟨a, ?_⟩ (Or.inr rfl)
    rintro q (⟨_, hqa, _⟩ | hq)
    · exact hqa
    · rw [Set.mem_singleton_iff.mp hq]
      exact ha.le
  by_cases hsmall : S < ε * a / 2
  · obtain ⟨hwhole, hfinite⟩ := hexhaust ν₁ A Ω hzero a ha R hR N hN m hNm hsmall
    have hbound : min a (Csmall * S) ≤ min a (C * S) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
    refine ⟨fun b hb hK hKb => (hwhole b hb hK hKb).trans (EReal.coe_le_coe_iff.mpr hbound), ?_⟩
    intro Q hK hKQ hz d
    exact (hfinite d rfl rfl hz).trans hbound
  · obtain ⟨hwhole, hsum, hfinite⟩ := Internal.singular_large_sum_bound hn p hp hp₂ ν Λ ν₁ A
      w.L w.Cstar w.four_lt_L w.Cstar_pos ε hε Ω hzero a ha R hR N hN m hNm (le_of_not_gt hsmall)
    have haCS : a ≤ C * S := hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)
    refine ⟨?_, ?_⟩
    · simpa only [min_eq_left haCS] using hwhole
    · intro Q hK hKQ hz d
      rw [min_eq_left haCS]
      exact hfinite d rfl rfl hz

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, bound the structural compact-tail
potential at the origin by the minimum of the obstacle height and a constant times the finite
Wiener sum, on the whole-space continuation and every reference cylinder containing the compact
tail and the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.upperMainStructuralSingular
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (ν Λ : ℝ) (w : IntrinsicConstants) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      (∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a) (ha) ⟨0,hb⟩ ≤ (min (a) (C * S) : ℝ)) ∧
      ∀ (Q : ReferenceCylinder n) (hK : IsCompact K) (hKQ : K ⊆ cylinder Q)
        (hz : 0 ∈ cylinder Q),
        let d : PParabolic.Coefficient.CapacityDatum n := ⟨Q,a,K,ha,hK,hKQ⟩
        PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
          (Q.rayInclusion ⟨0,hz⟩) ≤ min a (C * S) :=
  upperMainSingularFinalTime hn p hp hp₂ ν Λ w

set_option linter.unusedVariables false in
/-- The singular cumulative upper bound in whole-space and finite references
(`s:upper-theorem-eq`). -/
theorem _root_.PParabolic.Coefficient.Internal.cumulativeUpperSingularDisplay
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (ν Λ : ℝ) (w : IntrinsicConstants) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      (∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a) (ha) ⟨0,hb⟩ ≤ (min (a) (C * S) : ℝ)) ∧
      ∀ (Q : ReferenceCylinder n) (hK : IsCompact K) (hKQ : K ⊆ cylinder Q)
        (hz : 0 ∈ cylinder Q),
        let d : PParabolic.Coefficient.CapacityDatum n := ⟨Q,a,K,ha,hK,hKQ⟩
        PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
          (Q.rayInclusion ⟨0,hz⟩) ≤ min a (C * S) :=
  upperMainStructuralSingular hn p hp hp₂ ν Λ w

set_option linter.unusedVariables false in
/-- The degenerate cumulative upper bound at the common waiting height. -/
theorem _root_.PParabolic.Coefficient.Internal.upperMainDegenerate
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (hp₂ : 2 < p.val) :
    ∃ (C Aheight : ℝ) (hAheight : 1 < Aheight), 0 < C ∧
      ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      ∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a / Aheight)
          (div_pos ha (lt_trans zero_lt_one hAheight)) ⟨0,hb⟩ ≤
            (min (a / Aheight) (C * S) : ℝ) := by
  classical
  obtain ⟨A₀, Crest, hCrest, hrestore⟩ :=
    exists_upperMainDegenerateRestoration hn p hp₂ ν Λ ν₁ w.L w.Cstar w.four_lt_L w.Cstar_pos
  let C := max 1 Crest
  refine ⟨C, A₀.val, A₀.property, hCrest.trans_le (le_max_right _ _), ?_⟩
  intro A hA Ω hzero a ha R hR N m hN hNm K S b hb hK hKb
  let first : {j : ℕ // 0 < j} := ⟨N, hN⟩
  let ω := intrinsicWienerTerm hn p (Or.inr hp₂) ν Λ ν₁ A Ω.carrier Ω.isOpen
    w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
  have hsum : (∑ j ∈ positiveInterval first m, ω j) = S := by
    unfold positiveInterval
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact Subtype.ext (congrArg (fun x : {j : ℕ // 0 < j} => x.val) hij)
  rw [← hsum]
  by_cases hsat : ∃ j ∈ positiveInterval first m, ω j = a
  · simpa only [Monotone.map_min EReal.coe_strictMono.monotone, EReal.coe_mul] using
      upperMainSaturated hn p hp₂ ν Λ ν₁ A Ω.carrier Ω.isOpen
        w.L w.Cstar w.four_lt_L w.Cstar_pos a ha R hR first m hNm b hb
        A₀.val C A₀.property (le_max_left _ _) hsat hK hKb
  · have hω (j : {j : ℕ // 0 < j}) : ω j ∈ Icc 0 a := by
      unfold ω intrinsicWienerTerm
      refine ⟨le_csSup ⟨a, ?_⟩ (Or.inr rfl), csSup_le ⟨0, Or.inr rfl⟩ ?_⟩
      all_goals
        rintro q (⟨_, hqa, _⟩ | hq)
        · exact hqa
        · exact (Set.mem_singleton_iff.mp hq).le.trans ha.le
    have hstrict (j) (hj : j ∈ positiveInterval first m) : ω j < a :=
      lt_of_le_of_ne (hω j).2 (fun heq => hsat ⟨j, hj, heq⟩)
    have hrest := (@hrestore A₀.val le_rfl A hA Ω.carrier Ω.isOpen a ha R hR first m hNm
      b hb hstrict hK hKb).1
    have hbound : min (a / A₀.val) (Crest * ∑ j ∈ positiveInterval first m, ω j) ≤
        min (a / A₀.val) (C * ∑ j ∈ positiveInterval first m, ω j) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg fun j _ => (hω j).1))
    rw [← EReal.coe_mul, ← EReal.coe_strictMono.monotone.map_min] at hrest
    exact hrest.trans (EReal.coe_le_coe_iff.mpr hbound)

set_option linter.unusedVariables false in
/-- The structural degenerate cumulative upper bound at the common waiting height. -/
theorem _root_.PParabolic.Coefficient.Internal.upperMainStructuralDegenerate
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (hp₂ : 2 < p.val) :
    ∃ (C Aheight : ℝ) (hAheight : 1 < Aheight), 0 < C ∧
      ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      ∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a / Aheight)
          (div_pos ha (lt_trans zero_lt_one hAheight)) ⟨0,hb⟩ ≤
            (min (a / Aheight) (C * S) : ℝ) :=
  upperMainDegenerate hn p hp ν Λ ν₁ w hp₂

set_option linter.unusedVariables false in
/-- The degenerate cumulative upper bound in whole space at the common waiting height
(`eq:cumulative-upper`). -/
theorem _root_.PParabolic.Coefficient.Internal.cumulativeUpperDegenerateDisplay
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (hp₂ : 2 < p.val) :
    ∃ (C Aheight : ℝ) (hAheight : 1 < Aheight), 0 < C ∧
      ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      ∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a / Aheight)
          (div_pos ha (lt_trans zero_lt_one hAheight)) ⟨0,hb⟩ ≤
            (min (a / Aheight) (C * S) : ℝ) :=
  upperMainStructuralDegenerate hn p hp ν Λ ν₁ w hp₂

set_option linter.unusedVariables false in
/-- The cumulative upper estimate for finite complementary tails in both Wiener exponent
ranges, including the singular estimate in every admissible finite reference cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.cumulativeUpper
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ)
    (w : IntrinsicConstants) :
    (∀ (_hp₂ : p.val < 2), ∃ C : ℝ, 0 < C ∧
      ∀ (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      (∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a) (ha) ⟨0,hb⟩ ≤ (min (a) (C * S) : ℝ)) ∧
      ∀ (Q : ReferenceCylinder n) (hK : IsCompact K) (hKQ : K ⊆ cylinder Q)
        (hz : 0 ∈ cylinder Q),
        let d : PParabolic.Coefficient.CapacityDatum n := ⟨Q,a,K,ha,hK,hKQ⟩
        PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A d
          (Q.rayInclusion ⟨0,hz⟩) ≤ min a (C * S)) ∧
    (∀ (_hp₂ : 2 < p.val) (ν₁ : 2 < p.val → ℝ),
      ∃ (C Aheight : ℝ) (hAheight : 1 < Aheight), 0 < C ∧
      ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Ω : PerronDomain n) (hzero : 0 ∈ frontier Ω.carrier)
      (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
      let K := finiteComplementTail Ω.carrier R N m
      let S := ∑ j ∈ (Finset.Icc N m).attach,
        PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A Ω.carrier Ω.isOpen
          w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
          ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
      ∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b K hK hKb (a / Aheight)
          (div_pos ha (lt_trans zero_lt_one hAheight)) ⟨0,hb⟩ ≤
            (min (a / Aheight) (C * S) : ℝ)) :=
  ⟨fun hp₂ => cumulativeUpperSingularDisplay hn p hp hp₂ ν Λ w,
    fun hp₂ ν₁ => cumulativeUpperDegenerateDisplay hn p hp ν Λ ν₁ w hp₂⟩

end PParabolic.Coefficient.Internal

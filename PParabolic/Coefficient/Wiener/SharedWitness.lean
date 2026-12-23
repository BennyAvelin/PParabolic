/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
import PParabolic.Coefficient.Reception.Approximation
import PParabolic.Coefficient.Wiener.Singular.Upper

/-! The shared structural witness for the intrinsic tests and cumulative upper estimates
in `thm:coefficient-wiener` (forthcoming revision of arXiv:2610.26466). -/

public section

open Set
open scoped BigOperators

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, choose the reception witness and
cumulative upper constants before the coefficient field, domain, height and tests. -/
theorem shared_intrinsic_constant_scope (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ w : Internal.IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      (∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        Internal.ReceptionAt p A w) ∧
      ∃ (Cplus Cminus Ared : ℝ) (hAred : 1 < Ared),
        0 < Cplus ∧ 0 < Cminus ∧
        ∀ (A : StructureOperator n)
          [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
          (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
          (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m),
          let K := Internal.finiteComplementTail Θ.carrier R₀ N m
          let S := ∑ j ∈ (Finset.Icc N m).attach,
            intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w.L w.Cstar
              w.four_lt_L w.Cstar_pos a ha ⟨j.val, lt_of_lt_of_le hN (Finset.mem_Icc.mp j.property).1⟩
          (2 < p.val → ∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
            Internal.wholeSpaceCompactBalayage p A b K hK hKb
                (a / Ared) (div_pos ha (lt_trans zero_lt_one hAred)) ⟨0, hb⟩ ≤
              (min (a / Ared) (Cplus * S) : ℝ)) ∧
          (p.val < 2 →
            (∀ (b : ℝ) (hb : b < 0) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2}),
              Internal.wholeSpaceCompactBalayage p A b K hK hKb a ha ⟨0, hb⟩ ≤
                (min a (Cminus * S) : ℝ)) ∧
            ∀ (Q : ReferenceCylinder n) (hK : IsCompact K) (hKQ : K ⊆ cylinder Q)
              (hz : (0 : Space n × ℝ) ∈ cylinder Q),
              compactPotential hn p hp ν Λ ν₁ A ⟨Q, a, K, ha, hK, hKQ⟩
                (Q.rayInclusion ⟨0, hz⟩) ≤ min a (Cminus * S)) := by
  obtain ⟨w, hwL, hrec⟩ := Internal.receptionStructuralConstants hn p hp ν Λ ν₁
  refine ⟨w, hwL, hrec, ?_⟩
  obtain ⟨hsingular, hdegenerate⟩ := Internal.cumulativeUpper hn p hp ν Λ w
  rcases (isWienerExponent_iff n p).mp hp with ⟨_, hs⟩ | hd
  · obtain ⟨Cminus, hCminus, hupper⟩ := hsingular hs
    refine ⟨1, Cminus, 2, one_lt_two, zero_lt_one, hCminus, ?_⟩
    intro A inst Θ hzero a ha R₀ hR₀ N m hN hNm
    exact ⟨fun h => (hs.not_gt h).elim, fun _ =>
      @hupper ν₁ A inst Θ hzero a ha R₀ hR₀ N m hN hNm⟩
  · obtain ⟨Cplus, Ared, hAred, hCplus, hupper⟩ := hdegenerate hd ν₁
    refine ⟨Cplus, 1, Ared, hAred, hCplus, zero_lt_one, ?_⟩
    intro A inst Θ hzero a ha R₀ hR₀ N m hN hNm
    exact ⟨fun _ => @hupper A inst Θ hzero a ha R₀ hR₀ N m hN hNm,
      fun h => (hd.not_gt h).elim⟩

end PParabolic.Coefficient.Internal

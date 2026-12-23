/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
import PParabolic.Coefficient.Wiener.Series
import PParabolic.Coefficient.Wiener.Assembly

public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

-- BEGIN SIGNED COMMAND
/-- Theorem 1.3, intrinsic form with constants uniform over fields, domains and heights. -/
theorem wienerCriterion_intrinsic (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar),
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha)) ∧
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
              (1 / (k : ℝ)) (by positivity))) := by
  obtain ⟨w, -, -, h⟩ := Internal.intrinsic_assembly hn p hp ν Λ ν₁
  refine ⟨w.L, w.Cstar, w.four_lt_L, w.Cstar_pos, fun A _ Θ hzero => ⟨h A Θ hzero, ?_⟩⟩
  exact (h A Θ hzero).trans (Internal.intrinsic_reciprocal_height hn p hp ν Λ ν₁ A
    w.L w.Cstar w.four_lt_L w.Cstar_pos Θ.carrier Θ.isOpen)
-- END SIGNED COMMAND

end PParabolic.Coefficient

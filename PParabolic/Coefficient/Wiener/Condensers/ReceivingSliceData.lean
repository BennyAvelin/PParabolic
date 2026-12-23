/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Coefficient.Definitions
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingRadius

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PParabolic.Coefficient

variable {n : ℕ}

open Boundary.Internal.Necessity (potentialTestData potential_origin_mem)

namespace Internal

-- BEGIN SIGNED COMMAND
/-- The time-zero receiving slice, on the same reference cylinder as the earlier obstacle. -/
def receivingSliceData (p : Exponent) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
    (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) : PParabolic.CapacityDatum n := by
  let d := potentialTestData p Θ hΘ a ha j.val
  let ρ := receivingRadius p j
  let R := potentialScale p j.val
  let s := intrinsicTime j.val
  have hs : 0 < s := by dsimp [s, intrinsicTime]; positivity
  have hsle : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hR : 0 < R := Boundary.Necessity.potentialScale_pos p j.val
  have hρR : ρ ≤ R := by
    exact Real.rpow_le_rpow_of_exponent_ge hs hsle
      (by
        have hp := p.pos
        apply (div_le_div_iff₀ (by positivity : 0 < 2 * p.val) hp).2
        nlinarith)
  have hclosure : closure (euclideanBall (n := n) ρ) ⊆ {x | spatialLength x ≤ ρ} :=
    closure_minimal (fun _ hx => (show spatialLength _ < ρ from hx).le)
      (isClosed_le Analysis.continuous_spatialLength continuous_const)
  refine { d with
    compactSet := closure (euclideanBall ρ) ×ˢ ({0} : Set ℝ)
    isCompact := (Analysis.isBounded_euclideanBall (n := n) ρ).isCompact_closure.prod
      isCompact_singleton
    subset := ?_ }
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht0 : t = 0 := ht
  subst t
  change spatialLength x < 2 * R ∧ -5 * s < 0 ∧ 0 < s
  exact ⟨(hclosure hx).trans_lt (by linarith), by linarith, hs⟩
-- END SIGNED COMMAND

end Internal

end PParabolic.Coefficient

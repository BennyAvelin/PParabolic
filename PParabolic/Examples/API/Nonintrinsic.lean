/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.Roots.NonintrinsicCapacitySeriesDivergence
public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Nonintrinsic capacity series on the critical power domain. -/

@[expose] public section

open Set
open scoped BigOperators Topology

noncomputable section

namespace PParabolic.Examples

/-- The nonintrinsic capacity series diverges at every positive height and positive power. -/
theorem nonintrinsicCapacitySeries_diverges {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C : ℝ) (hC : 0 < C)
    (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4) :
    let Θ : Set (Space n × ℝ) := powerDomain (n := n) C (1 / p.val)
    ∀ T : IntrinsicData n p, T.theta = Θ → ∀ (a : ℝ) (ha : 0 < a) (θ : ℝ), 0 < θ →
      ¬ Summable (fun j => if 3 ≤ j then
        (Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
          (a * intrinsicTime j ^ ((n : ℝ) / p.val))) ^ θ else 0) := by
  classical
  dsimp only
  intro T hT a ha θ hθ hsum
  have hdiv := (Internal.Legacy.Examples.nonintrinsic_capacity_series_diverges
    hn p hp hpn C hC hC4).2 T (by simpa only [powerDomain] using hT) a ha θ hθ
  apply hdiv
  refine ⟨∑' j, if 3 ≤ j then
    (Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
      (a * intrinsicTime j ^ ((n : ℝ) / p.val))) ^ θ else 0, ?_⟩
  rintro _ ⟨N, rfl⟩
  apply hsum.sum_le_tsum
  intro j _
  split_ifs
  · apply Real.rpow_nonneg
    apply div_nonneg ENNReal.toReal_nonneg
    exact mul_nonneg ha.le (Real.rpow_nonneg (by unfold intrinsicTime; positivity) _)
  · exact le_rfl

/-- The origin of the critical power domain is irregular despite its divergent capacity series. -/
theorem not_isRegularBoundaryPoint_nonintrinsicCapacitySeries_diverges {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (C : ℝ) (hC : 0 < C) (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4) :
    let Θ : Set (Space n × ℝ) := powerDomain (n := n) C (1 / p.val)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ := by
  exact (Internal.Legacy.Examples.nonintrinsic_capacity_series_diverges
    hn p hp hpn C hC hC4).1

end PParabolic.Examples

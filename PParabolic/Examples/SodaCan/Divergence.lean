/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Examples.SodaCan.PartI
import PParabolic.Examples.BallBand.FixedIncrement
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Examples.SodaCan.Irregular
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Set MeasureTheory Wiener Wiener.Sufficiency Wiener.Selection
open scoped BigOperators Topology

/-- Positive terms bounded below by a fixed q on an entire positive-index tail
have unbounded positive-index partial sums. -/
private theorem soda_can_diverges_of_positive_tail (c : ℕ → ℝ) (q : ℝ)
    (hq : 0 < q) (hc : ∀ j : ℕ, 1 ≤ j → 0 ≤ c j) (j0 : ℕ)
    (htail : ∀ j : ℕ, j0 ≤ j → q ≤ c j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c := by
  apply (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff c hc j0).mpr
  intro hbounded
  obtain ⟨B, hB⟩ := hbounded
  obtain ⟨m, hm⟩ := exists_nat_gt (B / q)
  have hBq : B < (m : ℝ) * q := by
    apply (div_lt_iff₀ hq).mp hm
  have hcard : (Finset.Icc (j0 + 1) (j0 + m)).card = m := by
    rw [Nat.card_Icc]
    omega
  have hsum : (m : ℝ) * q ≤
      ∑ j ∈ Finset.Icc (j0 + 1) (j0 + m), c j := by
    calc
      (m : ℝ) * q =
          ∑ _j ∈ Finset.Icc (j0 + 1) (j0 + m), q := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        htail j (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hpartial := hB ⟨j0 + m, rfl⟩
  have hcontr : (m : ℝ) * q ≤ B := hsum.trans (by simpa using hpartial)
  exact (not_lt_of_ge hcontr) hBq

/-- For l≥p, part (i) gives a fixed positive tail for every arbitrary intrinsic
data T on the soda-can domain, so its intrinsic Wiener series diverges. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (l theta : ℝ) (hl : 0 < l) (hlp : p.val ≤ l)
    (htheta : 0 < theta) (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.cuspDomain l theta) (a : ℝ) (ha : 0 < a) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  obtain ⟨q0, hq0, j0, hj0, _hq0a, htail⟩ :=
    PParabolic.Examples.Internal.Examples.soda_can_regular_part_i hn p hp hpn l theta hl hlp htheta
      T.threshold T.threshold_pos a ha
  have htailT := htail T hT rfl
  exact Wiener.Examples.soda_can_diverges_of_positive_tail
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) q0 hq0
    (fun j hj => (PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds hn p (Or.inr hp) T a ha j).1)
    j0 htailT

end Wiener.Examples

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener


/-!
# Strong convergence after a compact operator

This is the standard finite-cover argument.
It isolates the generic operator step: uniformly bounded operators that converge
strongly to zero converge in operator norm after a fixed compact operator.
The module does not construct a Dirichlet embedding or finite-rank projections.
-/

@[expose] public section

open Filter Topology

namespace Wiener

/-- Uniformly bounded, strongly null real linear operators converge to zero in
operator norm after a compact map. The common bound is independent of the index
and vector. No completeness or injectivity assumptions are required. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_norm_comp_of_isCompactOperator
    {V H Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : V →L[ℝ] H) (hJ : IsCompactOperator J)
    (R : ℕ → H →L[ℝ] Y) (C : ℝ) (hbound : ∀ m, ‖R m‖ ≤ C)
    (hstrong : ∀ x : H, Tendsto (fun m ↦ R m x) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ‖(R m).comp J‖) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg (R 0)).trans (hbound 0)
  have hJ' : IsCompactOperator J.toLinearMap := hJ
  obtain ⟨K, hK, hJK⟩ := hJ'.image_closedBall_subset_compact 1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < 4 * (C + 1) := by positivity
  obtain ⟨s, _hsK, hsfin, hcover⟩ := hK.finite_cover_balls (div_pos hε hden)
  have hcenters : ∀ᶠ m in atTop, ∀ y ∈ s, ‖R m y‖ < ε / 2 := by
    apply hsfin.eventually_all.mpr
    intro y _hy
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (hstrong y) (ε / 2) (half_pos hε))
  filter_upwards [hcenters] with m hm
  have hball (v : V) (hv : ‖v‖ ≤ 1) :
      ‖((R m).comp J) v‖ ≤ ε / 2 + C * (ε / (4 * (C + 1))) := by
    have hvK : J v ∈ K := hJK ⟨v, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv, rfl⟩
    obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.mp (hcover hvK)
    have hdist : ‖J v - y‖ ≤ ε / (4 * (C + 1)) := by
      simpa only [dist_eq_norm] using
        (show dist (J v) y < ε / (4 * (C + 1)) from hvy).le
    calc
      ‖((R m).comp J) v‖ = ‖R m (J v - y) + R m y‖ := by
        rw [map_sub, sub_add_cancel, ContinuousLinearMap.comp_apply]
      _ ≤ ‖R m (J v - y)‖ + ‖R m y‖ := norm_add_le _ _
      _ ≤ C * ‖J v - y‖ + ε / 2 :=
        add_le_add ((R m).le_of_opNorm_le (hbound m) _) (hm y hy).le
      _ ≤ ε / 2 + C * (ε / (4 * (C + 1))) := by
        linarith only [mul_le_mul_of_nonneg_left hdist hC]
  have hop : ‖(R m).comp J‖ ≤ ε / 2 + C * (ε / (4 * (C + 1))) :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ hball v hv.le
  have hsmall : C * (ε / (4 * (C + 1))) < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε hden)
    have heq : (C + 1) * (ε / (4 * (C + 1))) = ε / 4 := by
      field_simp
    rw [heq] at hmul
    linarith only [hmul, hε]
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (lt_of_le_of_lt hop (by linarith only [hsmall]))

end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Brouwer.AcuteAngle
public import Mathlib.Analysis.InnerProductSpace.PiL2
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Dense finite-dimensional spans and their coercivity radii. -/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

/-- The span of the first `j` elements of a sequence. -/
private def stationaryInitialSpan {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℕ → V) (j : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun k : Fin j => x k)

private theorem exists_stationary_coordinate_sphere
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Submodule ℝ V) [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) :
    ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E,
      ∃ r : ℝ, 0 < r ∧ ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ξ ∈ Metric.sphere 0 r → R ≤ ‖(L ξ : V)‖ := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp only [finrank_euclideanSpace_fin])
  let Lsymm : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := L.symm
  let N : ℝ := ‖Lsymm‖
  let r : ℝ := (R + 1) * max 1 N
  have hR1 : 0 < R + 1 := by linarith
  have hr : 0 < r := mul_pos hR1 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨L, r, hr, ?_⟩
  intro ξ hξ
  have hξnorm : ‖ξ‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have hbound : ‖ξ‖ ≤ N * ‖L ξ‖ := by
    calc
      ‖ξ‖ = ‖Lsymm (L ξ)‖ := congrArg norm (L.symm_apply_apply ξ).symm
      _ ≤ N * ‖L ξ‖ := Lsymm.le_opNorm (L ξ)
  by_cases hN : N = 0
  · rw [hN, zero_mul] at hbound
    rw [hξnorm] at hbound
    linarith
  · have hNpos : 0 < N := lt_of_le_of_ne (norm_nonneg Lsymm) (Ne.symm hN)
    have hbase : (R + 1) * N ≤ r := by
      dsimp [r]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 N) hR1.le
    have hbase' : N * (R + 1) ≤ N * ‖L ξ‖ := by
      rw [hξnorm] at hbound
      calc
        N * (R + 1) = (R + 1) * N := mul_comm _ _
        _ ≤ N * ‖L ξ‖ := hbase.trans hbound
    have hlarge : R + 1 ≤ ‖L ξ‖ := (mul_le_mul_iff_right₀ hNpos).mp hbase'
    exact le_trans (le_add_of_nonneg_right (by norm_num : 0 ≤ (1 : ℝ))) hlarge

/-- A dense sequence in a separable Banach space yields increasing
finite-dimensional spans with dense union. Coercivity supplies one radius
outside which `B v - f` has a nonnegative pairing with `v`; each finite-span
coordinate sphere can be chosen outside that same ball. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_dense_spans
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (B : V → StrongDual ℝ V) (f : StrongDual ℝ V)
    (hCoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ v : V, R ≤ ‖v‖ → M ≤ (B v) v / ‖v‖) :
    ∃ (x : ℕ → V) (E : ℕ → Submodule ℝ V) (R : ℝ),
      DenseRange x ∧ Monotone E ∧
      (∀ j, E j = Submodule.span ℝ (Set.range fun k : Fin j => x k)) ∧
      (∀ j, FiniteDimensional ℝ (E j)) ∧
      Dense ((⨆ j, E j : Submodule ℝ V) : Set V) ∧
      0 < R ∧ (∀ v : V, R ≤ ‖v‖ → 0 ≤ (B v - f) v) ∧
      (∀ j, ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))) ≃L[ℝ] E j,
        ∃ r : ℝ, 0 < r ∧ ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))),
          ξ ∈ Metric.sphere 0 r → R ≤ ‖(L ξ : V)‖) := by
  classical
  have hVne : Nonempty V := ⟨0⟩
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq V
  let E : ℕ → Submodule ℝ V := Wiener.Resolutivity.Obstacle.stationaryInitialSpan x
  have hmono : Monotone E := by
    intro j k hjk
    apply Submodule.span_mono
    rintro v ⟨i, rfl⟩
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 hjk⟩, rfl⟩
  have hEeq (j : ℕ) : E j = Submodule.span ℝ (Set.range fun k : Fin j => x k) := by
    rfl
  have hfinite (j : ℕ) : FiniteDimensional ℝ (E j) := by
    dsimp [E, Wiener.Resolutivity.Obstacle.stationaryInitialSpan]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range fun k : Fin j => x k)
  have hle : Submodule.span ℝ (Set.range x) ≤ ⨆ j, E j := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact le_iSup E (i + 1)
      (Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩)
  have hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (hx.mono Submodule.subset_span)
  have hEdense : Dense ((⨆ j, E j : Submodule ℝ V) : Set V) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    apply le_antisymm
    · exact le_top
    · rw [← hd]
      exact Submodule.topologicalClosure_mono hle
  obtain ⟨R, hR, hRcoercive⟩ := hCoercive ‖f‖
  have hRpair : ∀ v : V, R ≤ ‖v‖ → 0 ≤ (B v - f) v := by
    intro v hv
    have hvpos : 0 < ‖v‖ := hR.trans_le hv
    have hquot := hRcoercive v hv
    have hBv : ‖f‖ * ‖v‖ ≤ (B v) v :=
      (le_div_iff₀ hvpos).mp hquot
    have hfv : f v ≤ ‖f‖ * ‖v‖ :=
      (le_abs_self (f v)).trans ((f : V →L[ℝ] ℝ).le_opNorm v)
    change 0 ≤ (B v) v - f v
    linarith
  have hcoords (j : ℕ) :
      ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))) ≃L[ℝ] E j,
        ∃ r : ℝ, 0 < r ∧ ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))),
          ξ ∈ Metric.sphere 0 r → R ≤ ‖(L ξ : V)‖ := by
    exact @Wiener.Resolutivity.Obstacle.exists_stationary_coordinate_sphere V _ _ (E j) (hfinite j) R hR
  refine ⟨x, E, R, hx, hmono, hEeq, hfinite, hEdense, hR, hRpair, ?_⟩
  exact hcoords

end Wiener.Resolutivity.Obstacle

end

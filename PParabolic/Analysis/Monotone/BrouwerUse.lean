/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Brouwer.AcuteAngle
public import PParabolic.Analysis.Monotone.StationaryDense
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open Set Metric

namespace Wiener.Resolutivity.Obstacle

private theorem exists_stationary_coordinate_sphere_fixed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Submodule ℝ V) [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) :
    ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E,
      ∃ r : ℝ, 0 < r ∧ ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ξ ∈ sphere 0 r → R ≤ ‖(L ξ : V)‖ := by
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

/-- For a fixed dense sequence and its specified increasing finite-dimensional
spans, the coordinate residual satisfies the acute-angle hypotheses on each
span. The zero-dimensional span uses its zero vector. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_galerkin_zeros
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (B : V → StrongDual ℝ V) (f : StrongDual ℝ V)
    (hB : Continuous B)
    (hCoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ v : V, R ≤ ‖v‖ → M ≤ (B v) v / ‖v‖)
    (x : ℕ → V) (E : ℕ → Submodule ℝ V)
    (hx : DenseRange x) (hmono : Monotone E)
    (hspan : ∀ j, E j = Submodule.span ℝ (Set.range fun k : Fin j => x k))
    (hfinite : ∀ j, FiniteDimensional ℝ (E j))
    (hdense : Dense ((⨆ j, E j : Submodule ℝ V) : Set V)) :
    DenseRange x ∧ Monotone E ∧
      (∀ j, E j = Submodule.span ℝ (Set.range fun k : Fin j => x k)) ∧
      (∀ j, FiniteDimensional ℝ (E j)) ∧
      Dense ((⨆ j, E j : Submodule ℝ V) : Set V) ∧
      ∃ R : ℝ, 0 < R ∧
        (∀ v : V, R ≤ ‖v‖ → 0 ≤ (B v - f) v) ∧
        (∀ j, ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))) ≃L[ℝ] E j,
          ∃ r : ℝ, 0 < r ∧
            (∀ ξ, ξ ∈ sphere 0 r → R ≤ ‖(L ξ : V)‖) ∧
            ∃ Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))) →
                EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j))),
          (∀ ξ η, inner ℝ (Φ ξ) η =
            (B ((L ξ : E j) : V) - f) ((L η : E j) : V)) ∧
              ContinuousOn Φ (closedBall 0 r) ∧
              (∀ ξ ∈ sphere 0 r, 0 ≤ inner ℝ (Φ ξ) ξ) ∧
              ∃ ξ ∈ closedBall 0 r, Φ ξ = 0 ∧
                (∀ v : E j, (B ((L ξ : E j) : V) - f) v = 0) ∧
                (Module.finrank ℝ (E j) = 0 → ξ = 0)) := by
  classical
  obtain ⟨R, hR, hRcoercive⟩ := hCoercive ‖f‖
  have hpair : ∀ v : V, R ≤ ‖v‖ → 0 ≤ (B v - f) v := by
    intro v hv
    have hvpos : 0 < ‖v‖ := hR.trans_le hv
    have hquot := hRcoercive v hv
    have hBv : ‖f‖ * ‖v‖ ≤ (B v) v :=
      (le_div_iff₀ hvpos).mp hquot
    have hfv : f v ≤ ‖f‖ * ‖v‖ :=
      (le_abs_self (f v)).trans ((f : V →L[ℝ] ℝ).le_opNorm v)
    change 0 ≤ (B v) v - f v
    linarith
  refine ⟨hx, hmono, hspan, hfinite, hdense, R, hR, hpair, ?_⟩
  intro j
  have hdim : FiniteDimensional ℝ (E j) := hfinite j
  obtain ⟨L, r, hr, hlarge⟩ :=
    Wiener.Resolutivity.Obstacle.exists_stationary_coordinate_sphere_fixed (E j) hR
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E j)))
  let T : U →L[ℝ] V := (E j).subtypeL.comp L.toContinuousLinearMap
  let pullback : StrongDual ℝ V →L[ℝ] StrongDual ℝ U :=
    (ContinuousLinearMap.compL ℝ U V ℝ).flip T
  let Φ : U → U := fun ξ =>
    (InnerProductSpace.toDual ℝ U).symm (pullback (B (T ξ) - f))
  have hΦformula (ξ η : U) : inner ℝ (Φ ξ) η =
      (B ((L ξ : E j) : V) - f) ((L η : E j) : V) := by
    dsimp [Φ]
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hinput : Continuous (fun ξ : U => B (T ξ) - f) :=
    (hB.comp T.continuous).sub continuous_const
  have hΦcontinuous : Continuous Φ := by
    change Continuous (fun ξ : U => (InnerProductSpace.toDual ℝ U).symm
      (pullback (B (T ξ) - f)))
    exact (InnerProductSpace.toDual ℝ U).symm.continuous.comp
      (pullback.continuous.comp hinput)
  have hangle : ∀ ξ ∈ sphere (0 : U) r, 0 ≤ inner ℝ (Φ ξ) ξ := by
    intro ξ hξ
    have hξlarge : R ≤ ‖T ξ‖ := hlarge ξ hξ
    have hnonneg : 0 ≤ (B (T ξ) - f) (T ξ) := hpair (T ξ) hξlarge
    have hrepresent : inner ℝ (Φ ξ) ξ = (B (T ξ) - f) (T ξ) := by
      dsimp [Φ]
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    rw [hrepresent]
    exact hnonneg
  have hzero : ∃ ξ ∈ closedBall (0 : U) r, Φ ξ = 0 := by
    by_cases hdim : Module.finrank ℝ (E j) = 0
    · have hU : Subsingleton U := by
        dsimp [U]
        rw [hdim]
        infer_instance
      refine ⟨0, ?_, Subsingleton.elim _ _⟩
      simpa only [mem_closedBall, dist_zero_right, norm_zero] using hr.le
    · exact PParabolic.Analysis.Internal.Analysis.Brouwer.exists_zero_of_inner_nonneg_on_sphere
        (Module.finrank ℝ (E j)) r hr Φ hΦcontinuous.continuousOn hangle
  obtain ⟨ξ, hξball, hΦξ⟩ := hzero
  have hpullzero : pullback (B (T ξ) - f) = 0 := by
    have h := congrArg (InnerProductSpace.toDual ℝ U) hΦξ
    simpa only [Φ, LinearIsometryEquiv.apply_symm_apply, map_zero] using h
  have hdualzero : (B (T ξ) - f).comp T = 0 := by
    simpa [pullback, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply] using hpullzero
  refine ⟨L, r, hr, hlarge, Φ, hΦformula, hΦcontinuous.continuousOn, hangle,
    ξ, hξball, hΦξ, ?_, ?_⟩
  · intro v
    obtain ⟨η, rfl⟩ := L.surjective v
    have htest := congrArg (fun ℓ : StrongDual ℝ U => ℓ η) hdualzero
    change (B (T ξ) - f) (T η) = 0 at htest
    exact htest
  · intro hdim
    have hU : Subsingleton U := by
      dsimp [U]
      rw [hdim]
      infer_instance
    exact hU.elim ξ 0

end Wiener.Resolutivity.Obstacle

end

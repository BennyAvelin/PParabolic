/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Types
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import Mathlib.Tactic
import PParabolic.Obstacle.Shifted.EulerUniqueSteps
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Wiener.Resolutivity.Obstacle

/-- The energy estimate bounds every Euler knot, including the initial knot. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_source_knot_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (barX hatX : d.X) (C : ℝ) (hzero : u 0 = 0)
    (hC : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
        (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C) :
    ∀ k, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k)‖ ≤ Real.sqrt C := by
  have hj : 0 ≤ ∑ k : Fin N,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hb : 0 ≤ Real.rpow ‖barX‖ p.val := Real.rpow_nonneg (norm_nonneg _) _
  have hh : 0 ≤ Real.rpow ‖hatX‖ p.val := Real.rpow_nonneg (norm_nonneg _) _
  have hm : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
      (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) ≤ C := by
    linarith only [hC, hj, hb, hh]
  have hc : 0 ≤ C := by
    have hk := Finset.le_sup' (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2)
      (Finset.mem_univ (⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩ : Fin N))
    exact (sq_nonneg _).trans (hk.trans hm)
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · have hz : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u 0) = 0 := by
      rw [hzero]
      exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_zero
    rw [hz, norm_zero]
    exact Real.sqrt_nonneg C
  · have hs : ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u j.succ)‖ ^ 2 ≤ C :=
      (Finset.le_sup' (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2)
        (Finset.mem_univ j)).trans hm
    have ht := Real.sq_sqrt hc
    have hpos := Real.sqrt_nonneg C
    have hn := norm_nonneg (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u j.succ))
    nlinarith only [hs, ht, hpos, hn]

/-- The energy estimate and uniqueness yield a uniform knot bound for every source Euler family. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_every_euler_family_knot_bound {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ B : ℝ, ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u →
      ∀ k, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k)‖ ≤ B := by
  obtain ⟨C, _hC, hC6⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EulerExistenceAndBounds p hn d.center d.radius d.T d.T_pos
    (fun y => d.aExtension y.1) d.delta ‖d.q‖
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖
  refine ⟨Real.sqrt C, ?_⟩
  intro epsilon he N hN u hu
  have hmatch : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch p d.center d.radius d.T
      (fun y => d.aExtension y.1) d.delta ‖d.q‖
        ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ d :=
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨v, barX, hatX, _bN, _dN, _flux, _err, hv, _hbar, _hhat,
    _hb, _hd, _hflux, _herr, henergy, _hdual, _hgap, _hgap2⟩ :=
      hC6 d hmatch epsilon he N hN
  have hident : u = v := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_family_unique d epsilon he N hN u v
    (hu.initial_eq.trans hv.1.symm) hu.cell_eq hv.2
  subst u
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_source_knot_bound d N hN v barX hatX C hv.1 henergy

end Wiener.Resolutivity.Obstacle
end

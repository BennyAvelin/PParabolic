/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FixedData
public import PParabolic.Existence.Rothe.RotheUniqueEuler
import PParabolic.Existence.Rothe.EulerUniqueSteps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform source-space bounds for Euler knots in shifted-obstacle evolution. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6KnotGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6KnotGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6KnotDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6KnotDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6_source_knot_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (barX hatX : d.X) (C : ℝ) (hzero : u 0 = 0)
    (hC : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
        Finset.mem_univ _⟩
        (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2) +
      ∑ k : Fin N, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
      Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C) :
    ∀ k, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k)‖ ≤ Real.sqrt C := by
  have hj : 0 ≤ ∑ k : Fin N,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hb : 0 ≤ Real.rpow ‖barX‖ p.val := Real.rpow_nonneg (norm_nonneg _) _
  have hh : 0 ≤ Real.rpow ‖hatX‖ p.val := Real.rpow_nonneg (norm_nonneg _) _
  have hm : Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
      Finset.mem_univ _⟩
      (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2) ≤ C := by
    linarith only [hC, hj, hb, hh]
  have hc : 0 ≤ C := by
    have hk := Finset.le_sup'
      (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2)
      (Finset.mem_univ (⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩ : Fin N))
    exact (sq_nonneg _).trans (hk.trans hm)
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · have hz : PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u 0) = 0 := by
      rw [hzero]
      change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) 0 = 0
      exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_zero
    rw [hz, norm_zero]
    exact Real.sqrt_nonneg C
  · have hs : ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u j.succ)‖ ^ 2 ≤ C :=
      (Finset.le_sup'
        (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2)
        (Finset.mem_univ j)).trans hm
    have ht := Real.sq_sqrt hc
    have hpos := Real.sqrt_nonneg C
    have hn := norm_nonneg (PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u j.succ))
    nlinarith only [hs, ht, hpos, hn]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6_every_euler_family_knot_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ B : ℝ, ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u →
      ∀ k, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k)‖ ≤ B := by
  obtain ⟨C, _hC, hC6⟩ := PParabolic.Existence.Internal.Existence.Rothe.c6EulerExistenceAndBounds d
  refine ⟨Real.sqrt C, ?_⟩
  intro epsilon he N hN u hu
  obtain ⟨v, barX, hatX, bN, dN, flux, err, hv, hbar, hhat, hb, hd, hflux,
    herr, henergy, _hdual, _herrBound, _hlast⟩ := (hC6 epsilon he N hN).source_at
  have hident : u = v := PParabolic.Existence.Internal.Existence.Rothe.euler_family_unique d epsilon he N hN u v
    (hu.initial_eq.trans hv.initial_eq.symm) hu.cell_eq hv.cell_eq
  subst u
  exact PParabolic.Existence.Internal.Existence.Rothe.c6_source_knot_bound d N hN v barX hatX C hv.initial_eq henergy

end Wiener.Existence.Rothe
end

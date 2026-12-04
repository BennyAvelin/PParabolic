/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellMonotonicity
import PParabolic.Analysis.Monotone.EulerUniqueness
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniqueGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniqueGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniqueDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniqueDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cell_scalar {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N) (x : d.V)
    (h : PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) x) +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) k x =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k x := by
  have h' := congrArg (fun f : StrongDual ℝ d.V => f x) h
  change (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc)) x +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) k x =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k x at h'
  have hp : PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc)) x =
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) x) :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing d _ x
  have hh := congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * z +
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ)) k x) hp
  exact hh.symm.trans h'

/-- The source Euler equations and initial value determine the discrete path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_family_unique {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u v : Fin (N+1) → d.V) (h0 : u 0 = v 0)
    (hu : ∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k)
    (hv : ∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN v k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN v k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) : u = v := by
  let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let B : Fin N → d.V → StrongDual ℝ d.V := fun k z =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he z) k
  let Q : Fin N → StrongDual ℝ d.V := fun k =>
    PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k
  have hB : ∀ k z w, 0 ≤ (B k z - B k w) (z-w) := by
    intro k z w
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_monotone d epsilon he N hN k z w
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerTau
    exact div_pos d.T_pos (by exact_mod_cast hN)
  apply PParabolic.Analysis.Internal.Resolutivity.Dirichlet.euler_family_unique_of_monotone J
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    N B hB (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ (inv_pos.mpr htau) Q u v h0
  · intro k x
    exact PParabolic.Existence.Internal.Existence.Rothe.cell_scalar d epsilon he N hN u k x (hu k)
  · intro k x
    exact PParabolic.Existence.Internal.Existence.Rothe.cell_scalar d epsilon he N hN v k x (hv k)

end Wiener.Existence.Rothe
end

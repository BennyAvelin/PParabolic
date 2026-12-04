/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FamilyCanonical
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory
open scoped Topology BigOperators

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2ErrXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2ErrXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rx2ErrXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_family_error_gap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hmaps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6C10JointMapData d Pmap Gmap)
    (hfamily : ∀ j : ℕ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    (∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t))) ∧
    (∀ j,
      ‖err j‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
        ∑ k : Fin (j + 1), ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u j k.succ - u j k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
        ∑ k : Fin (j + 1), ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u j k.succ - u j k.castSucc)‖ ^ 2 ≤
          C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j) ∧
      ‖err j‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d (j + 1) (Nat.le_add_left 1 j)) := by
  constructor
  · intro j
    exact (hfamily j).2.2.2.2.2.2.1
  · intro j
    have hfirst := (hfamily j).2.2.2.2.2.2.2.2.2.1
    have hsecond := (hfamily j).2.2.2.2.2.2.2.2.2.2
    exact ⟨hfirst, hsecond, hfirst.trans hsecond⟩

end Wiener.Resolutivity.Obstacle
end

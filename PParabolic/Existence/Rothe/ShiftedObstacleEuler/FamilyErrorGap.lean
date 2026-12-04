/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyInterfaces
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.JointMapData
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology BigOperators Wiener.Existence.Rothe
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rotheC6ErrorXSpace d).toModule

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_error_gap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (_hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hfamily : ∀ j : ℕ, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j)
      (hat j) (b j) (der j) (flux j) (err j) Gmap) :
    (∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (Nat.le_add_left 1 j) (u j) t))) ∧
    (∀ j,
      ‖err j‖ ^ 2 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
        ∑ k : Fin (j + 1),
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ - (u j) k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j) / 3) *
        ∑ k : Fin (j + 1),
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((u j) k.succ - (u j) k.castSucc)‖ ^ 2 ≤
            C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j) ∧
      ‖err j‖ ^ 2 ≤ C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (j + 1) (Nat.le_add_left 1 j)) := by
  constructor
  · intro j
    exact (hfamily j).2.2.2.2.2.2.1
  · intro j
    have hfirst := (hfamily j).2.2.2.2.2.2.2.2.2.1
    have hsecond := (hfamily j).2.2.2.2.2.2.2.2.2.2
    exact ⟨hfirst, hsecond, hfirst.trans hsecond⟩

end Wiener.Existence.Rothe
end

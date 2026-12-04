/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesBase
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Scalar observations of the generic affine Euler interpolation. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- The finite-time inclusion from scalar `Lp` to scalar `L¹`. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheObservationLpToL1 (p : PParabolic.Exponent) (T : ℝ)
    (f : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  ((Lp.memLp f).mono_exponent (inferInstance : Fact (1 ≤ p.q)).out).toLp (fun t => f t)

private theorem rotheObservationLpToL1_ae (p : PParabolic.Exponent) (T : ℝ)
    (f : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    PParabolic.Existence.Internal.Existence.Rothe.rotheObservationLpToL1 p T f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => f t :=
  ((Lp.memLp f).mono_exponent p.q_one_lt.le).coeFn_toLp

/-- Pairing against a fixed vector gives a scalar observation of a graph path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (p : PParabolic.Exponent) (T : ℝ) (v : V) (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  PParabolic.Existence.Internal.Existence.Rothe.rotheObservationLpToL1 p T (((((innerSL ℝ).flip (J v)).comp J).compLpL p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) u)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (p : PParabolic.Exponent) (T : ℝ) (v : V) (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation J p T v u : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => inner ℝ (J (u t)) (J v)) := by
  let L : V →L[ℝ] ℝ := ((innerSL ℝ).flip (J v)).comp J
  filter_upwards [Wiener.Existence.Rothe.rotheObservationLpToL1_ae p T ((L.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) u),
    L.coeFn_compLpL u] with t h1 h2
  change PParabolic.Existence.Internal.Existence.Rothe.rotheObservationLpToL1 p T ((L.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) u) t = _
  rw [h1, h2]
  rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_affine_observation_ae {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (p : PParabolic.Exponent) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (knots : Fin (N + 1) → V) (v : V) :
    (PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation J p T v (PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp p hT hN knots) : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hT hN (fun k => J (knots k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v)) := by
  have ha := PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation_ae J p T v (PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp p hT hN knots)
  have hb := PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp_inclusion J p hT hN knots
  filter_upwards [ha, hb] with t ha' hb'
  rw [ha', hb']

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.affineObservationGraphNorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.affineObservationGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The scalar observation of the affine Euler class is the source affine path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_affine_observation_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (N : ℕ) (hN : 1 ≤ N) (knots : Fin (N + 1) → d.V) (v : d.V),
      let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      let us := @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p d.T d.T_pos N (by omega) knots
      (PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation J p d.T v us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN knots t.val) (J v)) := by
  intro N hN knots v J us
  have h := @PParabolic.Existence.Internal.Existence.Rothe.rothe_affine_observation_ae d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance J p d.T d.T_pos N (by omega) knots v
  filter_upwards [h] with t ht
  have heq : PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega)
      (fun k => J (knots k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN knots t.val :=
    (PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_source_eq d N hN knots (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  exact ht.trans (congrArg (fun z => inner ℝ z (J v)) heq)

end Wiener.Existence.Rothe
end

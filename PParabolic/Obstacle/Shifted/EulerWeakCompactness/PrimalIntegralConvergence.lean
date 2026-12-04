/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TraceObservation
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Primal_XModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Primal_GraphAdd
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Primal_GraphSpace
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

private def c11PrimalIntegral
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (w : d.V) (g : ℝ → ℝ) (z : d.X) : ℝ :=
  ∫ t, inner ℝ
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z t)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * g t
    ∂PParabolic.FunctionSpaces.timeMeasure d.T

private def c11PrimalObservationSpec
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (w : d.V) (g : ℝ → ℝ)
    (L : StrongDual ℝ d.X) : Prop :=
  ∀ z : d.X, L z = c11PrimalIntegral d w g z

private theorem c11Primal_observation_exists
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (w : d.V)
    (g : ℝ → ℝ) (hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ L : StrongDual ℝ d.X, c11PrimalObservationSpec d w g L := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_source_observation d w g hg

private theorem c11Primal_scalar_limit
    (f g : ℕ → ℝ) (a b : ℝ)
    (h : Tendsto f atTop (𝓝 a)) (hseq : ∀ k, f k = g k) (hlim : a = b) :
    Tendsto g atTop (𝓝 b) :=
  Eq.mp (congrArg (fun x : ℝ => Tendsto g atTop (𝓝 x)) hlim) (h.congr hseq)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_primal_integral_weak
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (uLimit : d.X) (σ : ℕ → ℕ)
    (huWeak : ∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit)))
    (w : d.V) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun k => ∫ t, inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u (σ k)) t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) atTop
      (𝓝 (∫ t, inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
      ∂PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  have hg : MemLp (deriv φ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_memLp_continuous d.T (deriv φ) (hφ.continuous_deriv (by norm_num))
  have hExists : ∃ L : StrongDual ℝ d.X,
      Wiener.Resolutivity.Obstacle.c11PrimalObservationSpec d w (deriv φ) L :=
    Wiener.Resolutivity.Obstacle.c11Primal_observation_exists d w (deriv φ) hg
  let L : StrongDual ℝ d.X := Classical.choose hExists
  have hL : Wiener.Resolutivity.Obstacle.c11PrimalObservationSpec d w (deriv φ) L := Classical.choose_spec hExists
  have hweakL : Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit)) := huWeak L
  have hseq : ∀ k, L (u (σ k)) = Wiener.Resolutivity.Obstacle.c11PrimalIntegral d w (deriv φ) (u (σ k)) :=
    fun k => hL (u (σ k))
  have hlim : L uLimit = Wiener.Resolutivity.Obstacle.c11PrimalIntegral d w (deriv φ) uLimit := hL uLimit
  have h : Tendsto (fun k => Wiener.Resolutivity.Obstacle.c11PrimalIntegral d w (deriv φ) (u (σ k))) atTop
      (𝓝 (Wiener.Resolutivity.Obstacle.c11PrimalIntegral d w (deriv φ) uLimit)) :=
    Wiener.Resolutivity.Obstacle.c11Primal_scalar_limit _ _ _ _ hweakL hseq hlim
  exact h

end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Existence.Rothe.Existence
import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.RotheTraces
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.ProductEquationAll
import PParabolic.Obstacle.Shifted.RotheSourceTimeTransport
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.SourceOperator
import PParabolic.Obstacle.Shifted.RotheSourceFluxEquation
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Set Wiener.Evolution
attribute [local irreducible] PParabolic.MixedGraph PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheParentGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheParentGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheParentDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheParentDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) ℝ inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7ParentStarSpace d).toModule
@[irreducible] private def c7EvolutionConclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) : Prop :=
    ∃ (u : d.X) (f : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
      (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u f ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
      (∀ w : d.X,
        (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
private theorem c7EvolutionCore {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    c7EvolutionConclusion d epsilon := by
  have hall := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_traces_source hn d epsilon he
  obtain ⟨N, hN, us, fs, bs, htrace⟩ := hall
  have hUexists := htrace.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨U, hU⟩ := hUexists
  let u : d.X := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp d.V
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
    p.q ⟨p.q_one_lt.le⟩ d.T us
  let f : d.XStar := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs
  let b : d.XStar := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T bs
  have huR := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict d.V
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
    p.q ⟨p.q_one_lt.le⟩ d.T us
  have hfR := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs
  have hbR := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_restrict (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T bs
  have huAE := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_ae d.V
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d)
    p.q ⟨p.q_one_lt.le⟩ d.T us
  have hfAE := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceTimeLiftLp_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T fs
  have hder : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u f :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_subtype_derivative_to_source d u f us fs huAE hfAE htrace.2.2.2.2.2.2.2.2.2.2.1
  have hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [huAE, hU.1] with t ht hrep
    exact (congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ht).trans hrep
  obtain ⟨B, hB⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_source_operator_exists d epsilon he
  have hid := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_flux_identification_and_equation hn d epsilon he B hB
    N hN us fs bs U
    ⟨htrace.1, htrace.2.1, htrace.2.2.1, htrace.2.2.2.1, htrace.2.2.2.2.1, htrace.2.2.2.2.2.1, htrace.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hU⟩
    u f b huR hfR hbR
  have hbu : b = B u := hid.1
  have hfb : f + b = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) := by
    change f + b = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d
    exact (congrArg (fun z : d.XStar => f + z) hbu).trans hid.2
  obtain ⟨V, G, hV, hG, heq⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_equation_product_all d epsilon he u f b B ⟨hB⟩ hbu hfb
  unfold c7EvolutionConclusion
  exact ⟨u, f, U, V, G, hder, hrep, hU.2.1, hV, hG, heq⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_capped_evolution {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ (u : d.X) (f : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
      (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u f ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
      (∀ w : d.X,
        (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  with_unfolding_all
    let dE : PParabolic.RotheData n p := ↑d
    letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedAddCommGroup dE
    letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedSpace dE
    letI : Module ℝ dE.X :=
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimePrimalNormedSpace dE).toModule
    letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedAddCommGroup dE
    letI := PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedSpace dE
    letI : Module ℝ dE.XStar :=
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionTimeDualNormedSpace dE).toModule
    have hGen := @PParabolic.Existence.Internal.Existence.Rothe.capped_evolution_exists n p hn dE epsilon he
    rcases hGen with ⟨u, f, U, V, G, hProps⟩
    rcases hProps with ⟨hder, hrep, hzero, hV, hG, heq⟩
    have hderOld := (PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity_evolution d u f).mpr hder
    refine ⟨u, f, U, V, G, hderOld, hrep, hzero, hV, ?_, ?_⟩
    · intro w
      have hs := hG (show dE.X from w)
      filter_upwards [hs] with t ht
      filter_upwards [ht] with x hx
      exact hx.trans (congrArg
        (fun A : d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => A (w.1 t) x)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap d).symm)
    · intro w
      have hi : (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, inner ℝ (PParabolic.RotheData.fullF
              (↑d : PParabolic.RotheData n p) y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerBeta
              (↑d : PParabolic.RotheData n p) epsilon y
                (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.fullF_toEvolutionData_ae d] with y hy
        have hf := congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (G w y))
          (hy (G u y)).symm
        have hp := congrArg
          (fun B : ℝ → PParabolic.Space n × ℝ → ℝ → ℝ =>
            B epsilon y (V u y - d.psiExtension y))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta_evolution d)
        exact congrArg₂ (fun a b : ℝ => a + b * V w y) hf hp
      have hEq := heq (show dE.X from w)
      change (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.RotheData.fullF dE y (G u y))
            (G w y) + PParabolic.Existence.Internal.Existence.Rothe.eulerBeta dE epsilon y
              (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d at hEq
      exact (congrArg (fun r : ℝ =>
        (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + r) hi).trans hEq

end Wiener.Resolutivity.Obstacle
end

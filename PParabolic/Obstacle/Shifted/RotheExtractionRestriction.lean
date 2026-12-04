/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.RotheExtractionRestriction
import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheRestrictionGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheRestrictionGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheRestrictionDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheRestrictionDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

private theorem rothe_source_integral_to_subtype {T : ℝ} (g : ℝ → ℝ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ t : ℝ, g t ∂PParabolic.FunctionSpaces.timeMeasure T := by
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T).integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo) g

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_derivative_to_subtype {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (f : d.XStar)
    (us : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (fs : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hu : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => us t)
    (hf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => fs t)
    (hder : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u f) :
    ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs t v * φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.1
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have hder' : PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity
      (↑d : PParabolic.RotheData n p) u f := by
    intro v φ hφ hc hs
    exact hder v φ hφ hc hs
  exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_derivative_to_subtype
    (↑d : PParabolic.RotheData n p) u f us fs hu hf hder'

/-- The time-subtype and source-time representatives give the same pairing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_time_pairing_restriction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (f : d.XStar) :
    (∫ t, f.1 t (u.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T f) t
        ((@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T u) t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  let eD : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T f
  let eV : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d) p.q ⟨p.q_one_lt.le⟩ d.T u
  have hD : (eD : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => f.1 t.1 := by
    change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T) f : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => f.1 t.1
    exact Lp.coeFn_compMeasurePreserving f (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T)
  have hU : (eV : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => u.1 t.1 := by
    change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T) u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => u.1 t.1
    exact Lp.coeFn_compMeasurePreserving u (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T)
  change (∫ t, f.1 t (u.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, eD t (eV t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  calc
    (∫ t, f.1 t (u.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.1 (u.1 t.1) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
      (Wiener.Resolutivity.Obstacle.rothe_source_integral_to_subtype (fun t => f.1 t (u.1 t))).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, eD t (eV t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      filter_upwards [hD, hU] with t hdt hut
      calc
        f.1 t.1 (u.1 t.1) = f.1 t.1 (eV t) :=
          congrArg (f.1 t.1) hut.symm
        _ = eD t (eV t) :=
          congrArg (fun g : StrongDual ℝ d.V => g (eV t)) hdt.symm

end Wiener.Resolutivity.Obstacle

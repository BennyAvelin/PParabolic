/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Obstacle.Shifted.RotheTracesData
import PParabolic.Obstacle.Shifted.RotheTracesAssembly
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.Existence.Rothe.Legacy.RothePairObservation
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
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
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionStageE {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (J : d.V →L[ℝ] d.H) :
    ∀ (epsilon : ℝ), 0 < epsilon → Prop :=
  letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      ℝ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
  fun epsilon he =>
    let family := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he;
    (∃ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      StrictMono N ∧
      (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))‖ ≤ M) ∧
      Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
        J (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
      (∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) ∧
      Tendsto (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)) ∧
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
      f + b = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d ∧
      (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 d.T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)))

end Wiener.Resolutivity.Obstacle
end

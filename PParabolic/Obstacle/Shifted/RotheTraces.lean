/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RotheTraceEndpoint
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Existence.Rothe.RotheTraces
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Affine
public import PParabolic.Existence.Rothe.Legacy.RothePairObservation
import PParabolic.Obstacle.Shifted.RotheSourceObservation
import PParabolic.Obstacle.Shifted.RotheAffineObservationAE
import PParabolic.Obstacle.Shifted.RotheSourceObservationAE
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.KnotBound
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.Existence.Rothe.Legacy.RothePairingLimits
import PParabolic.Obstacle.Shifted.RotheAllAverage
import PParabolic.Obstacle.Shifted.RotheExtractionSource
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle


/-- Geometry-only time constructions agree before inserting data-dependent paths. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp_evolution_t75 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp V _ _ = @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp V _ _ := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp_evolution_t75 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp E _ _ _ =
      @PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp E _ _ _ := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp_evolution_t75 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp E _ _ =
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp E _ _ := rfl

/-- The affine profile bridge uses the exact graph dictionaries in the trace statements. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp_toEvolutionData_t75 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 0 < N) (u : Fin (N+1) → d.V) :
    let dE : PParabolic.RotheData n p := ↑d
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p d.T d.T_pos N hN u =
    @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp dE.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := dE.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen dE.center dE.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := dE.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen dE.center dE.radius)) p dE.T dE.T_pos N hN u := rfl

/-- The source step value class is purely geometric. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d N hN u = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp
      (↑d : PParabolic.RotheData n p) N hN u := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerDStepLp_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN u = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp
      (↑d : PParabolic.RotheData n p) N hN u := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN u = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp
      (↑d : PParabolic.RotheData n p) epsilon he N hN u := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp
  apply congrArg (fun a : Fin N → StrongDual ℝ d.V =>
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega) a)
  exact funext fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBCellAverage_toEvolutionData d epsilon he N hN u k

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted
      (↑d : PParabolic.RotheData n p) := by
  let R := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
  change R (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) = R (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection
        (↑d : PParabolic.RotheData n p)))
  exact congrArg R (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)

private theorem sourceQAverage_shape_t75 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage
      (↑d : PParabolic.RotheData n p) N hN =
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
      (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩
        d.T d.T_pos N (by omega)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection
            (↑d : PParabolic.RotheData n p)))) := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d N hN = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage
      (↑d : PParabolic.RotheData n p) N hN := by
  let R := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
  let A := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩
    d.T d.T_pos N (by omega)
  have h := congrArg (fun q : d.XStar => R (A q)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)
  exact h.trans (Wiener.Resolutivity.Obstacle.sourceQAverage_shape_t75 d N hN).symm

/-- The Rothe trace conclusion, for the single extracted source Euler family. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_traces_source {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) :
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
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (epsilon : ℝ) (he : 0 < epsilon),
    let family := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he
    ∃ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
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
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
        (∀ j, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq d.T_pos (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
        Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq d.T_pos
          (show 0 < j + 1 by omega) g) atTop (𝓝 g)) ∧
      (∃ B : ℝ, ∀ j,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val‖ ≤ B) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v) =
          inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0) (J v) +
          ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d (N j) (hN j) (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)) ∧
      (∀ v : d.V,
        (∀ j, (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          inferInstance inferInstance J p d.T v
          (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
          =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v))) ∧
        ((@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun t => inner ℝ (J (u t)) (J v))) ∧
        (∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
          Tendsto (fun j => K (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            inferInstance inferInstance J p d.T v
            (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
              (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
              (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
              p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))))) atTop
          (𝓝 (K (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            inferInstance inferInstance J p d.T v u))))) ∧
      ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
        (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
        (∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0 = 0) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), inner ℝ (U t) (J v) =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          Tendsto (fun j => inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v)) atTop
            (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
        (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
          Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d (N j) (hN j)
            (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) atTop
            (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
        (∀ v : d.V, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ (J (u t)) (J v)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun t => ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        (∀ v : d.V, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) (J v)) atTop
          (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) (J v)))) ∧
        (∀ w : d.H, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) w) atTop
          (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
        ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
          Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop := by
  intro J epsilon he family
  have hextract := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_source hn d) epsilon he
  have hfamily (N : ℕ) (hN : 1 ≤ N) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN (family N hN) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_relation hn d epsilon he N hN
  obtain ⟨N, hN, u, f, b, hmono, hboundX, hgap, hcell, hqconv, hbar, hhat, hd, hb, heq, hderiv⟩ := hextract
  have hsource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_euler_affine_bound_pairing hn d
  have hknots := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_every_euler_family_knot_bound hn d
  obtain ⟨B, hB⟩ := hknots
  let knots := fun j => family (N j) (hN j)
  have hz (j : ℕ) : knots j 0 = 0 := (hfamily (N j) (hN j)).initial_eq
  have hbound (j : ℕ) (k : Fin (N j + 1)) : ‖J (knots j k)‖ ≤ B :=
    hB epsilon he (N j) (hN j) (knots j) (hfamily (N j) (hN j)) k
  let trace0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_cData_trace_of_limits d
  let trace1 := trace0 N hN knots B hz hbound
  have ht := trace1 u f hhat hd hderiv
  obtain ⟨U, hU, hU0, hinit, hrepr, hpoint, hterm, hliminf⟩ := ht
  refine ⟨N, hN, u, f, b, hmono, hboundX, hgap, hcell, hqconv, hbar, hhat, hd, hb, heq, hderiv, ?_, ?_, ?_, ?_⟩
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_all_uniform_averages d.T d.T_pos
  · obtain ⟨B, hB⟩ := hsource
    exact ⟨B, fun j => hB epsilon he (N j) (hN j) (family (N j) (hN j)) (hfamily (N j) (hN j))⟩
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_affine_observation_ae d (N j) (hN j) (family (N j) (hN j)) v
    · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_observation_ae d u v
    · intro K
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_observation_weak d u _ hhat v K
  ·
    refine ⟨U, hU, hU0, hinit, hrepr, ?_, ?_, ?_, ?_, hterm, hliminf⟩
    · intro v t
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_scalar_limit_of_eq _ (hrepr v t) (hpoint v t)
    · intro v t
      have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_scalar_limit_of_eq _ (hrepr v t) (hpoint v t)
      exact hp.congr (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_primitive_zero d (N j) (hN j)
        (family (N j) (hN j)) (hfamily (N j) (hN j)).initial_eq v t)
    · intro v
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_ae_pairing_of_rep (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) _ _ (J v) _
        hU (fun t => hrepr v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    · intro v
      exact hterm (J v)

end Wiener.Resolutivity.Obstacle
end

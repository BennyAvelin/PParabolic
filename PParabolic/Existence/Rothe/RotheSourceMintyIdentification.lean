/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceMintyAveragedLimits
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeLimsup
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeTools
public import PParabolic.Existence.Rothe.RotheSourceTimeTransport
public import PParabolic.Existence.Rothe.RotheSubtypePairingInjective
public import PParabolic.Existence.Rothe.EulerCellSteps
import PParabolic.Existence.Rothe.Legacy.RothePairingLimsupCongruence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Minty identification for extracted source-time limits. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

set_option maxHeartbeats 1000000

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphAdd d).toSeminormedAddCommGroup inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphSpace d) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdPrimalLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdPrimalLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdGraphSpace d)
    ⟨p.q_one_lt.le⟩).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69IdDualSpace d) ⟨p.dual.q_one_lt.le⟩).toModule

private def rotheSourceMintyLimitStatement_t69 {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar) : Prop :=
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
   ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H)),
      let family := PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he;
      let traceFacts : Prop := (            StrictMono N ∧
            (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))‖ ≤ M) ∧
            Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
              PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
              J (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
              2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
            (∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
              PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
                PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) ∧
            Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) atTop
              (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
            f + b = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d ∧
            (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              tsupport φ ⊆ Ioo 0 d.T →
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
            (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
              (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
              (∀ j, ‖PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq d.T_pos (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
              Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq d.T_pos
                (show 0 < j + 1 by omega) g) atTop (𝓝 g)) ∧
            (∃ B : ℝ, ∀ j,
              (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
                ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val‖ ≤ B) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v) =
                inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0) (J v) +
                ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d (N j) (hN j) (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)) ∧
            (∀ v : d.V,
              (∀ j, (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v
                (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
                =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ
                  (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v))) ∧
              ((@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => inner ℝ (J (u t)) (J v))) ∧
              (∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
                Tendsto (fun j => K (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v
                  (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))))) atTop
                (𝓝 (K (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v u))))) ∧
              (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
              U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
              (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0 = 0) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), inner ℝ (U t) (J v) =
                ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v)) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d (N j) (hN j)
                  (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ v : d.V, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ (J (u t)) (J v)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
              (∀ v : d.V, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) (J v)) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) (J v)))) ∧
              (∀ w : d.H, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) w) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
              ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
                Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop);
      let Rv : d.X → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T;
      let Rd : d.XStar → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T;
      traceFacts → ∀ (u0 : d.X) (b0 : d.XStar),
        Rv u0 = u → Rd b0 = b → b0 = F u0 

private theorem rotheSourceMintyLimitProof_t69 {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F v).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (v.1 t)) :
    rotheSourceMintyLimitStatement_t69 hn d epsilon he F := by
  intro N hN u f b U family traceFacts Rv Rd htrace u0 b0 hru hrb
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  let _ : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let _ : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  let _ : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  let _ : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) ⟨p.dual.q_one_lt.le⟩
  let _ : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) ℝ inferInstance
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
  let _ : CompleteSpace d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let _ : TopologicalSpace.SeparableSpace d.V := (PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable d).2.some
  have hlim := PParabolic.Existence.Internal.Existence.Rothe.rothe_trace_diagonal_limsup hn d epsilon he N hN u f b U htrace
  have hdiag : limsup (fun j => ((PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d
      (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))
      (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j))) : ℝ) : EReal))
      atTop ≤ ((PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d u b : ℝ) : EReal) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_pairing_limsup_congr
      (fun (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
        (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) =>
          PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d v g)
      (fun (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
        (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) =>
          ∫ t, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingIntegral d)
      (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))
      (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))
      u b hlim

  have hbarWeak : ∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j))))
        atTop (𝓝 (L u)) := htrace.2.2.2.2.2.1
  have hbWeak : ∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j)
        (family (N j) (hN j)))) atTop (𝓝 (L b)) := htrace.2.2.2.2.2.2.2.2.1
  have hid : b = (@PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T)
      (F ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T) u)) :=
    @PParabolic.Existence.Internal.Existence.Rothe.rothe_source_minty_of_averaged_limits n p d epsilon he F hF N hN
      (fun j => family (N j) (hN j)) u b htrace.1 hbarWeak hbWeak hdiag
  have hlu : (@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T) u = u0 := by
    apply @PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeRestrictionLp_injective d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T
    exact (@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_restrict d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T u).trans hru.symm
  apply @PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeRestrictionLp_injective (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
  exact hrb.trans (hid.trans (congrArg (fun w : d.X => Rd (F w)) hlu))



theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_minty_limit_identification {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F v).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (v.1 t)) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
   ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H)),
      let family := PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he;
      let traceFacts : Prop := (            StrictMono N ∧
            (∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))‖ ≤ M) ∧
            Tendsto (fun j => lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
              PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val -
              J (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (N j) (hN j) (family (N j) (hN j)) t.val))
              2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) ∧
            (∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) +
              PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) =
                PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) ∧
            Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) atTop
              (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j)))) atTop (𝓝 (L u))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L f))) ∧
            (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
              Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)))) atTop (𝓝 (L b))) ∧
            f + b = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d ∧
            (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              tsupport φ ⊆ Ioo 0 d.T →
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
                -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
            (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
              (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
              (∀ j, ‖PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq d.T_pos (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
              Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp hq d.T_pos
                (show 0 < j + 1 by omega) g) atTop (𝓝 g)) ∧
            (∃ B : ℝ, ∀ j,
              (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
                ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val‖ ≤ B) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v) =
                inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0) (J v) +
                ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d (N j) (hN j) (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t)) ∧
            (∀ v : d.V,
              (∀ j, (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v
                (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
                =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ
                  (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v))) ∧
              ((@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => inner ℝ (J (u t)) (J v))) ∧
              (∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
                Tendsto (fun j => K (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v
                  (@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
                    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                    p d.T d.T_pos (N j) (show 0 < N j by have h := hN j; omega) (family (N j) (hN j))))) atTop
                (𝓝 (K (@PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation d.V d.H
                  (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
                  inferInstance inferInstance J p d.T v u))))) ∧
              (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
              U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
              (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) 0 = 0) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), inner ℝ (U t) (J v) =
                ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j) (family (N j) (hN j)) t.val) (J v)) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
                Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d (N j) (hN j)
                  (family (N j) (hN j)) τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) atTop
                  (𝓝 (∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t))) ∧
              (∀ v : d.V, (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ (J (u t)) (J v)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
                (fun t => ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
              (∀ v : d.V, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) (J v)) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) (J v)))) ∧
              (∀ w : d.H, Tendsto (fun j => inner ℝ (J (family (N j) (hN j) (Fin.last (N j)))) w) atTop
                (𝓝 (inner ℝ (U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) w))) ∧
              ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
                Filter.liminf (fun j => ((‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop);
      let Rv : d.X → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T;
      let Rd : d.XStar → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T;
      traceFacts → ∀ (u0 : d.X) (b0 : d.XStar),
        Rv u0 = u → Rd b0 = b → b0 = F u0 := by
  exact Wiener.Existence.Rothe.rotheSourceMintyLimitProof_t69 hn d epsilon he F hF

end Wiener.Existence.Rothe
end

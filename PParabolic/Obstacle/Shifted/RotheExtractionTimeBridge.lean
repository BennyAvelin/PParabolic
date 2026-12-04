/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTracesQ
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
import PParabolic.Obstacle.Shifted.EulerTimeTransport
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeDualNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheExtractionTimeBridgeStarSpace d).toModule



private theorem rothe_restriction_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (x : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T x : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => x t.val) := by
  exact Lp.coeFn_compMeasurePreserving x (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_restriction_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (x : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T x‖ = ‖x‖ := by
  exact (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)).norm_map x


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_bar_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (bar : d.X),
    (bar : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T bar = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d N hN u := by
  intro N hN u bar hbar
  apply Lp.ext
  have hr := @Wiener.Resolutivity.Obstacle.rothe_restriction_ae d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T bar
  have hb := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hbar
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp_ae d N hN u
  filter_upwards [hr, hb, hs] with t hr hb hs
  exact hr.trans (hb.trans hs.symm)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_hat_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (hat : d.X),
    (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((hat : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T hat =
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos N (by omega) u := by
  intro N hN u hat hhat
  let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  apply Lp.ext
  have hr := @Wiener.Resolutivity.Obstacle.rothe_restriction_ae d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T hat
  have hh := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hhat
  have ha := @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp_inclusion d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance J p d.T d.T_pos N (by omega) u
  filter_upwards [hr, hh, ha] with t hr hh ha
  apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_affine_source_eq d N hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact (congrArg J hr).trans (hh.trans (hp.symm.trans ha.symm))


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_b_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : Module ℝ (StrongDual ℝ d.V) := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d).toModule
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V) (b : d.XStar),
    (b : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T b =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN u := by
  intro epsilon he N hN u b hb
  apply @Lp.ext (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
  have hr := @Wiener.Resolutivity.Obstacle.rothe_restriction_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T b
  have hbt := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hb
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp_ae d epsilon he N hN u
  filter_upwards [hr, hbt, hs] with t hr hb hs
  exact hr.trans (hb.trans hs.symm)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_der_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    letI : Module ℝ (StrongDual ℝ d.V) := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (der : d.XStar),
    (der : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u →
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T der =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN u := by
  intro N hN u der hd
  apply @Lp.ext (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
  have hr := @Wiener.Resolutivity.Obstacle.rothe_restriction_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T der
  have hdt := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hd
  have hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u := by
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t)
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_deriv_ae d N hN u
  have hstepT := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hstep
  have hs := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp_ae d N hN u
  filter_upwards [hr, hdt, hstepT, hs] with t hr hd hstep hs
  exact hr.trans (hd.trans (hstep.trans hs.symm))


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_extraction_time_gap_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : Module ℝ d.V := (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
      (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
    (err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) →
    lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = ‖err‖ := by
  intro N hN u err herr
  let f : ℝ → d.H := fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)
  have hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerGap_memLp d N hN u
  obtain ⟨hfull, hnorm⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormTransport d.T 2 f hf
  have heq : hfull.toLp f = err := by
    apply Lp.ext
    exact hfull.coeFn_toLp.trans herr.symm
  have hnorm' : ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)‖ =
      lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]
  calc
    lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)‖ := hnorm'.symm
    _ = ‖hfull.toLp f‖ := hnorm.symm
    _ = ‖err‖ := congrArg norm heq


end Wiener.Resolutivity.Obstacle
end

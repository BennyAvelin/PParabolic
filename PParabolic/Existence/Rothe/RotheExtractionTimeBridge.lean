/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesAssembly
public import PParabolic.Existence.Rothe.RotheUniqueEuler
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.V :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeXStarSpace d).toModule

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_restriction_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ) (x : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T x : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => x t.val) := by
  exact Lp.coeFn_compMeasurePreserving x (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_restriction_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (x : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    ‖PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T x‖ = ‖x‖ := by
  exact (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T)).norm_map x

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_bar_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d
    letI : Module ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVModule d
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (bar : d.X),
      (bar : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d)
        (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d) p.q ⟨p.q_one_lt.le⟩ d.T bar =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN u := by
  intro N hN u bar hbar
  apply Lp.ext
  have hr := @PParabolic.Existence.Internal.Existence.Rothe.rothe_restriction_ae d.V (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d) p.q ⟨p.q_one_lt.le⟩ d.T bar
  have hb := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hbar
  have hs := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp_ae d N hN u
  filter_upwards [hr, hb, hs] with t hr hb hs
  exact hr.trans (hb.trans hs.symm)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_hat_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d
    letI : Module ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVModule d
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (hat : d.X),
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d)
        (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d) p.q ⟨p.q_one_lt.le⟩ d.T hat =
      @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d)
        (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d) p d.T d.T_pos N (by omega) u := by
  intro N hN u hat hhat
  let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  apply Lp.ext
  have hr := @PParabolic.Existence.Internal.Existence.Rothe.rothe_restriction_ae d.V (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d) p.q ⟨p.q_one_lt.le⟩ d.T hat
  have hh := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hhat
  have ha := @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp_inclusion d.V d.H
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d)
    inferInstance inferInstance J p d.T d.T_pos N (by omega) u
  filter_upwards [hr, hh, ha] with t hr hh ha
  apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hp := PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_source_eq d N hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact (congrArg J hr).trans (hh.trans (hp.symm.trans ha.symm))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_b_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d
    letI : Module ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVModule d
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d
    letI : Module ℝ (StrongDual ℝ d.V) :=
      (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d).toModule
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V) (b : d.XStar),
      (b : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d)
        p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T b =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN u := by
  intro epsilon he N hN u b hb
  apply @Lp.ext (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d)
  have hr := @PParabolic.Existence.Internal.Existence.Rothe.rothe_restriction_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T b
  have hbt := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hb
  have hs := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp_ae d epsilon he N hN u
  filter_upwards [hr, hbt, hs] with t hr hb hs
  exact hr.trans (hb.trans hs.symm)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_der_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d
    letI : Module ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVModule d
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d
    letI : Module ℝ (StrongDual ℝ d.V) :=
      (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d).toModule
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (der : d.XStar),
      (der : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u →
      @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d)
        p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T der = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN u := by
  intro N hN u der hd
  apply @Lp.ext (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d)
  have hr := @PParabolic.Existence.Internal.Existence.Rothe.rothe_restriction_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeDualSpace d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T der
  have hdt := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hd
  have hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u := by
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t =
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t)
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u
  have hstepT := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hstep
  have hs := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp_ae d N hN u
  filter_upwards [hr, hdt, hstepT, hs] with t hr hd hstep hs
  exact hr.trans (hd.trans (hstep.trans hs.symm))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_gap_norm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVAdd d
    letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVSpace d
    letI : Module ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionBridgeVModule d
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
      (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      (err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
          PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)) →
      lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = ‖err‖ := by
  intro N hN u err herr
  let f : ℝ → d.H := fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
    PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)
  have hfSub := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerGap_memLp d N hN u
  have hfSub' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    simpa [f, PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion] using hfSub
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      PParabolic.FunctionSpaces.timeMeasure d.T := by
    change Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      volume.restrict (Set.Ioo 0 d.T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hf : MemLp f 2 (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    rw [← hmap,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    exact hfSub'
  have hrestrict : PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp 2 d.T (hf.toLp f) =
      (hfSub'.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)) := by
    apply Lp.ext
    have hr := PParabolic.Existence.Internal.Existence.Rothe.rothe_restriction_ae 2 d.T (hf.toLp f)
    have hfull := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
      hf.coeFn_toLp
    have hfSub'' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := hfSub'
    have hsub := hfSub''.coeFn_toLp
    filter_upwards [hr, hfull, hsub] with t hr hfull hsub
    exact hr.trans (hfull.trans hsub.symm)
  have heq : hf.toLp f = err := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans herr.symm
  have hnorm' : ‖hfSub'.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)‖ =
      lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [Lp.norm_toLp, toReal_eLpNorm hfSub'.aestronglyMeasurable]
  calc
    lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        ‖hfSub'.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)‖ := hnorm'.symm
    _ = ‖PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp 2 d.T (hf.toLp f)‖ := by rw [hrestrict]
    _ = ‖hf.toLp f‖ := PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_restriction_norm 2 d.T (hf.toLp f)
    _ = ‖err‖ := congrArg norm heq

end Wiener.Existence.Rothe
end

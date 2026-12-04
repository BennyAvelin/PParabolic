/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesData
import PParabolic.Existence.Rothe.ShiftedObstacleEuler.Types
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Pairing and energy tools for the abstract Rothe trace argument. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators Wiener.Existence.Rothe
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphNorm {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphSpace {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphModule {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    Module ℝ d.V := d.V.module
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualNorm {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualSpace {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsPrimalLpNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphNorm p d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphNorm p d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphSpace p d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsPrimalLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsPrimalLpSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualLpNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualNorm p d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualNorm p d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualSpace p d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualLpSpace d).toModule

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceEvaluation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : d.V →L[ℝ] StrongDual ℝ d.V →L[ℝ] ℝ :=
  @ContinuousLinearMap.apply ℝ d.V ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphNorm p d).toSeminormedAddCommGroup
    inferInstance inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphSpace p d) inferInstance

noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ]
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ :=
  @ContinuousLinearMap.lpPairing (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) ℝ d.V
    (StrongDual ℝ d.V) ℝ inferInstance (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) p.q p.dual.q
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphNorm p d) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualNorm p d)
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphSpace p d) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualSpace p d)
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsFactQ p) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsFactDualQ p)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsHolder p) inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceEvaluation d)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingIntegral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
    PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d v g = ∫ t, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  exact @ContinuousLinearMap.lpPairing_eq_integral (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) ℝ d.V
    (StrongDual ℝ d.V) ℝ inferInstance (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) p.q p.dual.q
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphNorm p d) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualNorm p d)
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsGraphSpace p d) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsDualSpace p d)
    inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceEvaluation d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsFactQ p) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsFactDualQ p) (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceToolsHolder p)
    inferInstance inferInstance inferInstance v g

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceDCellPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    letI : NormedAddCommGroup d.V :=
      PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V :=
      PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k (u k.succ) =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2 -
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))) := by
  let J : d.V →L[ℝ] d.H :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hmap := J.map_sub (u k.succ) (u k.castSucc)
  have hinner : inner ℝ (J (u k.succ - u k.castSucc)) (J (u k.succ)) =
      ‖J (u k.succ)‖ ^ 2 - inner ℝ (J (u k.castSucc)) (J (u k.succ)) := by
    calc
      _ = inner ℝ (J (u k.succ) - J (u k.castSucc)) (J (u k.succ)) :=
        congrArg (fun z : d.H => inner ℝ z (J (u k.succ))) hmap
      _ = _ := by
        calc
          _ = inner ℝ (J (u k.succ)) (J (u k.succ)) -
              inner ℝ (J (u k.castSucc)) (J (u k.succ)) := inner_sub_left _ _ _
          _ = _ := by
            have hself := real_inner_self_eq_norm_sq (J (u k.succ))
            exact congrArg (fun z : ℝ => z -
              inner ℝ (J (u k.castSucc)) (J (u k.succ))) hself
  have hpivot := PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing d (J (u k.succ - u k.castSucc)) (u k.succ)
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k (u k.succ) =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (J (u k.succ - u k.castSucc)) (u k.succ) := by
      change (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (J (u k.succ - u k.castSucc)) (u k.succ) = _
      rfl
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        inner ℝ (J (u k.succ - u k.castSucc)) (J (u k.succ)) :=
      congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * z) hpivot
    _ = _ := congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * z) hinner

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceTelescoping {N : ℕ}
    (E : Fin (N + 1) → ℝ) (jump : Fin N → ℝ) :
    ∑ k : Fin N, (E k.succ - E k.castSucc + jump k) =
      E (Fin.last N) - E 0 + ∑ k : Fin N, jump k := by
  rw [Finset.sum_add_distrib]
  have hs' : (∑ k : Fin N, E k.succ) = (∑ k : Fin (N + 1), E k) - E 0 := by
    rw [Fin.sum_univ_succ E]
    ring
  have hc' : (∑ k : Fin N, E k.castSucc) =
      (∑ k : Fin (N + 1), E k) - E (Fin.last N) := by
    rw [Fin.sum_univ_castSucc E]
    ring
  rw [Finset.sum_sub_distrib, hs', hc']
  ring

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceFiniteStepEnergy {N : ℕ}
    (E : Fin (N + 1) → ℝ) (jump a : Fin N → ℝ) (tau : ℝ)
    (hE0 : E 0 = 0)
    (hcell : ∀ k : Fin N, tau * a k =
      (E k.succ - E k.castSucc + jump k) / 2)
    (hjump : 0 ≤ ∑ k : Fin N, jump k) :
    E (Fin.last N) / 2 ≤ tau * ∑ k : Fin N, a k := by
  have hsum : tau * ∑ k : Fin N, a k =
      (E (Fin.last N) - E 0 + ∑ k : Fin N, jump k) / 2 := by
    calc
      _ = ∑ k : Fin N, tau * a k := by rw [Finset.mul_sum]
      _ = ∑ k : Fin N, (E k.succ - E k.castSucc + jump k) / 2 :=
        Finset.sum_congr rfl (fun k _ => hcell k)
      _ = _ := by rw [← Finset.sum_div, PParabolic.Existence.Internal.Existence.Rothe.rotheTraceTelescoping]
  rw [hE0] at hsum
  rw [hsum]
  linarith

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceProfileEnergy {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : ℝ}
    (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (D : Fin N → StrongDual ℝ V) (u : Fin (N + 1) → V)
    (E : Fin (N + 1) → ℝ) (jump : Fin N → ℝ)
    (hE0 : E 0 = 0)
    (hcell : ∀ k : Fin N, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N * D k (u k.succ) =
      (E k.succ - E k.castSucc + jump k) / 2)
    (hjump : 0 ≤ ∑ k : Fin N, jump k) :
    E (Fin.last N) / 2 ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN (fun k => D k (u k.succ)) t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  have hInt : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN (fun k => D k (u k.succ)) t
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N * ∑ k : Fin N, D k (u k.succ) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile, smul_eq_mul]
  rw [hInt]
  exact PParabolic.Existence.Internal.Existence.Rothe.rotheTraceFiniteStepEnergy E jump (fun k => D k (u k.succ))
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N) hE0 hcell hjump

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_trace_diagonal_energy_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (knots : Fin (N + 1) → d.V)
    (hknotsZero : PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN knots 0 = 0) :
    (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (knots (Fin.last N))‖ ^ 2 : ℝ) / 2 ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN knots : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
          ((PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  let J : d.V →L[ℝ] d.H :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hJpath : J (knots 0) = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN knots 0 := by
    apply Lp.ext
    filter_upwards with x
    simp [J, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt, PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment]
    rfl
  have hz : J (knots 0) = 0 := by
    calc
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN knots 0 := hJpath
      _ = 0 := hknotsZero
  have hDrep :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN knots t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) t) := by
    change (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.T_pos hN
        (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) :
        PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] _
    exact (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN
      (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) p.dual.q).coeFn_toLp
  have hUrep :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => knots k.succ) t) := by
    change (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      (PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.T_pos hN (fun k => knots k.succ) :
        PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] _
    exact (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN
      (fun k => knots k.succ) p.q).coeFn_toLp
  have hPairProfile :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN knots t
        (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
        (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k (knots k.succ)) t) := by
    filter_upwards [hDrep, hUrep] with t hd hu
    calc
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN knots t (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t) =
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
            (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) t
            (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t) :=
        congrArg (fun g : StrongDual ℝ d.V => g
          (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t)) hd
      _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
            (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) t
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => knots k.succ) t) :=
        congrArg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) t) hu
      _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
            (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k (knots k.succ)) t := by
          simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  have hDProfileInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN knots t
        (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k (knots k.succ)) t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
    integral_congr_ae hPairProfile
  let E : Fin (N + 1) → ℝ := fun k => ‖J (knots k)‖ ^ 2
  let jump : Fin N → ℝ := fun k =>
    ‖J (knots k.succ) - J (knots k.castSucc)‖ ^ 2
  have hE0 : E 0 = 0 := by simp [E, hz]
  have hstep : PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N := by
    simp [PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep]
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    div_pos d.T_pos (by exact_mod_cast (show 0 < N by omega))
  have hcell (k : Fin N) :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N * PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k (knots k.succ) =
        (E k.succ - E k.castSucc + jump k) / 2 := by
    rw [← hstep, PParabolic.Existence.Internal.Existence.Rothe.rotheTraceDCellPairing]
    let x := J (knots k.succ)
    let y := J (knots k.castSucc)
    have hnorm := norm_sub_sq_real x y
    have hcomm := real_inner_comm x y
    field_simp [ne_of_gt htau]
    change (‖x‖ ^ 2 - inner ℝ y x) * 2 =
      ‖x‖ ^ 2 - ‖y‖ ^ 2 + ‖x - y‖ ^ 2
    rw [hcomm]
    nlinarith [hnorm]
  have hjump : 0 ≤ ∑ k : Fin N, jump k :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hprofile := PParabolic.Existence.Internal.Existence.Rothe.rotheTraceProfileEnergy d.T_pos
    (show 0 < N by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k) knots E jump hE0 hcell hjump
  calc
    (‖J (knots (Fin.last N))‖ ^ 2 : ℝ) / 2 = E (Fin.last N) / 2 := by simp [E]
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN knots k (knots k.succ)) t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hprofile
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN knots t (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d N hN knots t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hDProfileInt.symm

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceScalarLimsup (e q v : ℕ → ℝ) (Q V : ℝ)
    (hbound : ∀ j, e j ≤ q j - v j / 2)
    (hq : Tendsto q atTop (𝓝 Q))
    (hv : (V : EReal) ≤ liminf (fun j => (v j : EReal)) atTop) :
    limsup (fun j => (e j : EReal)) atTop ≤ ((Q - V / 2 : ℝ) : EReal) := by
  apply (Filter.limsup_le_iff).2
  intro y hy
  obtain ⟨r, hr, hry⟩ := EReal.exists_between_coe_real hy
  have hgap : Q - V / 2 < r := EReal.coe_lt_coe_iff.mp hr
  let eps : ℝ := (r - (Q - V / 2)) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hq' : ∀ᶠ j in atTop, q j < Q + eps / 2 :=
    hq.eventually_lt_const (by linarith)
  have hv' : ∀ᶠ j in atTop, V - eps < v j := by
    have hv'' : ((V - eps : ℝ) : EReal) < liminf (fun j => (v j : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hv
    filter_upwards [Filter.eventually_lt_of_lt_liminf hv''] with j hj
    exact EReal.coe_lt_coe_iff.mp hj
  filter_upwards [hq', hv'] with j hqj hvj
  have he : e j < r := by dsimp [eps] at *; linarith [hbound j]
  exact lt_trans (EReal.coe_lt_coe_iff.mpr he) hry

end Wiener.Existence.Rothe
end

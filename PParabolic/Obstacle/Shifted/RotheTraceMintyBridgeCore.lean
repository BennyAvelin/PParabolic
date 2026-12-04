/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.RotheTracesQ
import PParabolic.Existence.Rothe.Legacy.RothePairObservation
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeTools
import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeEnergy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

private theorem rotheTracePairingAddIdentity
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y →L[ℝ] ℝ) (I : X → Y → ℝ)
    (hP : ∀ x y, P x y = I x y) (u : X) (f b : Y) :
    I u (f + b) = I u f + I u b := by
  calc
    I u (f + b) = P u (f + b) := (hP u (f + b)).symm
    _ = P u f + P u b := (P u).map_add f b
    _ = I u f + I u b := by rw [hP, hP]

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreGraphNorm (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreGraphSpace (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreComplete (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    CompleteSpace d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreGraphModule (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.V := d.V.module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreDualNorm (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreDualSpace (n : ℕ) (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCorePrimalLpNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCorePrimalLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCorePrimalLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCorePrimalLpSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreDualLpNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreDualLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    ℝ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreDualLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceCoreDualLpSpace d).toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_diagonal_core {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
    (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (hcellEquation : ∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) +
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) =
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j))
    (hq : Tendsto (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)))
    (hbarWeak : ∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)))) atTop (𝓝 (L u)))
    (hfb : f + b = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hUzero : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hknotsZero : ∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (N j) (hN j)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) 0 = 0)
    (hterminalLiminf : ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
      Filter.liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop) :
    Filter.limsup (fun j => (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) :
          PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
        ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) :
            PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) : ℝ) : EReal)) atTop ≤
        (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) : ℝ) : EReal) := by
  let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let family := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he
  let P : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ]
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceLpPairingMap d
  have hP (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
      P v g = ∫ t, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceLpPairingIntegral d v g
  let qPairSeq : ℕ → ℝ := fun j =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let dPairSeq : ℕ → ℝ := fun j =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let bPairSeq : ℕ → ℝ := fun j =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
      ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let terminalSeq : ℕ → ℝ := fun j =>
    ‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2
  let Q : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let V : ℝ := ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2
  have hqPair := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) p.q p.dual.q
    (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j))) u
    (fun j => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d)
    (Or.inr ⟨hbarWeak, hq⟩)
  have hqPairSeq : Tendsto qPairSeq atTop (𝓝 Q) := by
    simpa only [qPairSeq, Q] using hqPair
  have hQvalue : Q =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    have hadd := Wiener.Resolutivity.Obstacle.rotheTracePairingAddIdentity P
      (fun v g => ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      hP u f b
    calc
      Q = P u (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQRestricted d) := (hP u _).symm
      _ = P u (f + b) := congrArg (P u) hfb.symm
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (f + b) t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hP u (f + b)
      _ = _ := hadd
  have hBalance (j : ℕ) : qPairSeq j = dPairSeq j + bPairSeq j := by
    let bar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j))
    let dstep := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j))
    let bstep := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j))
    let qstep := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (N j) (hN j)
    let I : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →
        Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) → ℝ :=
      fun v g => ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
    have hadd := Wiener.Resolutivity.Obstacle.rotheTracePairingAddIdentity P I hP bar dstep bstep
    have hcell : qstep = dstep + bstep := by
      simpa only [qstep, dstep, bstep, family] using (hcellEquation j).symm
    calc
      qPairSeq j = P bar qstep := (hP bar qstep).symm
      _ = P bar (dstep + bstep) := congrArg (P bar) hcell
      _ = I bar (dstep + bstep) := hP bar (dstep + bstep)
      _ = I bar dstep + I bar bstep := hadd
      _ = dPairSeq j + bPairSeq j := rfl
  have hDlower (j : ℕ) : terminalSeq j / 2 ≤ dPairSeq j := by
    change (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) / 2 ≤ _
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_diagonal_energy_lower d (N j) (hN j)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) (hknotsZero j)
  have hbound (j : ℕ) : bPairSeq j ≤ qPairSeq j - terminalSeq j / 2 := by
    have hb := hBalance j
    have hd := hDlower j
    linarith
  have henergy := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_trace_source_energy_identity J d.T_pos
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u t) (fun t => f t)
    (Lp.memLp u) (Lp.memLp f) U hderiv hUae hUzero
  have hfvalue : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = V / 2 := by
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 / 2
    calc
      _ = (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 := henergy
      _ = _ := by ring
  have hV : (V : EReal) ≤ liminf (fun j => (terminalSeq j : EReal)) atTop := by
    change ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
      liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop
    exact hterminalLiminf
  have hQsplit : Q = V / 2 + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    calc
      Q = (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hQvalue
      _ = V / 2 + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
        congrArg (fun z : ℝ => z + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) hfvalue
  have hQminus : Q - V / 2 = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    rw [hQsplit]
    ring
  have hlim := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheTraceScalarLimsup bPairSeq qPairSeq terminalSeq Q V
    hbound hqPairSeq hV
  rw [hQminus] at hlim
  simpa only [bPairSeq] using hlim
end Wiener.Resolutivity.Obstacle
end

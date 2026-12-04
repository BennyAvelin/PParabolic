/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeTools
public import PParabolic.Existence.Rothe.RotheTracesQ
public import PParabolic.Existence.Rothe.RotheUniqueEuler
public import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Energy and diagonal limsup bridges for the abstract Rothe evolution data. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTracePairingAddIdentity
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y →L[ℝ] ℝ) (I : X → Y → ℝ)
    (hP : ∀ x y, P x y = I x y) (u : X) (f b : Y) :
    I u (f + b) = I u f + I u b := by
  calc
    I u (f + b) = P u (f + b) := (hP u (f + b)).symm
    _ = P u f + P u b := (P u).map_add f b
    _ = I u f + I u b := by rw [hP, hP]

/-- The source energy identity, separated from the fixed-operator compatibility module. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_trace_source_energy_identity
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : PParabolic.Exponent} {T : ℝ} (J : V →L[ℝ] H) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Evolution.Time 0 T → V) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H))
    (hderiv : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (J (u t)) (J v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => J (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hUzero : U (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0) :
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T =
      (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 := by
  obtain ⟨W, hW, _⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent J hT hu hf hderiv
  have hWU : W = U :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT W U (hW.1.symm.trans hUae)
  have henergy0 := hW.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT) hT.le
  rw [hWU, hUzero] at henergy0
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = univ := by
    ext t
    simp only [Set.mem_univ, iff_true, PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, mem_ofPred_eq,
      PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
    exact ⟨t.property.1, t.property.2.le⟩
  have hm : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hs, Measure.restrict_univ]
  rw [hm] at henergy0
  calc
    _ = (1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2 := henergy0.symm
    _ = _ := by simp

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreGraphNorm {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreGraphSpace {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreComplete {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    CompleteSpace d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreGraphModule {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    Module ℝ d.V := d.V.module
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreDualNorm {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreDualSpace {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCorePrimalLpNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCorePrimalLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCorePrimalLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCorePrimalLpSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreDualLpNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreDualLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreDualLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheTraceCoreDualLpSpace d).toModule

set_option maxHeartbeats 1000000 in
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_trace_diagonal_core {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
    (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (f b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (hcellEquation : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) +
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) =
            PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j))
    (hq : Tendsto (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) atTop
      (𝓝 (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)))
    (hbarWeak : ∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j)
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)))) atTop (𝓝 (L u)))
    (hfb : f + b = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)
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
    (hknotsZero : ∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (N j) (hN j)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) 0 = 0)
    (hterminalLiminf : ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 : ℝ) : EReal) ≤
      Filter.liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop) :
    Filter.limsup (fun j => (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j)
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) :
          PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
        ((PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) :
            PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) : ℝ) : EReal)) atTop ≤
        (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) : ℝ) : EReal) := by
  let J : d.V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let family := PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he
  let P : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ]
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d
  have hP (v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (g : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :
      P v g = ∫ t, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingIntegral d v g
  let qPairSeq : ℕ → ℝ := fun j =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
      ((PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let dPairSeq : ℕ → ℝ := fun j =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
      ((PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let bPairSeq : ℕ → ℝ := fun j =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t
      ((PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j)) : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let terminalSeq : ℕ → ℝ := fun j =>
    ‖J (family (N j) (hN j) (Fin.last (N j)))‖ ^ 2
  let Q : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
  let V : ℝ := ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2
  have hqPair := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) p.q p.dual.q
    (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j))) u
    (fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)) (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d)
    (Or.inr ⟨hbarWeak, hq⟩)
  have hqPairSeq : Tendsto qPairSeq atTop (𝓝 Q) := by
    simpa only [qPairSeq, Q] using hqPair
  have hQvalue : Q =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, b t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    have hadd := PParabolic.Existence.Internal.Existence.Rothe.rotheTracePairingAddIdentity P
      (fun v g => ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
      hP u f b
    calc
      Q = P u (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d) := (hP u _).symm
      _ = P u (f + b) := congrArg (P u) hfb.symm
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (f + b) t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hP u (f + b)
      _ = _ := hadd
  have hBalance (j : ℕ) : qPairSeq j = dPairSeq j + bPairSeq j := by
    let bar := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (family (N j) (hN j))
    let dstep := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (N j) (hN j) (family (N j) (hN j))
    let bstep := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (family (N j) (hN j))
    let qstep := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (N j) (hN j)
    let I : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →
        Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) → ℝ :=
      fun v g => ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, g t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T
    have hadd := PParabolic.Existence.Internal.Existence.Rothe.rotheTracePairingAddIdentity P I hP bar dstep bstep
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
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) / 2 ≤ _
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_trace_diagonal_energy_lower d (N j) (hN j)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j)) (hknotsZero j)
  have hbound (j : ℕ) : bPairSeq j ≤ qPairSeq j - terminalSeq j / 2 := by
    have hb := hBalance j
    have hd := hDlower j
    linarith
  have henergy := PParabolic.Existence.Internal.Existence.Rothe.rothe_trace_source_energy_identity J d.T_pos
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
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (N j) (hN j) (Fin.last (N j)))‖ ^ 2 : ℝ) : EReal)) atTop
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
  have hlim := PParabolic.Existence.Internal.Existence.Rothe.rotheTraceScalarLimsup bPairSeq qPairSeq terminalSeq Q V
    hbound hqPairSeq hV
  rw [hQminus] at hlim
  simpa only [bPairSeq] using hlim
end Wiener.Existence.Rothe
end

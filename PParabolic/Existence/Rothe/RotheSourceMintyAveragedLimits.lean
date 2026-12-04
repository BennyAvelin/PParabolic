/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceSubtypeOperator
public import PParabolic.Existence.Rothe.RotheSubtypePairingInjective
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeTools
public import PParabolic.Existence.Rothe.RotheSourceTimeTransport
public import PParabolic.Existence.Rothe.RotheTracesBase
public import PParabolic.Existence.Rothe.RotheTracesData
public import PParabolic.Existence.Rothe.RotheTracesQ
public import PParabolic.Existence.Rothe.RotheTracesAssembly
public import PParabolic.Existence.Rothe.RotheAffineObservationAE
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.Types
import PParabolic.Existence.Rothe.Legacy.RotheAveragingMinty
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Minty identification from the averaged Euler pairings. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

set_option maxHeartbeats 1000000

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgFactQ (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgFactDualQ (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphAdd d).toSeminormedAddCommGroup inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphSpace d) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgPrimalLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ (StrongDual ℝ d.V) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgPrimalLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgGraphSpace d)
    ⟨p.q_one_lt.le⟩).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheT69AvgDualSpace d) ⟨p.dual.q_one_lt.le⟩).toModule

private def rotheMintyAveragedLimitsStatement_t69 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar) : Prop :=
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
    letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ⟨p.dual.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    letI : Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ⟨p.q_one_lt.le⟩).toModule
    letI : Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩).toModule
    ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (knots : ∀ j, Fin (N j + 1) → d.V)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      let un : ℕ → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (knots j);
      let bn : ℕ → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (knots j);
      StrictMono N →
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (un j)) atTop (𝓝 (L u))) →
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (bn j)) atTop (𝓝 (L b))) →
      limsup (fun j => ((PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (un j) (bn j) : ℝ) : EReal)) atTop ≤
        ((PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d u b : ℝ) : EReal) →
      b = (@PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T)
        (F ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p.q ⟨p.q_one_lt.le⟩ d.T) u))

private theorem rotheMintyAveragedLimitsProof_t69 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F v).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (v.1 t)) :
    rotheMintyAveragedLimitsStatement_t69 d epsilon he F := by
  intro N hN knots u b un bn hstrict hu hb hlim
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
  let hPackage := PParabolic.Existence.Internal.Existence.Rothe.exists_rothe_source_subtype_operator d epsilon he F hF
  let Fs : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := Classical.choose hPackage
  have hFs := (Classical.choose_spec hPackage).1
  have hc := (Classical.choose_spec hPackage).2.1
  have hm := (Classical.choose_spec hPackage).2.2
  let P : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ]
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ := PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d
  have hsigma : StrictMono (fun j => N j-1) := by
    intro i j hij
    have hs := hstrict hij
    have hi := hN i
    have hj := hN j
    change N i-1 < N j-1
    omega
  have hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T (N j)) atTop (𝓝 0) := by
    have h := (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ 0 d.T).comp hsigma.tendsto_atTop
    have heq : (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T (N j-1+1)) =
        (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T (N j)) := by
      funext j
      have hn := hN j
      congr 1
      omega
    exact heq ▸ h
  have hinj : ∀ a c : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
      (∀ v : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T), P v a = P v c) → a = c :=
    PParabolic.Existence.Internal.Existence.Rothe.rothe_subtype_pairing_injective d
  have hid : b = Fs u := by
    apply @PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_minty_from_time_averages d.V (StrongDual ℝ d.V)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
      inferInstance p.q p.dual.q ⟨p.q_one_lt.le⟩ ⟨p.dual.q_one_lt.le⟩
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top d.T d.T_pos
      P hinj Fs hc N hN hmesh un bn u b hu hb
    · intro v j
      exact hm (N j) (hN j) (knots j) v
    · exact hlim
  exact hid.trans (hFs u)


theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_minty_of_averaged_limits {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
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
    letI : NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ⟨p.dual.q_one_lt.le⟩
    letI : NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩
    letI : Module ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        ⟨p.q_one_lt.le⟩).toModule
    letI : Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
      (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) ⟨p.dual.q_one_lt.le⟩).toModule
    ∀ (N : ℕ → ℕ) (hN : ∀ j, 1 ≤ N j)
      (knots : ∀ j, Fin (N j + 1) → d.V)
      (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
      (b : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)),
      let un : ℕ → Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBarStepLp d (N j) (hN j) (knots j);
      let bn : ℕ → Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        fun j => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (N j) (hN j) (knots j);
      StrictMono N →
      (∀ L : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (un j)) atTop (𝓝 (L u))) →
      (∀ L : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) →L[ℝ] ℝ,
        Tendsto (fun j => L (bn j)) atTop (𝓝 (L b))) →
      limsup (fun j => ((PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d (un j) (bn j) : ℝ) : EReal)) atTop ≤
        ((PParabolic.Existence.Internal.Existence.Rothe.rotheTraceLpPairingMap d u b : ℝ) : EReal) →
      b = (@PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T)
        (F ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          p.q ⟨p.q_one_lt.le⟩ d.T) u)) := by
  exact Wiener.Existence.Rothe.rotheMintyAveragedLimitsProof_t69 d epsilon he F hF

end Wiener.Existence.Rothe
end

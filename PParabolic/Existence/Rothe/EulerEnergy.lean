/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformEnergyMaster
public import PParabolic.Existence.Rothe.EulerUniformEnergyBounds
public import PParabolic.Existence.Rothe.EulerJointFieldIntegrability
public import PParabolic.Existence.Rothe.EulerSourceNormIdentities
public import PParabolic.Existence.Rothe.EulerSourceDualNorms
public import PParabolic.Existence.Rothe.EulerBarDualBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Energy, interpolation, and common budgets for one abstract Euler family. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 100000

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup0 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp K B C epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
    d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  (u 0 = 0 ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B)) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
    (∀ j : Fin (N+1), PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
    (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤ W ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val =
        j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))))

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp K B C D E F : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
    d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ W ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ D * (d.T + W) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ E * (d.T + W) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
          F * (d.T + W)) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference d
          (PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t)) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup2 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp K B C G J : ℝ) (epsilon : ℝ) (_he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
    d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  ((∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) +
        G * (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
          (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
            (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)‖ ≤ W ^ (1 / p.val)) ∧
    (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        j (f t.val) = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) ∧
    MemLp (fun y => PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ∧
    (∫ y, ‖PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
      ∂PParabolic.Existence.Rothe.productMeasure d) ≤ J * (d.T + W) ∧
    MemLp (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Rothe.productMeasure d) ∧
    eLpNorm (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Rothe.productMeasure d) ≤
      eLpNorm (d.coefficient) ∞ (PParabolic.Existence.Rothe.productMeasure d) ∧
    (∀ (y : PParabolic.Space n × ℝ) (s : ℝ), |PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s| ≤ d.coefficient y))

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup3 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (K B : ℝ) (epsilon : ℝ) (_he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val - j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * ∑ k : Fin N, ‖j (u k.succ) - j (u k.castSucc)‖ ^ 2) ∧
    ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val - j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * (2 * (d.T * (B + K)))))

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup4 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) : Prop :=
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  ((∀ k : Fin N, 2 * inner ℝ (j (u k.succ) - j (u k.castSucc)) (j (u k.succ)) =
      ‖j (u k.succ)‖ ^ 2 - ‖j (u k.castSucc)‖ ^ 2 +
        ‖j (u k.succ) - j (u k.castSucc)‖ ^ 2) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)))

def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup5 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (cp K B C D F : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
    d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  ((∀ (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
      MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
        r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
    (∀ (f : ℝ → StrongDual ℝ d.V), Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
    (∀ (f : ℝ → StrongDual ℝ d.V), MemLp f ∞ (PParabolic.FunctionSpaces.timeMeasure d.T) →
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
        ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))‖ ≤
        (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
    (∃ hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hd.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u)‖ ≤
        ((2 : ℝ) ^ p.conjugate *
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
            F * (d.T + W))) ^ (1 / p.conjugate)))

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup3_proved {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (K B epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hjump : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K)) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup3 d K B epsilon he N hN u := by
  dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup3]
  exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerSourceInterpolationIdentity d N hN u,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourceInterpolationBound d N hN u _ hjump⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup4_proved {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup4 d epsilon he N hN u := by
  dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup4]
  constructor
  · intro k
    have h := PParabolic.Existence.Internal.Existence.Rothe.eulerHilbertEnergyIdentity
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.castSucc))
    linarith only [h]
  · intro k
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellEquationPairingSource d epsilon he N hN u k (hstep k)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup5_proved {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp K B C D F epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hP : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
          d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))))
    (hderiv : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        (2 : ℝ) ^ p.conjugate *
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
            F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))))) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup5 d cp K B C D F epsilon he N hN u := by
  dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup5]
  exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_norm_contraction d N hN, PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_L1_contraction d N hN,
    PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_Linf_contraction d N hN,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePAtBarXStarBound d epsilon he N hN u _ hP,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourceDStepXStarBound d N hN u _ hderiv⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyHat_proved {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (W : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hhatbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ W) :
    ∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (f t.val) = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val) := by
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHatXNormFromSubtype n p d N hN u W hhatbound
  rcases h with ⟨f, hf, heq, hnorm⟩
  refine ⟨f, hf, heq, ?_, hnorm⟩
  intro t
  rw [heq t, PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup2_proved {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (cp K B C G J epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (hJ : 0 ≤ J)
    (habs : ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d v N hN k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) +
          G * (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
            (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                  (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
              (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                  (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
            ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hflux : ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.RotheData.fullF d y
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Rothe.productMeasure d) ≤
        J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val))
    (hgraph : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
      C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))
    (hhatbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup2 d cp K B C G J epsilon he N hN u := by
  dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup2]
  have hflux' := hflux N hN u
  have hsum : d.T + (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
      d.T + C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    linarith only [hgraph]
  have hfluxBound := hflux'.trans (mul_le_mul_of_nonneg_left hsum hJ)
  exact ⟨(fun k => habs (u k.succ) N hN k),
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarXNormFromBudget d N hN u _ hgraph,
    PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyHat_proved d _ N hN u hhatbound,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourceFluxProduct_memLp d N hN u, hfluxBound,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePenaltyProduct_memLp d epsilon he N hN u,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePenaltyProduct_uniform d epsilon he N hN u,
    PParabolic.Existence.Internal.Existence.Rothe.eulerBetaAbsBound d epsilon he⟩

set_option maxHeartbeats 50000000 in
/-- One abstract Euler family has common energy, graph, flux, derivative, and
interpolation-error budgets. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyNode {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    let cp := d.c;
    ∃ K B C D E F G J Z : ℝ,
      0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧ 0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ Z ∧
      (2 < p.val → ∀ v : d.V,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          Z * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖) ∧
      let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
      let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N+1) → d.V, (u 0 = 0 ∧
          (∀ k : Fin N,
          PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) ∧
          (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
          PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) ≤
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ((PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * (d.C * d.B))) +
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
          (∀ j, PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
          (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤ W ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
            PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
            p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val =
              j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
                (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))) ∧
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ W ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ D * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ E * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              (2 : ℝ) ^ p.conjugate *
                ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                  PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W)) ∧
          (∀ t : Set.Ioc (0 : ℝ) d.T,
            PParabolic.Existence.Internal.Existence.Rothe.eulerDSource d N hN u t =
              PParabolic.Existence.Internal.Existence.Rothe.eulerDualDifference d (PParabolic.Existence.Internal.Existence.Rothe.eulerPSource d N hN
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                  (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) t)
                (PParabolic.Existence.Internal.Existence.Rothe.eulerBSource d epsilon he N hN u t)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        ((∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
          PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ)‖ ^ p.val) + G *
            (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
              (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
                (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
              ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
          (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
            ‖hb.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)‖ ≤ W ^ (1 / p.val)) ∧
          (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
            (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
                (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              j (f t.val) = PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) ∧
            ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) ∧
          MemLp (fun y => PParabolic.RotheData.fullF d y
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1))
            p.dual.q (PParabolic.Existence.Rothe.productMeasure d) ∧
          (∫ y, ‖PParabolic.RotheData.fullF d y
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
            ∂PParabolic.Existence.Rothe.productMeasure d) ≤ J * (d.T + W) ∧
          MemLp (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y))
            ∞ (PParabolic.Existence.Rothe.productMeasure d) ∧
          eLpNorm (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y))
            ∞ (PParabolic.Existence.Rothe.productMeasure d) ≤ eLpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) ∧
          (∀ (y : PParabolic.Space n × ℝ) (s : ℝ),
            |PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s| ≤ d.coefficient y)) ∧
        (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val - j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * ∑ k : Fin N,
              ‖j (u k.succ) - j (u k.castSucc)‖ ^ 2) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val - j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * (2 * (d.T * (B + K))))) ∧
        ((∀ k : Fin N, 2 * inner ℝ (j (u k.succ) - j (u k.castSucc)) (j (u k.succ)) =
            ‖j (u k.succ)‖ ^ 2 - ‖j (u k.castSucc)‖ ^ 2 +
              ‖j (u k.succ) - j (u k.castSucc)‖ ^ 2) ∧
          (∀ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy d N u k +
            (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
              PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T))) ∧
        ((∀ (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
          MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
            r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
              (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
          (∀ (f : ℝ → StrongDual ℝ d.V), Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T) →
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              ‖PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ (f : ℝ → StrongDual ℝ d.V), MemLp f ∞ (PParabolic.FunctionSpaces.timeMeasure d.T) →
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val)
              ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
              (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
          (∃ hb : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))
              p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
            ‖hb.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))‖ ≤
                (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
          (∃ hd : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
            ‖hd.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u)‖ ≤
              ((2 : ℝ) ^ p.conjugate *
                ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
                  PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm d t.val ^ p.conjugate
                    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^
                  (1 / p.conjugate))) := by
  obtain ⟨cp, Cp, K, B, C, D, E, F, G, J, Z,
    hcpEq, hCpEq, hcp, hCp, hK, hB, hC, hD, hE, hF, hG, hJ, hZ,
    hload, hflux, hfinite, hfamily⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformEnergyMaster d
  refine ⟨K, B, C, D, E, F, G, J, Z,
    hK, hB, hC, hD, hE, hF, hG, hJ, hZ, hfinite, ?_⟩
  dsimp only
  intro epsilon he N hN
  obtain ⟨s, hbarBound, hhatBound⟩ := hfamily epsilon he N hN
  let u := s.u
  have hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k := s.step
  have hload' : ∀ (v : d.V) (N' : ℕ) (hN' : 1 ≤ N') (k : Fin N'),
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d v N' hN' k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N' hN' * (d.c / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) +
          G * (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N' hN' k,
            (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                  (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
              (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                  (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
            ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    intro v N' hN' k
    simpa only [hcpEq] using hload v N' hN' k
  have hgraph : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
      C * ((d.T * (B + K)) / (d.c / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    simpa only [hcpEq] using s.graphPowerBudget
  have hhat : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * ((d.T * (B + K)) / (d.c / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    simpa only [hcpEq] using s.affineEnergy
  have hg0 : PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup0 d d.c K B C epsilon he N hN u := by
    dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup0]
    refine ⟨s.initial, hstep, ?_, s.knotBudget, s.jumpBudget,
      ?_, hgraph, s.barMemLp, s.affineMemLp, s.hatPath⟩
    · intro k
      simpa only [PParabolic.Existence.Internal.Existence.Rothe.eulerCellBackground_eq, hcpEq] using s.cellEstimate k
    · simpa only [hcpEq] using s.gradientBudget
  have hg1 : PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup1 d d.c K B C D E F epsilon he N hN u := by
    dsimp only [PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup1]
    exact ⟨hhat, (by simpa only [hcpEq] using s.pDualBudget),
      (by simpa only [hcpEq] using s.bDualBudget),
      (by simpa only [hcpEq] using s.derivativeBudget),
      s.derivativeIdentity, hbarBound, hhatBound⟩
  have hg2 := PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup2_proved d d.c K B C G J epsilon he N hN u hJ
    hload' (by
      intro N' hN' u'
      simpa only [hcpEq] using hflux N' hN' u') hgraph hhat
  have hg3 := PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup3_proved d K B epsilon he N hN u s.jumpBudget
  have hg4 := PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup4_proved d epsilon he N hN u hstep
  have hg5 := PParabolic.Existence.Internal.Existence.Rothe.eulerAssemblyGroup5_proved d d.c K B C D F epsilon he N hN u
    (by simpa only [hcpEq] using s.pDualBudget)
    (by simpa only [hcpEq] using s.derivativeBudget)
  refine ⟨u, ?_⟩
  exact ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩

end Wiener.Existence.Rothe
end

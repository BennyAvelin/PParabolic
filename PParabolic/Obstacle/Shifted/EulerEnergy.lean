/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Obstacle.Shifted.EulerUniformEnergyMaster
import PParabolic.Obstacle.Shifted.EulerUniformControls
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Obstacle.Shifted.EulerProductFields
import PParabolic.Obstacle.Shifted.EulerSourceNorms
import PParabolic.Obstacle.Shifted.EulerSourceDualNorms
import PParabolic.Obstacle.Shifted.EulerDualProviders
import PParabolic.Obstacle.Shifted.EulerFiniteVolume
import PParabolic.Obstacle.Shifted.EulerSourceProviders
import PParabolic.Obstacle.Shifted.EulerHTimeBounds
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFinalGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFinalGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFinalDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFinalDualNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

private def eulerAssemblyGroup0 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (cp : ℝ) (Cp : ℝ) (K : ℝ) (B : ℝ) (C : ℝ) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  (u 0 = 0 ∧
          (∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
          (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
          (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
          (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          W ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val =
            j
              (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))))

private def eulerAssemblyGroup1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (cp : ℝ) (K : ℝ) (B : ℝ) (C : ℝ) (D : ℝ) (E : ℝ) (F : ℝ) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          W ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          D * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          E * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          (2 : ℝ) ^ p.conjugate *
            ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F *
              (d.T + W)) ∧
          (∀ t : Set.Ioc (0 : ℝ) d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖j (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))

private def eulerAssemblyGroup2 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (cp : ℝ) (K : ℝ) (B : ℝ) (C : ℝ) (G : ℝ) (J : ℝ) (epsilon : ℝ) (_he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  ((∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) + G *
            (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
              (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
                (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
                  (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
          (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          ‖hb.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)‖ ≤ (W) ^ (1 / p.val)) ∧
          (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            j (f t.val) =
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val) ∧
          ‖hf.toLp f‖ ≤ (W) ^ (1 / p.val)) ∧
          MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))
            p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ J * (d.T + W) ∧
          MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          eLpNorm (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
          eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          (∀ (y : PParabolic.Space n × ℝ) (s : ℝ), |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y))

private def eulerAssemblyGroup3 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (K : ℝ) (B : ℝ) (_epsilon : ℝ) (_he : 0 < _epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
            j
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * ∑ k : Fin N,
            ‖j (u k.succ) -
              j (u k.castSucc)‖ ^ 2) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
            j
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * (2 * (d.T * (B + K)))))

private def eulerAssemblyGroup4 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)  (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  ((∀ k : Fin N,
          2 * inner ℝ (j (u k.succ) -
            j (u k.castSucc))
            (j (u k.succ)) =
          ‖j (u k.succ)‖ ^ 2 -
          ‖j (u k.castSucc)‖ ^ 2 +
          ‖j (u k.succ) -
            j (u k.castSucc)‖ ^ 2) ∧
          (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t
              (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)))

private def eulerAssemblyGroup5 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (cp : ℝ) (K : ℝ) (B : ℝ) (C : ℝ) (D : ℝ) (F : ℝ) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  ((∀ (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
          MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
            r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
          (∀ (f : ℝ → StrongDual ℝ d.V), Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T) →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val‖
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ (f : ℝ → StrongDual ℝ d.V), MemLp f ∞ (PParabolic.FunctionSpaces.timeMeasure d.T) →
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
            ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
            (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
          (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
          p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          ‖hb.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))‖ ≤
            (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
          (∃ hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          ‖hd.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)‖ ≤ ((2 : ℝ) ^ p.conjugate * ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate)))

private theorem eulerAssemblyGroup3_proved {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (K B epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hjump : (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K)) :
    eulerAssemblyGroup3 d K B epsilon he N hN u := by
  dsimp only [eulerAssemblyGroup3]
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceInterpolationIdentity d N hN u,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceInterpolationBound d N hN u _ hjump⟩

private theorem eulerAssemblyGroup4_proved {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) :
    eulerAssemblyGroup4 d epsilon he N hN u := by
  dsimp only [eulerAssemblyGroup4]
  constructor
  · intro k
    have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHilbertEnergyIdentity
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc))
    linarith only [h]
  · intro k
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellEnergyIdentity d epsilon he N hN u k (hstep k)


private theorem eulerAssemblyGroup5_proved {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp K B C D F epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hP : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))))
    (hderiv : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      (2 : ℝ) ^ p.conjugate * ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
          d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))))) :
    eulerAssemblyGroup5 d cp K B C D F epsilon he N hN u := by
  dsimp only [eulerAssemblyGroup5]
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_norm_contraction d N hN, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_L1_contraction d N hN,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_Linf_contraction d N hN,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePAtBarXStarBound d epsilon he N hN u _ hP,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDStepXStarBound d N hN u _ hderiv⟩


private theorem eulerAssemblyHat_proved {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hhatbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ W) :
    ∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (f t.val) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val) := by
  have h := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceHatXNormFromSubtype n p d N hN u W hhatbound
  cases h with
  | intro f hf =>
    cases hf with
    | intro hf hrest =>
      have heq := hrest.1
      have hnorm := hrest.2
      refine ⟨f, hf, heq, ?_, hnorm⟩
      intro t
      rw [heq t, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u t]

private theorem eulerAssemblyGroup2_proved {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp K B C G J epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hJ : 0 ≤ J)
    (habs : ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d v N hN k ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) + G *
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
            (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
              (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hflux : ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val))
    (hgraph : (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
      C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))
    (hhatbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) :
    eulerAssemblyGroup2 d cp K B C G J epsilon he N hN u := by
  dsimp only [eulerAssemblyGroup2]
  have hflux' := hflux N hN u
  have hsum : d.T + (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
      d.T + C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    linarith only [hgraph]
  have hfluxBound := hflux'.trans (mul_le_mul_of_nonneg_left hsum hJ)
  exact ⟨(fun k => habs (u k.succ) N hN k),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarXNormFromBudget d N hN u _ hgraph,
    eulerAssemblyHat_proved d _ N hN u hhatbound,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxProduct_memLp d N hN u, hfluxBound,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePenaltyProduct_memLp d epsilon he N hN u,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePenaltyProduct_uniform d epsilon he N hN u,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBetaAbsBound d epsilon he⟩

/-- Source Euler energy conclusions, uniformly for data with fixed source controls. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyNode (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta H Q : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta) (_hH : 0 ≤ H),
    ∃ K B C D E F G J Z : ℝ,
      0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧ 0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ Z ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ≤ H → ‖d.q‖ ≤ Q →
      (2 < p.val → ∀ v : d.V,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          Z * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) ∧
      let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
      let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N+1) → d.V, (u 0 = 0 ∧
          (∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
          (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
          (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
          (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          W ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val =
            j
              (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))) ∧
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          W ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          D * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          E * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          (2 : ℝ) ^ p.conjugate *
            ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F *
              (d.T + W)) ∧
          (∀ t : Set.Ioc (0 : ℝ) d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖j (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        ((∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) + G *
            (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
              (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
                (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
                  (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
          (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          ‖hb.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)‖ ≤ (W) ^ (1 / p.val)) ∧
          (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            j (f t.val) =
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val) ∧
          ‖hf.toLp f‖ ≤ (W) ^ (1 / p.val)) ∧
          MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))
            p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ J * (d.T + W) ∧
          MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          eLpNorm (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
          eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          (∀ (y : PParabolic.Space n × ℝ) (s : ℝ), |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)) ∧
        (((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
            j
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * ∑ k : Fin N,
            ‖j (u k.succ) -
              j (u k.castSucc)‖ ^ 2) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
            j
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * (2 * (d.T * (B + K))))) ∧
        ((∀ k : Fin N,
          2 * inner ℝ (j (u k.succ) -
            j (u k.castSucc))
            (j (u k.succ)) =
          ‖j (u k.succ)‖ ^ 2 -
          ‖j (u k.castSucc)‖ ^ 2 +
          ‖j (u k.succ) -
            j (u k.castSucc)‖ ^ 2) ∧
          (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t
              (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T))) ∧
        ((∀ (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
          MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
            r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
          (∀ (f : ℝ → StrongDual ℝ d.V), Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T) →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val‖
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ (f : ℝ → StrongDual ℝ d.V), MemLp f ∞ (PParabolic.FunctionSpaces.timeMeasure d.T) →
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
            ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
            (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
          (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
          p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          ‖hb.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))‖ ≤
            (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
          (∃ hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
          ‖hd.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)‖ ≤ ((2 : ℝ) ^ p.conjugate * ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate))) := by
  have htop0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformEnergyMaster p
  obtain ⟨cp, Cp, hcp, hCp, htop0⟩ := htop0
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n hn center radius A Delta H Q hA hDelta hH
  have hdata := htop0 hn center radius A Delta H (Q + H) hA hDelta hH
  obtain ⟨K, B, C, D, E, F, G, J, Z, hK, hB, hC, hD, hE, hF, hG, hJ, hZ, htop⟩ := hdata
  refine ⟨K, B, C, D, E, F, G, J, Z, hK, hB, hC, hD, hE, hF, hG, hJ, hZ, ?_⟩
  intro d hc hr hdel ha hHnorm hQnorm
  have hcontrols := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceControlBounds d A H Q ha hHnorm hQnorm
  have hspec := htop d hc hr hdel hcontrols.1 hcontrols.2
  have hfinite := hspec.1
  have habs := hspec.2.1
  have hflux := hspec.2.2.1
  have hfam := hspec.2.2.2
  refine ⟨hfinite, ?_⟩
  dsimp only
  intro epsilon hp N hN
  have hu := hfam epsilon hp N hN
  cases hu with
  | intro u hc0 =>
    have ha := hc0.1
    have hb := hc0.2
    have hstep := ha.2.1
    have hjump := ha.2.2.2.2.1
    have hgraph := ha.2.2.2.2.2.2.1
    have hhatbound := hb.1
    have hP := hb.2.1
    have hderivBound := hb.2.2.2.1
    have hg0 : Wiener.Resolutivity.Obstacle.eulerAssemblyGroup0 d cp Cp K B C epsilon hp N hN u := ha
    have hg1 : Wiener.Resolutivity.Obstacle.eulerAssemblyGroup1 d cp K B C D E F epsilon hp N hN u := hb
    have hg2 := Wiener.Resolutivity.Obstacle.eulerAssemblyGroup2_proved d cp K B C G J epsilon hp N hN u hJ habs hflux hgraph hhatbound
    have hg3 := Wiener.Resolutivity.Obstacle.eulerAssemblyGroup3_proved d K B epsilon hp N hN u hjump
    have hg4 := Wiener.Resolutivity.Obstacle.eulerAssemblyGroup4_proved d epsilon hp N hN u hstep
    have hg5 := Wiener.Resolutivity.Obstacle.eulerAssemblyGroup5_proved d cp K B C D F epsilon hp N hN u hP hderivBound
    refine ⟨u, ?_⟩
    change Wiener.Resolutivity.Obstacle.eulerAssemblyGroup0 d cp Cp K B C epsilon hp N hN u ∧
      Wiener.Resolutivity.Obstacle.eulerAssemblyGroup1 d cp K B C D E F epsilon hp N hN u ∧
      Wiener.Resolutivity.Obstacle.eulerAssemblyGroup2 d cp K B C G J epsilon hp N hN u ∧
      Wiener.Resolutivity.Obstacle.eulerAssemblyGroup3 d K B epsilon hp N hN u ∧
      Wiener.Resolutivity.Obstacle.eulerAssemblyGroup4 d epsilon hp N hN u ∧
      Wiener.Resolutivity.Obstacle.eulerAssemblyGroup5 d cp K B C D F epsilon hp N hN u
    exact ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩

end Wiener.Resolutivity.Obstacle
end

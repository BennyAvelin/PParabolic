/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerDualBudget
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Obstacle.Shifted.EulerInterpolants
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6ExtractGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6ExtractGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6ExtractDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

private abbrev ThinAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (W D F J : ℝ) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) : Prop :=
  ∃ u : Fin (N+1) → d.V,
    (u 0 = 0) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp _‖ ≤ W ^ (1 / p.val)) ∧
    (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t.val =
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) ∧
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ J * (d.T + W)) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T), ‖hb.toLp _‖ ≤ (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
    (∃ hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hd.toLp _‖ ≤ ((2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate))

private abbrev RawAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B C D E F G J : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) : Prop :=
  let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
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
          ‖hd.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)‖ ≤ ((2 : ℝ) ^ p.conjugate * ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate)))

private theorem thinOfRaw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B C D E F G J : ℝ) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (raw : RawAt d cp Cp K B C D E F G J epsilon he N hN) :
    ThinAt d (C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) D F J epsilon he N hN := by
  obtain ⟨u, h1, _h2, h3, _h4, _h5, h6⟩ := raw
  obtain ⟨f, hf, hfEq, _hfHat, hfNorm⟩ := h3.2.2.1
  exact ⟨u, h1.1, h1.2.1, h3.2.1, ⟨f, hf, hfEq, hfNorm⟩,
    h3.2.2.2.1, h3.2.2.2.2.1, h6.2.2.2.1, h6.2.2.2.2⟩

private abbrev ThinStatement (p : PParabolic.Exponent) : Prop :=
    ∃ cp : ℝ, 0 < cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta H Q : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta) (_hH : 0 ≤ H),
    ∃ K B C D F J : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ F ∧ 0 ≤ J ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ≤ H → ‖d.q‖ ≤ Q →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      ThinAt d (C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) D F J epsilon he N hN

private theorem thinStatement (p : PParabolic.Exponent) : ThinStatement p := by
  let hnode := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerInterpolantsNode p
  let cp := Classical.choose hnode
  let hnode1 := Classical.choose_spec hnode
  let hnode2 := Classical.choose_spec hnode1
  have hcp : 0 < cp := hnode2.1
  refine ⟨cp, hcp, ?_⟩
  intro n hn center radius A Delta H Q hA hDelta hH
  obtain ⟨K, B, C, D, E, F, G, J, Z, hK, hB, hC, hD, _hE, hF, _hG, hJ, _hZ, hfamily⟩ :=
    hnode2.2.2 hn center radius A Delta H Q hA hDelta hH
  refine ⟨K, B, C, D, F, J, hK, hB, hC, hD, hF, hJ, ?_⟩
  intro d hc hr hdel ha hh hq epsilon he N hN
  have raw : RawAt d cp (Classical.choose hnode1) K B C D E F G J epsilon he N hN :=
    (hfamily d hc hr hdel ha hh hq).2 epsilon he N hN
  exact thinOfRaw d cp (Classical.choose hnode1) K B C D E F G J epsilon he N hN raw

/-- Selected fields of the uniform Euler estimate, for one source Euler family. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6ExtractEuler (p : PParabolic.Exponent) :
    ∃ cp : ℝ, 0 < cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta H Q : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta) (_hH : 0 ≤ H),
    ∃ K B C D F J : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ F ∧ 0 ≤ J ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ‖(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)‖ ≤ H → ‖d.q‖ ≤ Q →
      let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
  ∃ u : Fin (N+1) → d.V,
    (u 0 = 0) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hb.toLp _‖ ≤ W ^ (1 / p.val)) ∧
    (∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t.val =
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ‖hf.toLp f‖ ≤ W ^ (1 / p.val)) ∧
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ J * (d.T + W)) ∧
    (∃ hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T), ‖hb.toLp _‖ ≤ (D * (d.T + W)) ^ (1 / p.conjugate)) ∧
    (∃ hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hd.toLp _‖ ≤ ((2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F * (d.T + W))) ^ (1 / p.conjugate)) := by
  exact Wiener.Resolutivity.Obstacle.thinStatement p
end Wiener.Resolutivity.Obstacle
end

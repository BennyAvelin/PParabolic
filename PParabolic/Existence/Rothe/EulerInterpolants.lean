/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergy
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The energy node also supplies the full abstract interpolation package. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BigOperators Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerInterpolantsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerInterpolantsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerInterpolantsDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerInterpolantsDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerInterpolantsNode {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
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
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyNode d

end Wiener.Existence.Rothe
end

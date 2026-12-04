/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet



/-! The source weak equation and ordered-lift estimates. -/

@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} (v : PParabolic.MixedGraph p hD) :
    PParabolic.Space n → PParabolic.HilbertVec n :=
  (v.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))


def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun i =>
    fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y, t.val)) x (Pi.single i 1))

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : ℝ :=
  (fderiv ℝ F.toFun (x, t.val)) (0, 1)

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (p : PParabolic.Exponent) {hD : IsOpen D} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    PParabolic.Space n → PParabolic.HilbertVec n :=
  fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w t) x +
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (p : PParabolic.Exponent) {hD : IsOpen D} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (v : PParabolic.MixedGraph p hD) : ℝ :=
  ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w t x))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p v x) ∂PParabolic.FunctionSpaces.spatialMeasure D

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (p : PParabolic.Exponent) {hD : IsOpen D} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) : ℝ :=
  ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- The source lifted weak equation on every test in the original Bochner space.
All three integrability clauses are part of the literal finite weak pairings. -/
structure _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) : Prop where
  graphMemLp : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  derivativeMemLp : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  test : ∀ ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
    MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      Integrable (fun t => d t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∫ t, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b =
          -(∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

/-- The distributional derivative hypothesis for the energy estimate. -/
structure _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) : Prop where
  test : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

end Wiener.Resolutivity.Dirichlet

end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.LpDuality.InnerPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

private def sourceGraphGradient {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (WithLp.sndL p.q ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).comp
    ((PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL.comp
      ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
        (PParabolic.MixedGraph p hD).subtypeL))

private def sourceGraphFluxDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) ℝ).flip M).comp (PParabolic.Analysis.Internal.fluxLpPairing p)

private theorem fluxDual_memLp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) {a b : ℝ}
    (H : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (fun t => -sourceGraphFluxDual p M (H t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  ((sourceGraphFluxDual p M).comp_memLp' hH).neg

/-- A conjugate-integrable flux profile defines its actual graph-dual flux
functional, with the gradient of the same graph vector in the integral. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.exists_source_graph_flux_dual {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (H : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hH : MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ w : PParabolic.MixedGraph p hD,
        d t w = -(∫ x, inner ℝ (H t x) (w.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let d := fun t : PParabolic.FunctionSpaces.Evolution.Time a b => -Wiener.Resolutivity.Dirichlet.sourceGraphFluxDual p (Wiener.Resolutivity.Dirichlet.sourceGraphGradient p hD) (H t)
  refine ⟨d, ?_, ?_⟩
  · exact Wiener.Resolutivity.Dirichlet.fluxDual_memLp p (Wiener.Resolutivity.Dirichlet.sourceGraphGradient p hD) H hH
  · intro t w
    change -(PParabolic.Analysis.Internal.fluxLpPairing p (H t) (Wiener.Resolutivity.Dirichlet.sourceGraphGradient p hD w)) = _
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    rfl
end Wiener.Resolutivity.Dirichlet

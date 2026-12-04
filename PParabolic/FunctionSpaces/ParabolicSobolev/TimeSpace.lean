/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.Analysis.BidualTransfer
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener

/-! Source mixed Sobolev and Hilbert time spaces. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener

/-- Cached normed structure on the literal source graph. -/
instance (priority := 2000) _root_.PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance

/-- Cached scalar structure on the literal source graph. -/
instance (priority := 2000) _root_.PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- Lebesgue measure on the source time interval, as a measure on the real line. -/
def _root_.PParabolic.FunctionSpaces.timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Set.Ioo 0 T)

/-- The source Bochner space Lᵖ(0,T;V), modulo time-a.e. equality. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.sourceTimeV {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) := Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.timeMeasure T)

/-- The source Bochner space Lᵖ′(0,T;V*), modulo time-a.e. equality. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.sourceTimeDual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (T : ℝ) :=
  Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T)

/-- The corresponding Hilbert-valued Lᵖ time space. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.sourceTimeH {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (T : ℝ) :=
  Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.timeMeasure T)


end Wiener
end

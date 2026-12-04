/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
namespace Wiener
end Wiener


/-! Source time positive-part, spatial-lattice, and time-lattice constructions. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

/-- The time positive part is the Bochner class of the pointwise source map. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.sourceTimePositivePart {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T := by
  let f : ℝ → PParabolic.MixedGraph p hD := fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)
  have hf := (PParabolic.FunctionSpaces.Internal.source_A5_positivePart_continuity hn p hD T hT).2 u
  exact hf.2.toLp f

theorem _root_.PParabolic.Obstacle.Internal.sourceTimePositivePart_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t) := by
  let f : ℝ → PParabolic.MixedGraph p hD := fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)
  have hf := (PParabolic.FunctionSpaces.Internal.source_A5_positivePart_continuity hn p hD T hT).2 u
  exact hf.2.coeFn_toLp


private theorem sourceTimePositivePart_characterization {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT u : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t) :=
  PParabolic.Obstacle.Internal.sourceTimePositivePart_ae hn p hD T hT u

end Wiener
end

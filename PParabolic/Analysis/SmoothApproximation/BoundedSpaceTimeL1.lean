/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Sequences
namespace Wiener
end Wiener

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace Wiener

theorem _root_.PParabolic.Analysis.Internal.memLp_one_bounded_spacetime_of_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D) (b T : ℝ)
    {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T))) :
    MemLp f 1 (volume.restrict (D ×ˢ Ioo b T)) := by
  have hU : Bornology.IsBounded (D ×ˢ Ioo b T) := hDb.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure (volume.restrict (D ×ˢ Ioo b T)) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  exact hf.mono_exponent p.q_one_lt.le

end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.Compact
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import PParabolic.Analysis.ConjugateExponent
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak
/-- Strong finite-p convergence implies strong L1 convergence on a finite space. -/
theorem _root_.PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (f : ℕ → α → E) (g : α → E) (hf : ∀ j, MemLp (f j) p.q μ) (hg : MemLp g p.q μ)
    (hl : Tendsto (fun j => eLpNorm (fun z => f j z-g z) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun z => f j z-g z) 1 μ) atTop (𝓝 0) := by
  have hr : 0 ≤ 1-1/p.val := sub_nonneg.mpr ((div_le_iff₀ p.pos).mpr (by simpa only [one_mul] using p.one_lt.le))
  have hfin : (μ univ)^(1-1/p.val) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ univ)
  have hupper := ENNReal.Tendsto.mul_const hl (Or.inr hfin)
  simp only [zero_mul] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => zero_le)
  intro j
  change eLpNorm (f j-g) 1 μ ≤ eLpNorm (f j-g) p.q μ*(μ univ)^(1-1/p.val)
  simpa only [ENNReal.toReal_one,one_div_one,p.q_toReal] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.q_one_lt.le ((hf j).sub hg).aestronglyMeasurable
end Wiener.LocalEnergy.Weak

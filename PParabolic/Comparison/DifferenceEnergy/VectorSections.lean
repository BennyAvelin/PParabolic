/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.VectorAverage
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Equation.Weak.Testing.Range
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Actual product Lp gives genuine whole-line temporal Lp fibers almost
everywhere in space, with no finite spatial measure assumption. -/
theorem _root_.PParabolic.Comparison.Internal.ae_memLp_time_fibers {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → E} (hf : MemLp f p.q (μ.prod volume)) :
    ∀ᵐ x ∂μ, MemLp (fun t => f (x,t)) p.q volume := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,(hf.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne).prod_right_ae]
    with x hx hi
  exact (integrable_norm_rpow_iff hx p.q_ne_zero p.q_lt_top.ne).mp hi

/-- Assuming product `L^p` membership `hf`, each coordinate of the
vector-valued time mean is the time mean of that coordinate, as required for
the raw mixed-flux formula. -/
theorem _root_.PParabolic.Comparison.Internal.vector_average_coordinate_sections {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) {n : ℕ}
    {f : α × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume)) (h t : ℝ) :
    ∀ᵐ x ∂μ, ∀ i : Fin n,
      (PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t) i =
        PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r) i) t := by
  filter_upwards [PParabolic.Comparison.Internal.ae_memLp_time_fibers μ p hf] with x hx
  intro i
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage p hx
    (PiLp.proj 2 (fun _ : Fin n => ℝ) i : PParabolic.HilbertVec n →L[ℝ] ℝ) h t
end Wiener

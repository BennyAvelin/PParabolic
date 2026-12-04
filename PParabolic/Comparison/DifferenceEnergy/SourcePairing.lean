/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.SourceLpAverages
public import PParabolic.Equation.Operator.FluxLpContinuity
public import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Genuine dual memberships imply absolute integrability of the physical
inner product for arbitrary measure. -/
theorem _root_.PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure α) (p : PParabolic.Exponent)
    {f g : α → E} (hf : MemLp f p.dual.q μ) (hg : MemLp g p.q μ) :
    Integrable (fun y => inner ℝ (f y) (g y)) μ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

/-- Literal zero extensions retain the original physical pairing integral,
with actual absolute integrability justifying spatial/time Fubini. -/
theorem _root_.PParabolic.Comparison.Internal.integral_zero_extended_pairing {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (b T : ℝ) (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    (∫ t, ∫ x in D, inner ℝ ((univ ×ˢ Ioo b T).indicator f (x,t))
      ((univ ×ˢ Ioo b T).indicator g (x,t))) =
      ∫ y, inner ℝ (f y) (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  have hfe := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.dual.q f hf
  have hge := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q g hg
  have hi := PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp μ p hfe hge
  have heq : (fun y => inner ℝ ((univ ×ˢ Ioo b T).indicator f y)
      ((univ ×ˢ Ioo b T).indicator g y)) =
      (univ ×ˢ Ioo b T).indicator (fun y => inner ℝ (f y) (g y)) := by
    funext y
    by_cases hy : y ∈ univ ×ˢ Ioo b T
    · rw [indicator_of_mem hy,indicator_of_mem hy,indicator_of_mem hy]
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,indicator_of_notMem hy,inner_zero_left]
  rw [← integral_prod_symm _ hi,heq,integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
  have hm : μ.restrict (univ ×ˢ Ioo b T) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    dsimp [μ]
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [hm]
end Wiener

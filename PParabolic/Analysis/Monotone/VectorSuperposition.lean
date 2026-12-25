/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LpDuality.InnerPairing
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
namespace Wiener
end Wiener


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Carathéodory composition with vector-valued measurable arguments. -/
private theorem vector_superposition_measurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    {z : α → PParabolic.HilbertVec n} (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun x => G x (z x)) μ := by
  classical
  let hs := hz.stronglyMeasurable_mk
  let ρ : ℕ → SimpleFunc α (PParabolic.HilbertVec n) := hs.approx
  have happrox (k : ℕ) : AEStronglyMeasurable (fun x => G x (ρ k x)) μ := by
    have hsum := Finset.aestronglyMeasurable_sum (ρ k).range
      (fun r _ => (hm r).indicator ((ρ k).measurableSet_fiber r))
    convert hsum using 1
    funext x
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    simp only [SimpleFunc.mem_range_self, ite_true]
  apply aestronglyMeasurable_of_tendsto_ae atTop happrox
  filter_upwards [hc, hz.ae_eq_mk] with x hx hzx
  rw [hzx]
  exact hx.continuousAt.tendsto.comp (hs.tendsto_approx x)

/-- Growth of a Carathéodory vector superposition gives the dual Lp class. -/
theorem _root_.PParabolic.Analysis.Internal.vector_superposition_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    {z : α → PParabolic.HilbertVec n} (hz : MemLp z p.q μ) :
    MemLp (fun x => G x (z x)) p.dual.q μ := by
  have hr := sub_pos.mpr p.one_lt
  have hp := hz.norm_rpow_div (q := ENNReal.ofReal (p.val - 1)) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hp
  have he : p.q / ENNReal.ofReal (p.val - 1) = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [he] at hp
  have hb := (hg.norm.add hp).const_mul |C|
  apply hb.mono' (Wiener.vector_superposition_measurable G hm hc hz.aestronglyMeasurable)
  filter_upwards [hG] with x hx
  have hn : 0 ≤ ‖g x‖ + ‖z x‖ ^ (p.val - 1) := by positivity
  have hs : ‖G x (z x)‖ ≤ |C| * (‖g x‖ + ‖z x‖ ^ (p.val - 1)) := by
    calc
      ‖G x (z x)‖ ≤ |C * (g x + ‖z x‖ ^ (p.val - 1))| := (hx _).trans (le_abs_self _)
      _ = |C| * |g x + ‖z x‖ ^ (p.val - 1)| := abs_mul _ _
      _ ≤ |C| * (‖g x‖ + ‖z x‖ ^ (p.val - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
          abs_add_le (g x) (‖z x‖ ^ (p.val - 1))
  simpa only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg C) hn)] using hs

/-- The source Nemytskii map with its literal pointwise representative. -/
noncomputable def _root_.PParabolic.Analysis.Internal.vectorNemytskii {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (u : Lp (PParabolic.HilbertVec n) p.q μ) : Lp (PParabolic.HilbertVec n) p.dual.q μ :=
  (PParabolic.Analysis.Internal.vector_superposition_memLp p G hm hc g hg C hG (Lp.memLp u)).toLp (fun x => G x (u x))

theorem _root_.PParabolic.Analysis.Internal.coeFn_vectorNemytskii {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ r, AEStronglyMeasurable (fun x => G x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u =ᵐ[μ] fun x => G x (u x) :=
  MemLp.coeFn_toLp _

end Wiener

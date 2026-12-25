/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Positive-cone values are preserved by actual simple-function approximants. -/
theorem _root_.PParabolic.Comparison.Internal.exists_cone_simple_approximation {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]
    (μ : Measure α) (p : PParabolic.Exponent) (C : Set X) (hC0 : (0 : X) ∈ C)
    (f : α → X) (hf : MemLp f p.q μ) (hC : ∀ᵐ t ∂μ, f t ∈ C) :
    ∃ s : ℕ → SimpleFunc α X,
      (∀ k, MemLp (s k) p.q μ) ∧ (∀ k t, s k t ∈ C) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-f t) p.q μ) atTop (𝓝 0) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let g := hf.aestronglyMeasurable.mk f
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgp : MemLp g p.q μ := (memLp_congr_ae heq).mp hf
  have hgc : ∀ᵐ t ∂μ, g t ∈ closure C := by
    filter_upwards [hC,heq] with t ht he
    exact subset_closure (he ▸ ht)
  let s := fun k => SimpleFunc.approxOn g hgm C 0 hC0 k
  refine ⟨s,fun k => SimpleFunc.memLp_approxOn hgm hgp hC0 MemLp.zero k,
    fun k t => SimpleFunc.approxOn_mem hgm hC0 k t,?_⟩
  have ht := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hgm hC0 p.q_lt_top.ne hgc
    (by simpa only [sub_zero] using hgp.eLpNorm_lt_top)
  apply ht.congr
  intro k
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub heq.symm)
end Wiener

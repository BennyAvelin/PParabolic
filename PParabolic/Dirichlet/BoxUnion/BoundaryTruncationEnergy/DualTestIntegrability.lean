/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- A dual-valued Lq profile can be tested against one vector and a bounded
scalar weight on any finite measure space. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integrable_dual_profile_test {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure α) [IsFiniteMeasure μ]
    (r : ℝ≥0∞) (hr : 1 ≤ r) (f : α → StrongDual ℝ V) (hf : MemLp f r μ)
    (v : V) (θ : α → ℝ) (hθ : MemLp θ ∞ μ) :
    Integrable (fun t => f t v * θ t) μ := by
  have hi : Integrable (fun t => f t v) μ :=
    (((ContinuousLinearMap.apply ℝ ℝ) v).comp_memLp' hf).integrable hr
  apply (hi.mul_of_top_right hθ).congr
  filter_upwards with t
  simp only [Pi.mul_apply, mul_comm]
/-- Continuous linear maps carry a Bochner profile to its dual-valued profile. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_profile_of_clm {α V H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure α) (r : ℝ≥0∞) (A : H →L[ℝ] StrongDual ℝ V)
    (g : α → H) (hg : MemLp g r μ) : MemLp (fun t => A (g t)) r μ :=
  A.comp_memLp' hg

/-- Sum and finite-measure integrability for dual-valued Lr profiles. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.memLp_dual_add_integrable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    (r : ℝ≥0∞) (hr : 1 ≤ r) (f g : α → E)
    (hf : MemLp f r μ) (hg : MemLp g r μ) :
    MemLp (fun t => f t + g t) r μ ∧ Integrable (fun t => f t + g t) μ := by
  have h := hf.add hg
  exact ⟨h, h.integrable hr⟩

end Wiener.Resolutivity.Dirichlet

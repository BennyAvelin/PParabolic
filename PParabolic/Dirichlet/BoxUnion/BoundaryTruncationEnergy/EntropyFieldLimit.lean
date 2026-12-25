/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyDerivativeLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Strong Lp convergence of the source entropy chain gradient over all
positive smoothing parameters, including the upper-level zero-gradient case. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_gradient_field_limit {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrt : r ≠ ⊤) (v : α → ℝ) (hv : Measurable v)
    (G : α → X) (hG : MemLp G r μ) {ε : ℝ} (hε : 0 < ε)
    (hlevel : ∀ᵐ x ∂μ, v x = ε → G x = 0) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x =>
      deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v x) • G x -
        (if 0 < v x ∧ v x < ε then 1 / ε else 0) • G x) r μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let A : Set α := {x | 0 < v x ∧ v x < ε}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hv).inter
    (measurableSet_lt hv measurable_const)
  let F : ℝ → α → X := fun δ x => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v x) • G x
  let L : α → X := fun x => (if x ∈ A then 1 / ε else 0) • G x
  have hL : MemLp L r μ := by
    have h := (hG.indicator hA.nullMeasurableSet).const_smul (1 / ε : ℝ)
    convert h using 1
    funext x
    by_cases hx : x ∈ A <;> simp [L, hx]
  have hdom : MemLp (fun x => (1 / ε : ℝ) • G x) r μ := hG.const_smul (1 / ε : ℝ)
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro d hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hd.eventually self_mem_nhdsWithin)
  let d' : ℕ → ℝ := fun j => d (j+N)
  have hp : ∀ j, 0 < d' j := fun j => hN (j+N) (Nat.le_add_left N j)
  have hto : Tendsto d' atTop (nhdsWithin 0 (Ioi 0)) :=
    (Filter.tendsto_add_atTop_iff_nat N).2 hd
  have hmeas (j : ℕ) : AEStronglyMeasurable (F (d' j)) μ := by
    have hc : Continuous (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j))) :=
      ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε (hp j)).1.of_le (show (1 : WithTop ℕ∞) ≤ _ by simp)).continuous_deriv (by norm_num)
    exact (hc.measurable.comp hv).aestronglyMeasurable.smul hG.aestronglyMeasurable
  have hbd (j : ℕ) : ∀ᵐ x ∂μ, ‖F (d' j) x‖ ≤ ‖(1 / ε : ℝ) • G x‖ := by
    filter_upwards with x
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one hε.le)]
    exact mul_le_mul_of_nonneg_right ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε (hp j)).2.2.2.1 (v x)) (norm_nonneg _)
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun j => F (d' j) x) atTop (𝓝 (L x)) := by
    filter_upwards [hlevel] with x hx
    exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_derivative_positive_limit hε (v x) (G x) hx).comp hto
  have hl := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hr0 hrt hmeas hL hdom hbd hpt
  exact (Filter.tendsto_add_atTop_iff_nat N).1 hl
end Wiener.Resolutivity.Dirichlet
end

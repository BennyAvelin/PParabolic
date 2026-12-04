/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.LimitPassages
end Wiener.Evolution.LimitPassages

/-! Almost-everywhere subsequences for the full finite Lp range, and one common
measurable set of Lebesgue points for a countable scalar L1 family on the actual
open time interval. The differentiation proof transports restricted real Lebesgue
measure through the subtype inclusion; it does not evaluate quotient classes
on arbitrary representatives or assume a measurable input version. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.LimitPassages

private theorem scalar_lebesgue_points {b T : ℝ}
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun r : ℝ =>
        ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
          ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f τ-f t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let e : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioo
  let μ : Measure ℝ := volume.restrict (Ioo b T)
  have hmap : Measure.map e (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = μ :=
    map_comap_subtype_coe measurableSet_Ioo volume
  let g : ℝ → ℝ := Function.extend e f (fun _ => 0)
  have hg (t : PParabolic.FunctionSpaces.Evolution.Time b T) : g (e t) = f t := Subtype.coe_injective.extend_apply f _ t
  have hgi : Integrable g μ := by
    rw [← hmap, he.integrable_map_iff]
    simpa only [Function.comp_def, hg] using hf
  have ha : ∀ᵐ x ∂μ,
      Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, ‖g y-g x‖ ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hgi.locallyIntegrable]
      with x hx
    have ht := hx.comp (Besicovitch.tendsto_filterAt μ x)
    apply ht.congr
    intro r
    apply setAverage_congr
    change Metric.closedBall x r =ᵐ[μ] Metric.ball x r
    rw [Real.closedBall_eq_Icc, Real.ball_eq_Ioo]
    exact Ioo_ae_eq_Icc.symm
  rw [← hmap] at ha
  have hat := he.ae_map_iff.mp ha
  filter_upwards [hat] with t ht
  apply ht.congr
  intro r
  rw [setAverage_eq, he.setIntegral_map]
  simp only [measureReal_def, he.map_apply, hg, Real.norm_eq_abs, smul_eq_mul]
  rfl

/-- Strong Lq convergence supplies an AE-convergent strict subsequence, including q=1. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.LimitPassages.ae_subsequence_full_range {H : Type*} [NormedAddCommGroup H]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) {b T : ℝ} (hbt : b < T)
    (w : ℕ → Lp H q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (W : Lp H q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hstrong : Tendsto w atTop (𝓝 W)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Tendsto (fun j => w (σ j) t) atTop (𝓝 (W t)) := by
  have _ := hq
  have _ := hbt
  exact (tendstoInMeasure_of_tendsto_Lp hstrong).exists_seq_tendsto_ae

/-- Every original integrable scalar profile differentiates on the SAME measurable full set. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.LimitPassages.common_scalar_lebesgue_points {b T : ℝ} (hbt : b < T)
    (f : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : ∀ j, Integrable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ E : Set (PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet E ∧ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Eᶜ = 0 ∧
      ∀ t ∈ E, ∀ j : ℕ,
        Tendsto (fun r : ℝ =>
          ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
            ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f j τ-f j t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have _ := hbt
  let A : Set (PParabolic.FunctionSpaces.Evolution.Time b T) := {t | ∀ j : ℕ,
    Tendsto (fun r : ℝ =>
      ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
        ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f j τ-f j t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (𝓝[>] (0 : ℝ)) (𝓝 0)}
  have hA : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Aᶜ = 0 := by
    exact ae_iff.mp (ae_all_iff.mpr (fun j => Wiener.Evolution.LimitPassages.scalar_lebesgue_points (f j) (hf j)))
  refine ⟨(toMeasurable (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Aᶜ)ᶜ,
    (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable, hA]
  · intro t ht
    have htA : t ∈ A := by
      by_contra hnot
      exact ht (subset_toMeasurable (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Aᶜ hnot)
    exact htA

end Wiener.Evolution.LimitPassages
end

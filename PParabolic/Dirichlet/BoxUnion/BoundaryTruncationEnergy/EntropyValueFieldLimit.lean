/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyFieldLimit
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

/-- Strong Lp convergence of the smooth entropy value multiplied by any
fixed Lp field, over the full positive smoothing-parameter filter. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_value_field_limit {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrt : r ≠ ⊤) (v : α → ℝ) (hv : Measurable v)
    (B : α → X) (hB : MemLp B r μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x =>
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v x) • B x - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) • B x) r μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let F : ℝ → α → X := fun δ x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v x) • B x
  let L : α → X := fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) • B x
  have hLc : Continuous (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous
  have hL : MemLp L r μ := by
    apply hB.norm.mono' ((hLc.measurable.comp hv).aestronglyMeasurable.smul hB.aestronglyMeasurable)
    filter_upwards with x
    change ‖PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) • B x‖ ≤ ‖B x‖
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε (v x)).2.2 (norm_nonneg _)).trans_eq (one_mul _)
  let C : ℝ := 1 + 4 / ε
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdom : MemLp (fun x => C • B x) r μ := hB.const_smul C
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro d hd
  have hsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ < 1 :=
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((hd.eventually self_mem_nhdsWithin).and (hd.eventually hsmall))
  let d' : ℕ → ℝ := fun j => d (j+N)
  have hp (j : ℕ) : 0 < d' j ∧ d' j < 1 := hN (j+N) (Nat.le_add_left N j)
  have hto : Tendsto d' atTop (nhdsWithin 0 (Ioi 0)) := (Filter.tendsto_add_atTop_iff_nat N).2 hd
  have hmeas (j : ℕ) : AEStronglyMeasurable (F (d' j)) μ :=
    (((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε (hp j).1).1.continuous.measurable.comp hv).aestronglyMeasurable.smul hB.aestronglyMeasurable)
  have hbd (j : ℕ) : ∀ᵐ x ∂μ, ‖F (d' j) x‖ ≤ ‖C • B x‖ := by
    filter_upwards with x
    have herr := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε (hp j).1).2.2.2.2 (v x)
    have hsm := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε (v x)).2.2
    have happrox : |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j) (v x)| ≤ C := by
      change |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j) (v x) - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x)| ≤ _ at herr
      have htri := abs_add_le (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j) (v x) - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x)) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x))
      have hratio : 4 * d' j / ε ≤ 4 / ε := by
        apply (div_le_div_iff_of_pos_right hε).2
        nlinarith [(hp j).2]
      dsimp [C]
      have heq : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j) (v x) - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) =
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j) (v x) := by ring
      rw [heq] at htri
      linarith
    change ‖PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (d' j) (v x) • B x‖ ≤ ‖C • B x‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right happrox (norm_nonneg _)
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun j => F (d' j) x) atTop (𝓝 (L x)) := by
    filter_upwards with x
    have hx := ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_lipschitz_and_limit hε).2 (v x)).comp hto
    exact hx.smul tendsto_const_nhds
  have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hr0 hrt hmeas hL hdom hbd hpt
  exact (Filter.tendsto_add_atTop_iff_nat N).1 ht
end Wiener.Resolutivity.Dirichlet
end

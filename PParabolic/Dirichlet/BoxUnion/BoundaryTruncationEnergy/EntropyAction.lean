/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyLimits
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.IntegralLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The complete entropy action converges as the parameter tends to zero
through all positive values, against a fixed bounded coefficient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_action_integral_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v b d : α → ℝ) (hv : Integrable v μ) (hb : Integrable b μ)
    (hd : AEStronglyMeasurable d μ) (C : ℝ) (hdBound : ∀ x, ‖d x‖ ≤ C) :
    Tendsto (fun ε : ℝ => ∫ x, -(∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * d x +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) * b x ∂μ) (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, -max (v x) 0 * d x + (if 0 < v x then b x else 0) ∂μ)) := by
  have hl := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_flux_L1_limits μ v b hv hb
  let H : ℝ → α → ℝ := fun ε x => ∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r
  let H0 : α → ℝ := fun x => max (v x) 0
  let B : ℝ → α → ℝ := fun ε x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) * b x
  let B0 : α → ℝ := fun x => if 0 < v x then b x else 0
  have hH (ε : ℝ) (hε : 0 < ε) : Integrable (H ε) μ := by
    have hm : AEStronglyMeasurable (H ε) μ := by
      have ht := ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff ε).continuous.comp_aestronglyMeasurable hv.1).mul
        (aestronglyMeasurable_const (b := ε⁻¹))
      apply ht.congr
      filter_upwards with x
      have he : H ε x = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v x) / ε := by
        simpa only [H, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (v x)).2.1
      simp only [Pi.mul_apply, div_eq_mul_inv] at he ⊢
      exact he.symm
    apply hv.norm.mono' hm
    filter_upwards with x
    have he : H ε x = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v x) / ε := by
      simpa only [H, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (v x)).2.1
    rw [he]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cappedPositiveEnergy_bound hε (v x)
  have hH0 : Integrable H0 μ := by
    apply hv.norm.mono' ((LipschitzWith.id.max_const 0).continuous.comp_aestronglyMeasurable hv.1)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hB (ε : ℝ) (hε : 0 < ε) : Integrable (B ε) μ := by
    apply hb.bdd_mul ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous.comp_aestronglyMeasurable hv.1)
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε (v x)).2.2
  have hB0 : Integrable B0 μ := by
    have hs : NullMeasurableSet {x | 0 < v x} μ := nullMeasurableSet_lt aemeasurable_const hv.1.aemeasurable
    apply (hb.indicator₀ hs).congr
    filter_upwards with x
    simp only [B0, indicator_apply, mem_ofPred_eq]
  have hWH (ε : ℝ) (hε : 0 < ε) : Integrable (fun x => -d x * H ε x) μ :=
    (hH ε hε).bdd_mul hd.neg (Eventually.of_forall fun x => by simpa using hdBound x)
  have hWH0 : Integrable (fun x => -d x * H0 x) μ :=
    hH0.bdd_mul hd.neg (Eventually.of_forall fun x => by simpa using hdBound x)
  have htH : Tendsto (fun ε : ℝ => ∫ x, -d x * H ε x ∂μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, -d x * H0 x ∂μ)) := by
    apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integral_tendsto_of_L1_positive μ _ _ hWH hWH0
    have ht := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.weighted_L1_tendsto_positive μ H H0 (fun x => -d x) C hd.neg
      (fun x => by simpa using hdBound x) hl.1
    convert ht using 1
    funext ε
    congr 1
    funext x
    ring
  have htB : Tendsto (fun ε : ℝ => ∫ x, B ε x ∂μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, B0 x ∂μ)) :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integral_tendsto_of_L1_positive μ B B0 hB hB0 hl.2.2
  have ht := htH.add htB
  have hEq (ε : ℝ) (hε : 0 < ε) :
      (∫ x, -H ε x * d x + B ε x ∂μ) =
        (∫ x, -d x * H ε x ∂μ) + ∫ x, B ε x ∂μ := by
    rw [← integral_add (hWH ε hε) (hB ε hε)]
    congr 1
    funext x
    ring
  have hEq0 : (∫ x, -H0 x * d x + B0 x ∂μ) =
      (∫ x, -d x * H0 x ∂μ) + ∫ x, B0 x ∂μ := by
    rw [← integral_add hWH0 hB0]
    congr 1
    funext x
    ring
  rw [hEq0]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hEq ε hε).symm
end Wiener.Resolutivity.Dirichlet

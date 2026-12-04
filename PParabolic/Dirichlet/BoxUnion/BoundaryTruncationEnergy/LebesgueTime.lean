/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Bochner L1 functions have the source symmetric norm-average Lebesgue times. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.bochner_symmetric_lebesgue_times {E : Type*} [NormedAddCommGroup E]
    (c d : ℝ) (V : ℝ → E) (hV : Integrable V (volume.restrict (Ioo c d))) :
    ∀ᵐ t ∂volume.restrict (Ioo c d), Tendsto (fun r : ℝ => (2*r)⁻¹ *
      ∫ s in Ioo (t-r) (t+r), ‖V s - V t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let V0 : ℝ → E := (Ioo c d).indicator V
  have hV0 : Integrable V0 volume := (integrable_indicator_iff measurableSet_Ioo).2 hV
  have hglob : ∀ᵐ t ∂volume, Tendsto (fun r : ℝ => (2*r)⁻¹ *
      ∫ s in Ioo (t-r) (t+r), ‖V0 s - V0 t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hV0.locallyIntegrable 0] with t ht
    have hm : ∀ᶠ r : ℝ in 𝓝[>] 0, t ∈ Metric.closedBall t (0*r) :=
      Eventually.of_forall fun r => by simp only [zero_mul, Metric.mem_closedBall, dist_self, le_refl]
    have hl := ht (fun _ => t) id tendsto_id hm
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hab : t-r ≤ t+r := by linarith only [hr0]
    change (⨍ s in Metric.closedBall t r, ‖V0 s - V0 t‖) = _
    rw [Real.closedBall_eq_Icc, setAverage_eq, Real.volume_real_Icc_of_le hab,
      integral_Icc_eq_integral_Ioo]
    simp only [smul_eq_mul]
    congr 2
    ring
  filter_upwards [ae_restrict_of_ae hglob, ae_restrict_mem measurableSet_Ioo] with t ht htc
  have hpos : 0 < min (t-c) (d-t) := lt_min (sub_pos.mpr htc.1) (sub_pos.mpr htc.2)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hpos)] with r hr hsmall
  have hsub : Ioo (t-r) (t+r) ⊆ Ioo c d := by
    intro s hs
    have h1 : r < t-c := hsmall.trans_le (min_le_left _ _)
    have h2 : r < d-t := hsmall.trans_le (min_le_right _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hVt : V0 t = V t := indicator_of_mem htc _
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change ‖V0 s - V0 t‖ = ‖V s - V t‖
  rw [show V0 s = V s from indicator_of_mem (hsub hs) _, hVt]
end Wiener.Resolutivity.Dirichlet

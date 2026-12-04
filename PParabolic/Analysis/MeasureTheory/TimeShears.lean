/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Analysis.Euclidean
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

/-! Integrability and measure preservation under translations of time. -/

public section

open MeasureTheory

namespace PParabolic.Analysis

/-- Subtracting a probability-distributed time shift preserves the product of
an arbitrary s-finite measure with Lebesgue measure. -/
theorem measurePreserving_prod_time_sub_of_isProbabilityMeasure {A : Type*}
    [MeasurableSpace A] (μ : Measure A) [SFinite μ] (ν : Measure ℝ)
    [SFinite ν] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (A × ℝ) × ℝ => (z.1.1, z.1.2 - z.2))
      ((μ.prod volume).prod ν) (μ.prod volume) := by
  have hj := PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub
    μ ν
  have hf : MeasurePreserving Prod.fst ((μ.prod volume).prod ν)
      (μ.prod volume) := @measurePreserving_fst (A × ℝ) ℝ _ _
        (μ.prod volume) ν inferInstance inferInstance
  convert hf.comp hj using 1
  funext z
  rfl

namespace Integrable

/-- The product of an integrable profile and an integrable kernel remains
integrable after the time shear. -/
theorem comp_time_sub_mul {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [SFinite μ] {f : α × ℝ → ℝ}
    (hf : Integrable f (μ.prod volume)) {k : ℝ → ℝ} (hk : Integrable k volume) :
    Integrable (fun z : (α × ℝ) × ℝ => k z.2 * f (z.1.1, z.1.2 - z.2))
      ((μ.prod volume).prod volume) := by
  have hfp := hf.mul_prod hk
  have hs :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub
      μ (volume : Measure ℝ)).integrable_comp_of_integrable hfp
  simpa only [Function.comp_def, mul_comm] using hs

end Integrable

/-- A bounded integrable profile and an integrable kernel give an integrable
three-factor time-shift product, with the corresponding integral bound. -/
theorem integrable_mul_shift_mul_kernel {n : ℕ} (D : Set (Space n))
    (a : ℝ) (_ha : 0 ≤ a) (f : Space n × ℝ → ℝ)
    (hf : Integrable f ((volume.restrict D).prod volume))
    (hbound : ∀ᵐ z ∂((volume.restrict D).prod volume), |f z| ≤ a)
    (κ : ℝ → ℝ) (hκ : Integrable κ volume) :
    Integrable
      (fun q : ((Space n × ℝ) × ℝ) =>
        f (q.1.1, q.1.2 - q.2) * (f q.1 * κ q.2))
      (((volume.restrict D).prod volume).prod volume) ∧
    (∫ q : (Space n × ℝ) × ℝ,
      ‖f (q.1.1, q.1.2 - q.2) * (f q.1 * κ q.2)‖
        ∂(((volume.restrict D).prod volume).prod volume)) ≤
      a * (∫ s : ℝ, ‖κ s‖ ∂volume) *
        (∫ z : Space n × ℝ, ‖f z‖ ∂((volume.restrict D).prod volume)) := by
  let μ : Measure (Space n) := volume.restrict D
  let μQ : Measure (Space n × ℝ) := μ.prod volume
  let μ3 : Measure ((Space n × ℝ) × ℝ) := μQ.prod volume
  let F : (Space n × ℝ) × ℝ → ℝ := fun q =>
    f (q.1.1, q.1.2 - q.2) * (f q.1 * κ q.2)
  have hfnorm : ∀ᵐ z ∂μQ, ‖f z‖ ≤ a := by
    filter_upwards [hbound] with z hz
    simpa only [Real.norm_eq_abs] using hz
  have hshear :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub
      μ volume
  have hfnorm3 : ∀ᵐ q ∂μ3, ‖f q.1‖ ≤ a := by
    exact (Measure.quasiMeasurePreserving_fst (μ := μQ) (ν := volume)).ae hfnorm
  have hshiftBound : ∀ᵐ q ∂μ3, ‖f (q.1.1, q.1.2 - q.2)‖ ≤ a := by
    exact hshear.quasiMeasurePreserving.ae hfnorm3
  have hshiftMeas :
      AEStronglyMeasurable (fun q : (Space n × ℝ) × ℝ =>
        f (q.1.1, q.1.2 - q.2)) μ3 := by
    exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μQ) (ν := volume))).comp_quasiMeasurePreserving
        hshear.quasiMeasurePreserving
  have hshiftMem :
      MemLp (fun q : (Space n × ℝ) × ℝ => f (q.1.1, q.1.2 - q.2)) ⊤ μ3 :=
    memLp_top_of_bound hshiftMeas a hshiftBound
  have hbase : Integrable (fun q : (Space n × ℝ) × ℝ => f q.1 * κ q.2) μ3 :=
    hf.mul_prod hκ
  have hF : Integrable F μ3 := by
    change Integrable (fun q => f (q.1.1, q.1.2 - q.2) * (f q.1 * κ q.2)) μ3
    exact hbase.mul_of_top_right hshiftMem
  have hFbound : ∀ᵐ q ∂μ3, ‖F q‖ ≤ a * ‖f q.1 * κ q.2‖ := by
    filter_upwards [hshiftBound] with q hq
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hq)
      (abs_nonneg _)
  have hmajor : Integrable (fun q : (Space n × ℝ) × ℝ =>
      a * ‖f q.1 * κ q.2‖) μ3 := by
    simpa only [mul_comm] using hbase.norm.const_mul a
  have hmajorIntegral := integral_mono_ae hF.norm hmajor hFbound
  have hbaseNormIntegral :
      (∫ q : (Space n × ℝ) × ℝ, ‖f q.1 * κ q.2‖ ∂μ3) =
        (∫ z : Space n × ℝ, ‖f z‖ ∂μQ) * (∫ s : ℝ, ‖κ s‖) := by
    calc
      _ = ∫ z : Space n × ℝ, ∫ s : ℝ, ‖f z‖ * ‖κ s‖ ∂volume ∂μQ := by
        rw [integral_prod _ hbase.norm]
        congr 1
        funext z
        simp only [norm_mul]
      _ = ∫ z : Space n × ℝ, ‖f z‖ * (∫ s : ℝ, ‖κ s‖ ∂volume) ∂μQ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => integral_const_mul ‖f z‖ (fun s : ℝ => ‖κ s‖)
      _ = _ := by rw [integral_mul_const]
  have hbound' :
      (∫ q : (Space n × ℝ) × ℝ, ‖F q‖ ∂μ3) ≤
        a * (∫ s : ℝ, ‖κ s‖ ∂volume) *
          (∫ z : Space n × ℝ, ‖f z‖ ∂μQ) := by
    calc
      _ ≤ ∫ q : (Space n × ℝ) × ℝ, a * ‖f q.1 * κ q.2‖ ∂μ3 := hmajorIntegral
      _ = a * (∫ q : (Space n × ℝ) × ℝ, ‖f q.1 * κ q.2‖ ∂μ3) :=
        integral_const_mul a _
      _ = _ := by rw [hbaseNormIntegral]; ring_nf
  exact ⟨by simpa only [F, μ3, μQ, μ] using hF,
    by simpa only [F, μ3, μQ, μ] using hbound'⟩

end PParabolic.Analysis

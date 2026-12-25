/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedSandwich
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PrimitiveIntegrable
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- At two L2 endpoints, a bounded nonnegative cutoff makes every term of the
smooth entropy quotient integrable and the two-sided sandwich holds. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_spatial_endpoint_sandwich
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (r s : Lp ℝ 2 μ) (φ : α → ℝ) (hφ : Measurable φ) (hφb : MemLp φ ∞ μ)
    (hφpos : ∀ᵐ x ∂μ, 0 ≤ φ x) {ε δ h : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hh : 0 < h) :
    let H := fun z : ℝ => ∫ t in (0 : ℝ)..z, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ t
    Integrable (fun x => φ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (r x) * (s x-r x)) / h) μ ∧
    Integrable (fun x => φ x * (H (s x)-H (r x)) / h) μ ∧
    Integrable (fun x => φ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s x) * (s x-r x)) / h) μ ∧
    (∫ x, φ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (r x) * (s x-r x)) / h ∂μ) ≤
      (∫ x, φ x * (H (s x)-H (r x)) / h ∂μ) ∧
    (∫ x, φ x * (H (s x)-H (r x)) / h ∂μ) ≤
      (∫ x, φ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s x) * (s x-r x)) / h ∂μ) := by
  let f := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
  have hc : Continuous f := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous
  have hm : Monotone f := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.1
  have hb (z : ℝ) : |f z| ≤ 1 + 4 * δ / ε := by
    have ha := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.2.2 z
    have hz := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε z).2.2
    have ht := abs_add_le (f z - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε z) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε z)
    have he : f z - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε z + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε z = f z := sub_add_cancel _ _
    rw [he] at ht
    exact (le_trans ht (add_le_add ha hz)).trans_eq (add_comm _ _)
  have hf (v : Lp ℝ 2 μ) : MemLp (fun x => f (v x)) ∞ μ := by
    apply MemLp.of_bound ((hc.measurable.comp (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable)
      (1 + 4 * δ / ε)
    filter_upwards with x
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hb (v x)
  have hd : Integrable (fun x => s x-r x) μ := by
    have he := (Lp.memLp s).sub (Lp.memLp r)
    exact he.integrable (by norm_num)
  have hdom (v : Lp ℝ 2 μ) : Integrable (fun x => |φ x| * |v x|) μ := by
    have hv : Integrable (fun x => |v x|) μ := (Lp.memLp v).norm.integrable (by norm_num)
    have ht := hv.mul_of_top_left hφb.norm
    convert ht using 1
    ext x
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    ring
  have hH (v : Lp ℝ 2 μ) : Integrable (fun x => φ x * (∫ t in (0 : ℝ)..v x, f t)) μ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.weighted_primitive_integrable μ v φ (Lp.stronglyMeasurable v).measurable hφ (hdom v) f hc
      (1 + 4 * δ / ε) hb
  have hend (v : Lp ℝ 2 μ) : Integrable (fun x => φ x * (f (v x) * (s x-r x)) / h) μ := by
    have hmult : MemLp (fun x => φ x * f (v x)) ∞ μ := by
      have hC : 0 ≤ 1 + 4 * δ / ε := (abs_nonneg (f 0)).trans (hb 0)
      apply (hφb.norm.const_mul (1 + 4 * δ / ε)).of_le
        (hφb.aestronglyMeasurable.mul (hf v).aestronglyMeasurable)
      filter_upwards with x
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, abs_abs]
      nlinarith [hb (v x), abs_nonneg (φ x)]
    have ht := hd.mul_of_top_left hmult
    have he : Integrable (fun x => (φ x * f (v x)) * (s x-r x)) μ := by
      convert ht using 1
      ext x
      simp only [Pi.mul_apply]
      ring
    convert he.div_const h using 1
    ext x
    ring
  have hlo := hend r
  have hhi := hend s
  have hmid : Integrable (fun x => φ x *
      ((∫ t in (0 : ℝ)..s x, f t) - (∫ t in (0 : ℝ)..r x, f t)) / h) μ := by
    have hi := (hH s).sub (hH r)
    convert hi.div_const h using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hsand := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integral_weighted_primitive_quotient_sandwich μ f hc hm r s φ h hh hφpos hlo hmid hhi
  exact ⟨hlo, hmid, hhi, hsand⟩

end Wiener.Resolutivity.Dirichlet
end

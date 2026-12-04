/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.Dominated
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

/-- Full-filter entropy limits for the original integrable value and flux pairing. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_flux_L1_limits {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v b : α → ℝ) (hv : Integrable v μ) (hb : Integrable b μ) :
    Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      (∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) - max (v x) 0) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ x, |(∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ |v x|) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) * b x - (if 0 < v x then b x else 0)) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hpos : Integrable (fun x => max (v x) 0) μ := by
    apply hv.norm.mono' ((LipschitzWith.id.max_const 0).continuous.comp_aestronglyMeasurable hv.1)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hcap : Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v x) / ε - max (v x) 0) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dominated_Lp_nhdsWithin_positive (by simp) (by simp)
      (fun ε x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v x) / ε) (fun x => max (v x) 0) v
    · intro ε _hε
      apply (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff ε).continuous.comp_aestronglyMeasurable hv.1).mul
        (aestronglyMeasurable_const (b := ε⁻¹))).congr
      filter_upwards with x
      simp only [Pi.mul_apply, div_eq_mul_inv]
    · exact memLp_one_iff_integrable.mpr hpos
    · exact memLp_one_iff_integrable.mpr hv
    · intro ε hε
      exact Eventually.of_forall (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cappedPositiveEnergy_bound hε (v x))
    · exact Eventually.of_forall (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_cappedPositiveEnergy (v x))
  have hprimitive : Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      (∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) - max (v x) 0) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply hcap.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    congr 1
    funext x
    have he : (∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v x) / ε := by
      simpa only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (v x)).2.1
    rw [he]
  have hbound (ε : ℝ) (hε : 0 < ε) (x : α) :
      |(∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ |v x| := by
    have he : (∫ r in (0 : ℝ)..(v x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v x) / ε := by
      simpa only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (v x)).2.1
    rw [he]
    simpa only [Real.norm_eq_abs] using PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cappedPositiveEnergy_bound hε (v x)
  have hset : NullMeasurableSet {x | 0 < v x} μ :=
    nullMeasurableSet_lt aemeasurable_const hv.1.aemeasurable
  have hlimit : Integrable (fun x => if 0 < v x then b x else 0) μ := by
    apply (hb.indicator₀ hset).congr
    filter_upwards with x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hflux : Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 ε (-v x) * b x - (if 0 < v x then b x else 0)) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dominated_Lp_nhdsWithin_positive (by simp) (by simp)
      (fun ε x => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest 0 ε (-v x) * b x)
      (fun x => if 0 < v x then b x else 0) b
    · intro ε _hε
      exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous 0 ε).comp_aestronglyMeasurable hv.1.neg).mul hb.1
    · exact memLp_one_iff_integrable.mpr hlimit
    · exact memLp_one_iff_integrable.mpr hb
    · intro ε hε
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hε).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hε).2
    · filter_upwards with x
      have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_lowerTruncationTest 0 (-v x)).mul (tendsto_const_nhds (x := b x))
      simpa only [neg_lt_zero, ite_mul, one_mul, zero_mul] using h
  have hflux' : Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) * b x - (if 0 < v x then b x else 0)) 1 μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply hflux.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    congr 1
    funext x
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap hε]
    simp only [sub_neg_eq_add, zero_add, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope]
    rw [(PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (v x)).1 (v x)]
  exact ⟨hprimitive, hbound, hflux'⟩
end Wiener.Resolutivity.Dirichlet

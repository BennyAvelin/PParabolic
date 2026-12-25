/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.EntropyTrace
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.TraceFilter
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The literal strong L1 bottom trace supplies the actual entropy initial value. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- Genuine ENNReal L1 convergence implies convergence of the real norm
integrals. Measurability is derived from raw source data at later applications. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_integral_abs_sub_of_eLpNorm {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ι} {u : ι → X → ℝ} {u0 : X → ℝ}
    (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ)
    (hu0 : AEStronglyMeasurable u0 μ)
    (htrace : Tendsto (fun i => eLpNorm (fun x => u i x-u0 x) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |u i x-u0 x| ∂μ) l (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htrace
  simp only [ENNReal.toReal_zero] at ht
  apply ht.congr'
  filter_upwards [hu] with i hi
  change (eLpNorm (u i - u0) 1 μ).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hu0)]
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    (integral_norm_eq_lintegral_enorm (hi.sub hu0)).symm

/-- The actual initial-time filter eventually avoids every null exceptional set
of interior times, with no condition on its individual bad slices. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.initialTraceFilter_le_ae_unit :
    PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1 ≤ ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
  intro S hS
  have hprop := (ae_restrict_iff' measurableSet_Ioo).mp hS
  have hmem' : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, t ∈ Ioo (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  have hmem := hmem'.filter_mono (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 1)
  filter_upwards [hprop.filter_mono (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae 0 1), hmem]
    with t ht hti
  exact ht hti

/-- A genuinely compactly supported weighted entropy has the same physical
integral on the selected interior domain and on the original source domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integral_supported_entropy_restrict_eq {n : ℕ} {U D : Set (PParabolic.Space n)}
    {φ : PParabolic.Space n → ℝ} (hsU : tsupport φ ⊆ U) (hUD : U ⊆ D)
    (J : ℝ → ℝ) (u : PParabolic.Space n → ℝ) :
    (∫ x, φ x*J (u x) ∂PParabolic.FunctionSpaces.spatialMeasure U) =
      ∫ x, φ x*J (u x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hzero (S : Set (PParabolic.Space n)) (hS : tsupport φ ⊆ S) :
      ∀ x, x ∉ S → φ x*J (u x) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), zero_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero U hsU)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero D (hsU.trans hUD))).symm

/-- The raw source has genuine integrable spatial sections on the essential
initial-trace filter. No condition on arbitrary exceptional slices is supplied. -/
private theorem eventually_integrable_nonneg_source_slices {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D 0 1 V G) {M : ℝ}
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, |V y| ≤ M)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, 0 ≤ V y) :
    ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1,
      Integrable (fun x => V (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t)) := by
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hle := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.initialTraceFilter_le_ae_unit
  have hmeas := h.value_aestronglyMeasurable.prodMk_right
  have hbsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound
  have hnsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnonneg
  filter_upwards [hmeas.filter_mono hle, hbsec.filter_mono hle, hnsec.filter_mono hle]
    with t ht hMt hnt
  refine ⟨?_, hnt⟩
  exact (MemLp.of_bound ht M hMt : MemLp (fun x => V (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D)).integrable le_rfl

/-- The literal source initial trace passes to the actual entropy and cutoff,
with initial nonnegativity and integrability both produced inside the proof. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.actual_entropy_initial_trace {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D 0 1 V G) {M : ℝ}
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, |V y| ≤ M)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, 0 ≤ V y)
    {u0 : PParabolic.Space n → ℝ} (hu0 : Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure D))
    (htrace : Tendsto (fun t => eLpNorm (fun x => V (x,t)-u0 x) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0))
    {e : ℝ} (he : 0 ≤ e) {q : PParabolic.Space n → ℝ}
    (hq : AEStronglyMeasurable q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hq01 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, q x ∈ Icc 0 1) :
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x) ∧
      Integrable (fun x => q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u0 x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Tendsto (fun t => ∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (V (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1)
          (𝓝 (∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u0 x) ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      (∫ x, q x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u0 x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ∫ x, u0 x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have : NeBot (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot (by norm_num : (0 : ℝ) < 1)
  have hsections := Wiener.LocalEnergy.Entropy.Estimate.eventually_integrable_nonneg_source_slices hb h hbound hnonneg
  have hui := hsections.mono (fun _ hx => hx.1)
  have hun := hsections.mono (fun _ hx => hx.2)
  have hreal := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_integral_abs_sub_of_eLpNorm
    (hui.mono (fun _ hx => hx.aestronglyMeasurable)) hu0.1 htrace
  have hzero := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.nonneg_of_tendsto_L1 hu0 hui hun hreal
  have hq1 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |q x| ≤ 1 := by
    filter_upwards [hq01] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  exact ⟨hzero, PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_zero e)
      (fun _ _ ha hb => PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_entropy_sub_le he ha hb) hq hq1 hu0 hzero,
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_actual_entropy_of_L1 he hq hq1 hu0 hui hun hreal,
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.actual_initial_entropy_le_mass he hq hq01 hu0 hui hun hreal⟩

end Wiener.LocalEnergy.Entropy.Estimate

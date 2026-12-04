/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Profiles
public import Mathlib.MeasureTheory.Function.EssSup
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- The actual raw energy and nonnegative mass bound control every restricted
spatial average on every genuine interior time slab. Integrable spatial slices
are derived from product MemLp; no continuity or real-integral surrogate is used. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.restricted_average_bound_of_raw_mass {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) (_hE : MeasurableSet E)
    (hED : E ⊆ D) {b T a c : ℝ} (hba : b ≤ a) (hcT : c ≤ T) (hac : a < c)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y)
    (S : ℝ) (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in D, V (x,t) ≤ S) :
    (∀ᵐ t ∂volume.restrict (Ioo a c), IntegrableOn (fun x => V (x,t)) E ∧
      0 ≤ (volume E).toReal⁻¹*(∫ x in E, V (x,t)) ∧
      (volume E).toReal⁻¹*(∫ x in E, V (x,t)) ≤ (volume E).toReal⁻¹*S) ∧
    essSup (fun t => (volume E).toReal⁻¹*(∫ x in E, V (x,t))) (volume.restrict (Ioo a c)) ≤
      (volume E).toReal⁻¹*S := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  have hi : Integrable V ((volume.restrict D).prod (volume.restrict (Ioo b T))) :=
    hraw.value_memLp.integrable (show 1 ≤ p.q from Fact.out)
  have hs := hi.prod_left_ae
  have hn := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnonneg
  have ht : Ioo a c ⊆ Ioo b T := Ioo_subset_Ioo hba hcT
  have hle : volume.restrict (Ioo a c) ≤ volume.restrict (Ioo b T) := Measure.restrict_mono ht le_rfl
  have H : ∀ᵐ t ∂volume.restrict (Ioo a c), IntegrableOn (fun x => V (x,t)) E ∧
      0 ≤ (volume E).toReal⁻¹*(∫ x in E, V (x,t)) ∧
      (volume E).toReal⁻¹*(∫ x in E, V (x,t)) ≤ (volume E).toReal⁻¹*S := by
    filter_upwards [ae_mono hle hs,ae_mono hle hn,ae_mono hle hmass] with t hit hnt hmt
    have hEi : IntegrableOn (fun x => V (x,t)) E := Integrable.mono_measure hit (Measure.restrict_mono hED le_rfl)
    have hEn : ∀ᵐ x ∂volume.restrict E, 0 ≤ V (x,t) := ae_mono (Measure.restrict_mono hED le_rfl) hnt
    refine ⟨hEi,mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae hEn),?_⟩
    have hmono := setIntegral_mono_set hit hnt (Filter.Eventually.of_forall hED)
    exact mul_le_mul_of_nonneg_left (hmono.trans hmt) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hne : volume.restrict (Ioo a c) ≠ (0 : Measure ℝ) := by
    intro hz
    have hh := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hh
    exact (sub_pos.mpr hac).not_ge hh
  let : NeZero (volume.restrict (Ioo a c)) := ⟨hne⟩
  refine ⟨H,?_⟩
  exact essSup_le_of_ae_le _ (H.mono fun _ h => h.2.2)
    (isCoboundedUnder_le_of_eventually_le _ (H.mono fun _ h => h.2.1))
end Wiener.Necessity

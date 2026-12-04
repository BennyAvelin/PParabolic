/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RestrictedMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- A real mass supremum bound for actual bounded raw energy yields the
genuine AE mass bound and its nonnegative budget. No bare real integral is
used in place of integrability of the original spatial slices. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.ae_raw_mass_of_essSup_bound {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {b T : ℝ} (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) (M S : ℝ)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y ∧ V y ≤ M)
    (hm : essSup (fun t : ℝ => ∫ x in D, V (x,t)) (volume.restrict (Ioo b T)) ≤ S) :
    0 ≤ S ∧ (∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in D, V (x,t) ≤ S) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  have hi : Integrable V ((volume.restrict D).prod (volume.restrict (Ioo b T))) :=
    hraw.value_memLp.integrable (show 1 ≤ p.q from Fact.out)
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hr
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo b T), 0 ≤ (∫ x in D, V (x,t)) ∧
      (∫ x in D, V (x,t)) ≤ (volume D).toReal*M := by
    filter_upwards [hs,hi.prod_left_ae] with t ht hit
    refine ⟨integral_nonneg_of_ae (ht.mono fun _ h => h.1),?_⟩
    have H := integral_mono_ae hit (integrable_const M) (ht.mono fun _ h => h.2)
    simpa only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ] using H
  have hsup := ae_le_essSup (show IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ioo b T)))
      (fun t : ℝ => ∫ x in D, V (x,t)) from ⟨_,hbnd.mono fun _ h => h.2⟩)
  have hle : ∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in D, V (x,t) ≤ S := hsup.mono fun _ h => h.trans hm
  have hne : volume.restrict (Ioo b T) ≠ (0 : Measure ℝ) := by
    intro hz
    have hh := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hh
    exact (sub_pos.mpr hbt).not_ge hh
  let : NeZero (volume.restrict (Ioo b T)) := ⟨hne⟩
  obtain ⟨t,ht0,htS⟩ := ((hbnd.mono fun _ h => h.1).and hle).exists
  exact ⟨ht0.trans htS,hle⟩
end Wiener.Necessity

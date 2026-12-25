/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.RawAverages
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Bounds for the literal scalar forward means on genuine interior windows. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Renormalized
open AveragedResidual

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.scalar_average_mem_Icc {f : ℝ → ℝ} {a c m M h t : ℝ}
    (hf : Integrable f volume) (hh : 0 < h) (hat : a < t) (hthc : t+h < c)
    (hr : ∀ᵐ s ∂volume.restrict (Ioo a c), m ≤ f s ∧ f s ≤ M) :
    PParabolic.Analysis.Internal.movingTimeAverage h f t ∈ Icc m M := by
  have hs := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp hr)
  have hi : Integrable (fun r => f (t+r)) (volume.restrict (Ioc 0 h)) :=
    ((measurePreserving_add_left volume t).integrable_comp_of_integrable hf).integrableOn
  have hsr : ∀ᵐ r ∂volume.restrict (Ioc 0 h), m ≤ f (t+r) ∧ f (t+r) ≤ M := by
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem measurableSet_Ioc] with r hr hri
    exact hr ⟨hat.trans (lt_add_of_pos_right t hri.1),
      (add_le_add (le_refl t) hri.2).trans_lt hthc⟩
  have hl := mul_le_mul_of_nonneg_left
    (integral_mono_ae (integrable_const m) hi (hsr.mono (fun _ hs => hs.1)))
    (inv_nonneg.mpr hh.le)
  have hu := mul_le_mul_of_nonneg_left
    (integral_mono_ae hi (integrable_const M) (hsr.mono (fun _ hs => hs.2)))
    (inv_nonneg.mpr hh.le)
  have hcst (k : ℝ) : h⁻¹ * (∫ _r in Ioc 0 h, k) = k := by
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  rw [hcst] at hl hu
  exact ⟨hl, hu⟩

/-- Original product-AE bounds hold for almost every spatial fiber, uniformly
over all genuine interior averaging windows. Original exceptional times are
not removed by selecting a continuous representative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range_on_fibers {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c m M : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, m ≤ V y ∧ V y ≤ M) :
    ∀ᵐ x ∂volume.restrict D, ∀ h t : ℝ, 0 < h → a < t → t+h < c →
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V (x,t) ∈ Icc m M := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hvi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V) ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hrs := Measure.ae_ae_of_ae_prod hr
  filter_upwards [hvi.prod_right_ae, hrs] with x hx hxr
  intro h t hh hat hthc
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.scalar_average_mem_Icc hx hh hat hthc
  filter_upwards [hxr, ae_restrict_mem measurableSet_Ioo] with s hs hsi
  have hmem : (x,s) ∈ univ ×ˢ Ioo a c := ⟨mem_univ x, hsi⟩
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_mem hmem] using hs

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.ae_prod_mem_Icc_of_fibers
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} {m M : ℝ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hr : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, f (x,t) ∈ Icc m M) :
    ∀ᵐ y ∂μ.prod ν, f y ∈ Icc m M := by
  have hmk : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, hf.mk f (x,t) ∈ Icc m M := by
    filter_upwards [hr, Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx hxeq
    filter_upwards [hx, hxeq] with t ht hteq
    exact hteq ▸ ht
  have hmkprod := (Measure.ae_prod_iff_ae_ae
    (measurableSet_Icc.preimage hf.stronglyMeasurable_mk.measurable)).mpr hmk
  filter_upwards [hmkprod, hf.ae_eq_mk] with y hy heq
  exact heq.symm ▸ hy

/-- The literal raw source produces product-AE bounds for the actual averages
on every interior slab. This includes positive lower endpoints. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c d e m M h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, m ≤ V y ∧ V y ≤ M)
    (hh : 0 < h) (had : a ≤ d) (hehc : e+h ≤ c) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d e, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a c V y ∈ Icc m M := by
  have havg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh d e
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.ae_prod_mem_Icc_of_fibers havg.value_memLp.aestronglyMeasurable
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range_on_fibers hb hE hr] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hx h t hh (had.trans_lt ht.1)
    ((add_lt_add_of_lt_of_le ht.2 (le_refl h)).trans_le hehc)

end Wiener.LocalEnergy.Weak.Renormalized

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.Analysis.LpSections
public import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity
open Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.gradient_zero_outside_domain {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} {Θ : Set (PParabolic.Space n × ℝ)}
    {H : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H G)
    (hzero : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, z ∉ Θ → H z = 0) :
    ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, z ∉ Θ → G z = 0 := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, H (x,t) = 0 → G (x,t) = 0 := by
    filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,
      PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient] with t ht hg hw
    exact PParabolic.FunctionSpaces.Internal.Replacement.Order.local_gradient_zero_on_zero p hD ht hg hw
  have hmH := hE.value_memLp.aestronglyMeasurable
  have hmG := hE.gradient_memLp.aestronglyMeasurable
  let Hm := hmH.mk H
  let Gm := hmG.mk G
  have hms : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Hm (x,t) = 0 → Gm (x,t) = 0 := by
    filter_upwards [hs, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hmH.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hmG.ae_eq_mk] with t ht hHt hGt
    filter_upwards [ht,hHt,hGt] with x hx hHx hGx hzero'
    exact hGx.symm.trans (hx (hHx.trans hzero'))
  have hmset : MeasurableSet {z : PParabolic.Space n × ℝ | Hm z = 0 → Gm z = 0} := by
    have h1 : MeasurableSet {z : PParabolic.Space n × ℝ | Hm z = 0} :=
      measurableSet_eq_fun hmH.stronglyMeasurable_mk.measurable measurable_const
    have h2 : MeasurableSet {z : PParabolic.Space n × ℝ | Gm z = 0} :=
      measurableSet_eq_fun hmG.stronglyMeasurable_mk.measurable measurable_const
    have he : {z : PParabolic.Space n × ℝ | Hm z = 0 → Gm z = 0} =
        {z | Hm z = 0}ᶜ ∪ {z | Gm z = 0} := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [he]
    exact h1.compl.union h2
  have hprod : ∀ᵐ z ∂μ.prod ν, Hm z = 0 → Gm z = 0 :=
    (Measure.ae_prod_iff_ae_ae hmset).mpr ((Measure.ae_ae_comm hmset).mpr hms)
  filter_upwards [hprod, hmH.ae_eq_mk, hmG.ae_eq_mk, hzero] with z hz hHz hGz hz0 hzΘ
  exact hGz.trans (hz (hHz.symm.trans (hz0 hzΘ)))
end Wiener.Resolutivity

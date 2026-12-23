/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.GeneralReference.Cylinder

/-! Measure formulas for spatial slices of reference cylinders. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Capacity

set_option linter.style.haveILetI false in
/-- The literal mapped slice measure on a reference cylinder is finite and
regular, and integrates every signed smooth test as the scaled spatial slice.-/
theorem slice_measure_finite_regular_and_integral {n : ℕ}
    (Q : GeneralReference.ReferenceCylinder n)
    (F : Set (Space n)) (hFcompact : IsCompact F)
    (hF : F ⊆ Q.domain.carrier)
    (T : ℝ) (hT : T ∈ Ioo Q.bottom Q.top)
    (a : ℝ) (ha : 0 < a) :
    let C : Set (Space n × ℝ) := GeneralReference.cylinder Q
    let i : F → C := fun x => ⟨(x.val, T), ⟨hF x.property, hT.1, hT.2⟩⟩
    let μ : Measure C := (ENNReal.ofReal a) •
      Measure.map i (Measure.comap (Subtype.val : F → Space n) volume)
    IsFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∀ φ : Analysis.smoothTestSubmodule C,
        (∫ z : C, φ.val z.val ∂μ) =
          a * ∫ x in F, φ.val (x, T) ∂volume := by
  classical
  let C : Set (Space n × ℝ) := GeneralReference.cylinder Q
  let i : F → C := fun x => ⟨(x.val, T), ⟨hF x.property, hT.1, hT.2⟩⟩
  let ν : Measure F := Measure.comap (Subtype.val : F → Space n) volume
  let μ : Measure C := (ENNReal.ofReal a) • Measure.map i ν
  have hνfinite : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hsub : ν Set.univ = volume F := by
      change (Measure.comap (Subtype.val : F → Space n) volume) Set.univ = volume F
      rw [comap_subtype_coe_apply hFcompact.measurableSet volume Set.univ]
      simp
    rw [hsub]
    exact hFcompact.measure_lt_top
  letI : IsFiniteMeasure ν := hνfinite
  letI : IsFiniteMeasure (Measure.map i ν) := Measure.isFiniteMeasure_map ν i
  have hμfinite : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((ENNReal.ofReal a) • Measure.map i ν)
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hCopen : IsOpen C := by
    change IsOpen (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)
    exact Q.domain.geometry.1.prod isOpen_Ioo
  have hμregular : Measure.Regular μ := by
    letI : LocallyCompactSpace C := hCopen.locallyCompactSpace
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  refine ⟨hμfinite, hμregular, ?_⟩
  intro φ
  have hi : Measurable i := by
    apply Continuous.measurable
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hφ : StronglyMeasurable (fun z : C => φ.val z.val) := by
    exact (φ.property.1.continuous.comp continuous_subtype_val).stronglyMeasurable
  calc
    (∫ z : C, φ.val z.val ∂μ) =
        (ENNReal.ofReal a).toReal •
          ∫ z : C, φ.val z.val ∂Measure.map i ν := by
      simp only [μ, integral_smul_measure]
    _ = a * ∫ z : C, φ.val z.val ∂Measure.map i ν := by
      rw [ENNReal.toReal_ofReal ha.le, smul_eq_mul]
    _ = a * ∫ x : F, φ.val (i x).val ∂ν := by
      rw [MeasureTheory.integral_map hi.aemeasurable hφ.aestronglyMeasurable]
    _ = a * ∫ x in F, φ.val (x, T) ∂volume := by
      congr 1
      simpa [i, ν] using
        (integral_subtype_comap hFcompact.measurableSet
          (fun x : Space n => φ.val (x, T)))

/-- Mapping the restricted-volume measure on `F` into any measurable set
containing the image preserves its full slice mass. (arXiv:2610.26466v1, `subsec:capacity-proof`). -/
theorem map_slice_measure_mass {n : ℕ}
    (F : Set (Space n)) (hF : MeasurableSet F) {Y : Type*}
    [MeasurableSpace Y] (i : F → Y) (hi : Measurable i)
    (S : Set Y) (hS : MeasurableSet S) (himage : ∀ x, i x ∈ S)
    (a : ℝ) (ha : 0 < a) :
    (((ENNReal.ofReal a) •
      Measure.map i (Measure.comap (Subtype.val : F → Space n) volume)) S).toReal =
      a * (volume F).toReal := by
  have hsub :
      (Measure.comap (Subtype.val : F → Space n) volume) Set.univ = volume F := by
    rw [comap_subtype_coe_apply hF volume Set.univ]
    simp
  have hmap :
      (Measure.map i (Measure.comap (Subtype.val : F → Space n) volume)) S = volume F := by
    rw [Measure.map_apply hi hS]
    have hpre : i ⁻¹' S = Set.univ := by
      ext x
      simp [himage x]
    rw [hpre, hsub]
  rw [Measure.smul_apply, smul_eq_mul, hmap]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]

end PParabolic.Capacity

end

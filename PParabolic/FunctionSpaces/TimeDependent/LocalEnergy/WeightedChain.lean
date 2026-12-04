/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.WeightedEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy


/-! Weighted signed convex squeeze using the original V-star derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy_path (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U t)) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy q hq hq0 hq1).comp U.continuous

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_sub_bounds_dual
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (x y : PParabolic.FunctionSpaces.ValueLp D) (gx gy : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hx : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gx : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q a * x a)
    (hy : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gy : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q a * y a) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x-y) gy ≤ PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y ∧
      PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x-y) gx :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_sub_bounds q hq hq0 hq1 x y _ _ hx hy

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_sub_div_bounds_dual
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (x y : PParabolic.FunctionSpaces.ValueLp D) (gx gy : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hx : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gx : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q a * x a)
    (hy : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gy : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q a * y a)
    {h : ℝ} (hh : 0 < h) :
    (h⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x-y)) gy ≤
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y) / h ∧
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q x - PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q y) / h ≤
        (h⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x-y)) gx := by
  have he := PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_sub_bounds_dual hp q hq hq0 hq1 x y gx gy hx hy
  simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using And.intro (div_le_div_of_nonneg_right he.1 hh.le)
      (div_le_div_of_nonneg_right he.2 hh.le)

private theorem weighted_ae_real_restriction {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private theorem weighted_ae_real_of_time {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

/-- Both weighted V profiles share their physical H values on one AE set. -/
private theorem ae_weighted_shared_innerTimeProfiles
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)) x) ∧
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) x) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo b T,
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w ⟨x, hx⟩) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q a * U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x, hx⟩) a
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [weighted_ae_real_of_time hP] with x hx
    intro hmem
    exact hx hmem hmem
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  filter_upwards [weighted_ae_real_restriction (b := b+δ) (T := T-δ) hreal,
    weighted_ae_real_restriction (b := b+δ) (T := T-δ) hshift] with t ht hs
  exact ⟨ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property, hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property⟩

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.ae_weightedEnergy_differenceQuotient_bounds
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ hh hsmall t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) -
          PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) / h ∧
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) -
          PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) / h ≤
        PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ hh hsmall t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
  filter_upwards [Wiener.LocalEnergy.ae_weighted_shared_innerTimeProfiles hp U q hshared hδ hh hsmall]
    with t ht
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient, map_smul] using
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_sub_div_bounds_dual hp q hq hq0 hq1
      (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
      (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
      ht.2 ht.1 hh

end Wiener.LocalEnergy
end

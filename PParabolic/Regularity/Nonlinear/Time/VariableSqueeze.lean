/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.ConvexSqueeze
public import PParabolic.Regularity.Nonlinear.Time.CutoffQuotients
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! The exact variable-weight convex squeeze: current and shifted nonlinear
V tests suffice; no cross-time V profile is required. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution
variable {J G : ℝ → ℝ} {A : ℝ≥0}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The two correction terms evaluate J at opposite endpoints. This placement
uses only the current and shifted actual nonlinear tests in the dual terms. -/
private theorem variable_primitiveEnergy_sub_bounds
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q₀ q₁ : α → ℝ) (hq₀ : Measurable q₀) (hq₁ : Measurable q₁)
    (h₀ : ∀ a, 0 ≤ q₀ a) (h₁ : ∀ a, 0 ≤ q₁ a)
    (h₀1 : ∀ a, q₀ a ≤ 1) (h₁1 : ∀ a, q₁ a ≤ 1)
    (x y gx gy : Lp ℝ 2 μ)
    (hx : (gx : α → ℝ) =ᵐ[μ] fun a => q₁ a * G (x a))
    (hy : (gy : α → ℝ) =ᵐ[μ] fun a => q₀ a * G (y a)) :
    inner ℝ (x-y) gy + (∫ a, (q₁ a-q₀ a) * J (x a) ∂μ) ≤
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₁ J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₀ J y ∧
      PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₁ J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₀ J y ≤
        inner ℝ (x-y) gx + ∫ a, (q₁ a-q₀ a) * J (y a) ∂μ := by
  have hi₁x := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q₁ hq₁ h₁ h₁1 x
  have hi₀x := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q₀ hq₀ h₀ h₀1 x
  have hi₁y := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q₁ hq₁ h₁ h₁1 y
  have hi₀y := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ hG q₀ hq₀ h₀ h₀1 y
  have hcx : Integrable (fun a => (q₁ a-q₀ a) * J (x a)) μ := by
    have he : (fun a => (q₁ a-q₀ a) * J (x a)) =
        (fun a => q₁ a * J (x a)) - (fun a => q₀ a * J (x a)) := by
      funext a
      exact sub_mul _ _ _
    rw [he]
    exact hi₁x.sub hi₀x
  have hcy : Integrable (fun a => (q₁ a-q₀ a) * J (y a)) μ := by
    have he : (fun a => (q₁ a-q₀ a) * J (y a)) =
        (fun a => q₁ a * J (y a)) - (fun a => q₀ a * J (y a)) := by
      funext a
      exact sub_mul _ _ _
    rw [he]
    exact hi₁y.sub hi₀y
  rw [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, ← integral_sub hi₁x hi₀y,
    L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (x-y) gy) hcx,
    ← integral_add (L2.integrable_inner (x-y) gx) hcy]
  constructor
  · apply integral_mono_ae ((L2.integrable_inner (x-y) gy).add hcx) (hi₁x.sub hi₀y)
    filter_upwards [Lp.coeFn_sub x y, hy] with a hsub hgy
    simp only [Pi.add_apply, hsub, Pi.sub_apply, hgy, Real.inner_apply]
    have hh := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm (x a) (y a)).1
      (h₀ a)
    nlinarith only [hh]
  · apply integral_mono_ae (hi₁x.sub hi₀y) ((L2.integrable_inner (x-y) gx).add hcy)
    filter_upwards [Lp.coeFn_sub x y, hx] with a hsub hgx
    simp only [Pi.add_apply, hsub, Pi.sub_apply, hgx, Real.inner_apply]
    have hh := mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitive_sub_bounds hJ hm (x a) (y a)).2
      (h₁ a)
    nlinarith only [hh]

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
  [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]

private theorem variable_primitiveEnergy_sub_div_bounds_dual
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG : LipschitzWith A G) (hm : Monotone G)
    (q₀ q₁ : PParabolic.Space n → ℝ) (hq₀ : Measurable q₀) (hq₁ : Measurable q₁)
    (h₀ : ∀ a, 0 ≤ q₀ a) (h₁ : ∀ a, 0 ≤ q₁ a)
    (h₀1 : ∀ a, q₀ a ≤ 1) (h₁1 : ∀ a, q₁ a ≤ 1)
    (x y : PParabolic.FunctionSpaces.ValueLp D) (gx gy : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hx : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gx : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q₁ a * G (x a))
    (hy : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gy : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q₀ a * G (y a))
    {h : ℝ} (hh : 0 < h) :
    (h⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x-y)) gy +
        (∫ a, (q₁ a-q₀ a) * J (x a) ∂PParabolic.FunctionSpaces.spatialMeasure D) / h ≤
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₁ J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₀ J y) / h ∧
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₁ J x - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q₀ J y) / h ≤
        (h⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x-y)) gx +
          (∫ a, (q₁ a-q₀ a) * J (y a) ∂PParabolic.FunctionSpaces.spatialMeasure D) / h := by
  have he := variable_primitiveEnergy_sub_bounds hJ hG hm q₀ q₁ hq₀ hq₁ h₀ h₁ h₀1 h₁1
    x y (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gx) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp gy) hx hy
  simpa only [add_div, PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply, smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm, mul_add] using And.intro
      (div_le_div_of_nonneg_right he.1 hh.le) (div_le_div_of_nonneg_right he.2 hh.le)

private theorem variable_ae_real_restriction {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private theorem variable_ae_real_of_time {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

omit [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] in
/-- Both nonlinear V profiles share their physical H values on one AE set. -/
private theorem ae_variable_shared_innerTimeProfiles
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : ℝ → PParabolic.Space n → ℝ)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q t.val x * G (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)) x)) ∧
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q (t.val+h) x * G (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) x)) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo b T,
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w ⟨x, hx⟩) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun a => q x a * G (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x, hx⟩) a)
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [variable_ae_real_of_time hP] with x hx
    intro hmem
    exact hx hmem hmem
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  filter_upwards [variable_ae_real_restriction (b := b+δ) (T := T-δ) hreal,
    variable_ae_real_restriction (b := b+δ) (T := T-δ) hshift] with t ht hs
  exact ⟨ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property, hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property⟩

/-- The exact AE variable-q sandwich on inner windows, using only the
current/shifted actual nonlinear V profiles. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.ae_variableEnergy_differenceQuotient_bounds
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : LipschitzWith A G) (hm : Monotone G)
    (q : ℝ → PParabolic.Space n →ᵇ ℝ)
    (hq0 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, 0 ≤ q t.val x)
    (hq1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, q t.val x ≤ 1)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q t.val x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ hh hsmall t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) +
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val)
          (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))) ≤
        (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q (t.val+h)) J (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) -
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) / h ∧
      (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q (t.val+h)) J (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) -
          PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (q t.val) J (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) / h ≤
        PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ hh hsmall t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) +
            PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitivePairing (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient q h t.val)
              (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveL1 hJ hG (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) := by
  filter_upwards [Wiener.LocalEnergy.Nonlinear.Time.ae_variable_shared_innerTimeProfiles hp U (fun t => q t)
    hshared hδ hh hsmall] with t ht
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient, map_smul,
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.cutoffQuotient_pairing_primitiveL1 hJ hG] using
      Wiener.LocalEnergy.Nonlinear.Time.variable_primitiveEnergy_sub_div_bounds_dual hp hJ hG hm
        (q t.val) (q (t.val+h)) (q t.val).continuous.measurable
        (q (t.val+h)).continuous.measurable
        (hq0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) (hq0 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
        (hq1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) (hq1 (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ht.2 ht.1 hh

end Wiener.LocalEnergy.Nonlinear.Time
end

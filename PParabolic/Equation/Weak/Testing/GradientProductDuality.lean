/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! Product/subtype measure transfer and the gradient/flux dual interface. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PParabolic.Equation.Internal

/-- A measurable representative of the inverse time-subtype inclusion. -/
noncomputable def timeSubtypeRepresentative {b τ : ℝ} (hbt : b < τ) :
    ℝ → PParabolic.FunctionSpaces.Evolution.Time b τ :=
  fun t => if ht : t ∈ Ioo b τ then ⟨t, ht⟩ else ⟨(b + τ) / 2, by constructor <;> linarith⟩

/-- The inverse time-subtype representative preserves restricted Lebesgue measure. -/
theorem measurePreserving_timeSubtypeRepresentative {b τ : ℝ} (hbt : b < τ) :
    MeasurePreserving (timeSubtypeRepresentative hbt) (volume.restrict (Ioo b τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) := by
  classical
  refine ⟨?_, ?_⟩
  · change Measurable (fun t : ℝ =>
      if ht : t ∈ Ioo b τ then (⟨t, ht⟩ : PParabolic.FunctionSpaces.Evolution.Time b τ)
      else ⟨(b + τ) / 2, by constructor <;> linarith⟩)
    exact (measurable_id : Measurable (fun t : Ioo b τ => t)).dite
      measurable_const measurableSet_Ioo
  · calc
      Measure.map (timeSubtypeRepresentative hbt) (volume.restrict (Ioo b τ)) =
          Measure.map (timeSubtypeRepresentative hbt ∘ Subtype.val)
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) := by
            rw [← map_comap_subtype_coe measurableSet_Ioo volume,
              Measure.map_map (by
                change Measurable (fun t : ℝ =>
                  if ht : t ∈ Ioo b τ then (⟨t, ht⟩ : PParabolic.FunctionSpaces.Evolution.Time b τ)
                  else ⟨(b + τ) / 2, by constructor <;> linarith⟩)
                exact (measurable_id : Measurable (fun t : Ioo b τ => t)).dite
                  measurable_const measurableSet_Ioo) measurable_subtype_coe]
            rfl
      _ = PParabolic.FunctionSpaces.Evolution.timeMeasure b τ := by
            rw [show timeSubtypeRepresentative hbt ∘ Subtype.val = id from by
              funext t
              simp [timeSubtypeRepresentative, t.property], Measure.map_id]

/-- The subtype-to-ambient cylinder inclusion. -/
def cylinderProductToSpaceTime {n : ℕ} {b τ : ℝ} :
    PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → PParabolic.Space n × ℝ :=
  fun z => (z.1, z.2.val)

/-- The ambient-to-subtype cylinder representative. -/
noncomputable def cylinderToTimeSubtypeProduct {n : ℕ} {b τ : ℝ} (hbt : b < τ) :
    PParabolic.Space n × ℝ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
  fun z => (z.1, timeSubtypeRepresentative hbt z.2)

/-- The cylinder inclusion preserves the required restricted measures. -/
theorem measurePreserving_cylinderProductToSpaceTime {n : ℕ} (D : Set (PParabolic.Space n))
    (b τ : ℝ) :
    MeasurePreserving cylinderProductToSpaceTime
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ)
      (volume.restrict (D ×ˢ Ioo b τ)) := by
  have hprod : (volume.restrict D).prod (volume.restrict (Ioo b τ)) =
      volume.restrict (D ×ˢ Ioo b τ) := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder] using
      PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D b τ
  rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, ← hprod]
  exact MeasurePreserving.prod (MeasurePreserving.id _)
    (MeasureTheory.measurePreserving_subtype_coe measurableSet_Ioo)

/-- The ambient cylinder representative preserves the required restricted measures. -/
theorem measurePreserving_cylinderToTimeSubtypeProduct {n : ℕ} {D : Set (PParabolic.Space n)}
    {b τ : ℝ} (hbt : b < τ) :
    MeasurePreserving (cylinderToTimeSubtypeProduct hbt)
      (volume.restrict (D ×ˢ Ioo b τ))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) := by
  have hprod : (volume.restrict D).prod (volume.restrict (Ioo b τ)) =
      volume.restrict (D ×ˢ Ioo b τ) := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder] using
      PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D b τ
  rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, ← hprod]
  change MeasurePreserving (Prod.map id (timeSubtypeRepresentative hbt))
    ((volume.restrict D).prod (volume.restrict (Ioo b τ)))
    ((volume.restrict D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
  exact MeasurePreserving.prod (MeasurePreserving.id _) (measurePreserving_timeSubtypeRepresentative hbt)

/-- The isometric cylinder-to-product Lp equivalence. -/
noncomputable def cylinderProductLpEquiv {n : ℕ} {D : Set (PParabolic.Space n)}
    {b τ : ℝ} (hbt : b < τ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E q (volume.restrict (D ×ˢ Ioo b τ)) ≃ₗᵢ[ℝ]
      Lp E q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) := by
  let transfer : Lp E q (volume.restrict (D ×ˢ Ioo b τ)) →ₗᵢ[ℝ]
      Lp E q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) :=
    Lp.compMeasurePreservingₗᵢ ℝ cylinderProductToSpaceTime (measurePreserving_cylinderProductToSpaceTime D b τ)
  apply LinearIsometryEquiv.ofSurjective transfer
  intro u
  refine ⟨Lp.compMeasurePreserving (cylinderToTimeSubtypeProduct hbt)
    (measurePreserving_cylinderToTimeSubtypeProduct hbt) u, ?_⟩
  dsimp [transfer]
  change Lp.compMeasurePreserving cylinderProductToSpaceTime (measurePreserving_cylinderProductToSpaceTime D b τ)
    (Lp.compMeasurePreserving (cylinderToTimeSubtypeProduct hbt)
      (measurePreserving_cylinderToTimeSubtypeProduct hbt) u) = u
  rw [← Lp.compMeasurePreserving_comp_apply u
    (measurePreserving_cylinderToTimeSubtypeProduct hbt) (measurePreserving_cylinderProductToSpaceTime D b τ)]
  have hcomp : cylinderToTimeSubtypeProduct (n := n) hbt ∘ cylinderProductToSpaceTime (n := n) (b := b) (τ := τ) =
      (id : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → _) := by
    funext z
    rcases z with ⟨x, t⟩
    simp [cylinderToTimeSubtypeProduct, cylinderProductToSpaceTime, timeSubtypeRepresentative, t.property]
  simpa only [hcomp] using Lp.compMeasurePreserving_id_apply u

/-- The chosen product-gradient isometry. -/
noncomputable def timeSliceGradientIsometry {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) :=
  Classical.choose
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry
      (hn := hn) (p := p) (ho := ho) (hb := hb) b τ)

private theorem timeSliceGradientIsometry_apply {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    (∀ z, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        timeSliceGradientIsometry hn p ho hb b τ z (x, t) = (z t).gradientLp x) ∧
    ∀ z, ‖timeSliceGradientIsometry hn p ho hb b τ z‖ = ‖z‖ := by
  have h := Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeGradientLinearIsometry
      (hn := hn) (p := p) (ho := ho) (hb := hb) b τ)
  exact ⟨h.1, h.2.1⟩

/-- The chosen flux-to-dual map. -/
noncomputable def fluxFunctionalMapOnProduct {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) →L[ℝ]
      Lp (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) :=
  Classical.choose
    (PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := τ))

private theorem fluxFunctionalMapOnProduct_apply {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    ‖fluxFunctionalMapOnProduct hn p ho hb b τ‖ ≤ 1 ∧
    ∀ F, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => inner ℝ (F (x, t)) (η.gradientLp x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        fluxFunctionalMapOnProduct hn p ho hb b τ F t η =
          ∫ x, inner ℝ (F (x, t)) (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let hExist := PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := τ)
  let AF := Classical.choose hExist
  obtain ⟨AR, hAFnorm, _, hRest⟩ := Classical.choose_spec hExist
  refine ⟨hAFnorm, ?_⟩
  intro F
  filter_upwards [(hRest F (0 : Lp ℝ p.dual.q
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ))).2] with t ht
  intro η
  exact ⟨ht η |>.1, ht η |>.2.2.1⟩

/-- The fixed product-gradient map. -/
noncomputable def timeSliceGradientMap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) :=
  timeSliceGradientIsometry hn p ho hb b τ

/-- The one fixed norm-at-most-one flux-to-dual map. -/
noncomputable def fluxFunctionalMap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) →L[ℝ]
      Lp (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) :=
  fluxFunctionalMapOnProduct hn p ho hb b τ

/-- The fixed cylinder-to-product Lp transfer. The forward map is pullback along
the subtype inclusion `(x,t) ↦ (x,t.val)`, and its inverse returns the same class after
transporting product representatives. -/
noncomputable def spaceTimeCylinderLpEquiv {n : ℕ}
    {D : Set (PParabolic.Space n)} {b τ : ℝ} (hbt : b < τ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E q (volume.restrict (D ×ˢ Ioo b τ)) ≃ₗᵢ[ℝ]
      Lp E q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) :=
  cylinderProductLpEquiv hbt q

private theorem spaceTimeCylinderLpEquiv_apply {n : ℕ}
    {D : Set (PParabolic.Space n)} {b τ : ℝ} (hbt : b < τ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E q (volume.restrict (D ×ˢ Ioo b τ))) :
    spaceTimeCylinderLpEquiv (D := D) hbt q f =
      Lp.compMeasurePreserving cylinderProductToSpaceTime
        (measurePreserving_cylinderProductToSpaceTime D b τ) f := rfl

/-- Exact subtype-to-ambient cylinder integral transfer. -/
theorem integral_comp_cylinderProductToSpaceTime {n : ℕ} (D : Set (PParabolic.Space n))
    (b τ : ℝ) (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ z, f (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) =
    (∫ z, f z ∂volume.restrict (D ×ˢ Ioo b τ)) := by
  exact measurePreserving_cylinderProductToSpaceTime D b τ |>.integral_comp
    (MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo)) f

/-- Shared product-gradient, cylinder-transfer and flux-dual interface.
It uses one gradient map and one flux map, and the latter acts on every Dirichlet test on
one common full-measure time set. -/
theorem exists_gradient_product_dual_pairings {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b τ : ℝ} (hbt : b < τ) :
    (∀ z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          timeSliceGradientMap hn p ho hb b τ z (x, t) = (z t).gradientLp x) ∧
    (∀ z, ‖timeSliceGradientMap hn p ho hb b τ z‖ = ‖z‖) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (q : ℝ≥0∞) [Fact (1 ≤ q)]
      (f : Lp E q (volume.restrict (D ×ˢ Ioo b τ))),
        ‖spaceTimeCylinderLpEquiv hbt q f‖ = ‖f‖ ∧
        (spaceTimeCylinderLpEquiv hbt q f =ᵐ[
          PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ]
            fun z => f (z.1, z.2.val)) ∧
        ∀ g : Lp E q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ),
          ‖(spaceTimeCylinderLpEquiv hbt q).symm g‖ = ‖g‖) ∧
    (∀ f : PParabolic.Space n × ℝ → ℝ,
      (∫ z, f (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ) =
      (∫ z, f z ∂volume.restrict (D ×ˢ Ioo b τ))) ∧
    (‖fluxFunctionalMap hn p ho hb b τ‖ ≤ 1) ∧
    (∀ F : Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          Integrable (fun x => inner ℝ (F (x, t)) (η.gradientLp x))
            (PParabolic.FunctionSpaces.spatialMeasure D) ∧
          fluxFunctionalMap hn p ho hb b τ F t η =
            ∫ x, inner ℝ (F (x, t)) (η.gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨hgradSections, hgradNorm⟩ :=
    timeSliceGradientIsometry_apply hn p ho hb b τ
  obtain ⟨hLambdaNorm, hLambda⟩ := fluxFunctionalMapOnProduct_apply hn p ho hb b τ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [timeSliceGradientMap] using hgradSections
  · simpa only [timeSliceGradientMap] using hgradNorm
  · intro E instE instES q hq f
    let e := spaceTimeCylinderLpEquiv (D := D) hbt q (E := E)
    refine ⟨e.norm_map f, ?_, ?_⟩
    · rw [spaceTimeCylinderLpEquiv_apply]
      exact Lp.coeFn_compMeasurePreserving f
        (measurePreserving_cylinderProductToSpaceTime D b τ)
    · intro g
      exact e.symm.norm_map g
  · intro f
    exact integral_comp_cylinderProductToSpaceTime D b τ f
  · simpa only [fluxFunctionalMap] using hLambdaNorm
  · simpa only [fluxFunctionalMap] using hLambda

end PParabolic.Equation.Internal
end

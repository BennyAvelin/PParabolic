/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.Equation.Weak.TruncatedEnergySteps
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Regularity.Continuity.BackgroundTranslationIntegrals
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace Wiener

private theorem dr1_1_translate_raw_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (x₀ : PParabolic.Space n) :
    PParabolic.IsWeakSupersolutionWith p
        ((fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U)
        (fun z => u (x₀+z.1,z.2)) (fun z => G (x₀+z.1,z.2)) ∧
      IsOpen ((fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U) := by
  have hraw := (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hu) (x₀,0))
  have hT : Continuous (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) := by fun_prop
  refine ⟨?_, hU.preimage hT⟩
  · have hpair (z : PParabolic.Space n × ℝ) :
        (x₀,0)+z = (x₀+z.1,z.2) := by
      rcases z with ⟨x,t⟩
      change (x₀+x,(0:ℝ)+t) = (x₀+x,t)
      simp
    simpa only [hpair] using hraw

private theorem dr1_1_centered_cube_preimage {n : ℕ} (x₀ : PParabolic.Space n) (R : ℝ) :
    (fun x : PParabolic.Space n => x₀+x) ⁻¹' {y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} =
      {x : PParabolic.Space n | ∀ i, |x i| < R} := by
  ext x
  simp only [mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h i
    simpa only [Pi.add_apply, add_sub_cancel_left] using h i
  · intro h i
    simpa only [Pi.add_apply, add_sub_cancel_left] using h i

private theorem dr1_1_centered_cylinder_preimage {n : ℕ} (x₀ : PParabolic.Space n) (R a b : ℝ) :
    (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹'
        ({y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} ×ˢ Ioo a b) =
      {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b := by
  have hcube := dr1_1_centered_cube_preimage x₀ R
  ext z
  rcases z with ⟨x,t⟩
  change (x₀+x,t) ∈
      ({y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} ×ˢ Ioo a b) ↔
    (x,t) ∈ ({x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b)
  simp only [Set.mem_prod]
  have hx : (x₀+x) ∈ {y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} ↔
      x ∈ {x : PParabolic.Space n | ∀ i, |x i| < R} := by
    change x ∈ (fun y : PParabolic.Space n => x₀+y) ⁻¹'
        {y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} ↔ _
    rw [hcube]
  rw [hx]

private theorem dr1_1_translate_raw_open_and_cube {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (x₀ : PParabolic.Space n) (R a b : ℝ) :
    PParabolic.IsWeakSupersolutionWith p
        ((fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U)
        (fun z => u (x₀+z.1,z.2)) (fun z => G (x₀+z.1,z.2)) ∧
      IsOpen ((fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U) ∧
      (fun x : PParabolic.Space n => x₀+x) ⁻¹'
          {y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} =
        {x : PParabolic.Space n | ∀ i, |x i| < R} ∧
      (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹'
          ({y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} ×ˢ Ioo a b) =
        {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b := by
  obtain ⟨hraw,hopen⟩ := dr1_1_translate_raw_supersolution p U hU u G hu x₀
  exact ⟨hraw,hopen,dr1_1_centered_cube_preimage x₀ R,
    dr1_1_centered_cylinder_preimage x₀ R a b⟩

private theorem dr1_1_translate_cutoff_properties {n : ℕ} (x₀ : PParabolic.Space n) (R a b : ℝ)
    (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L ζ)
    (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupp : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R})
    (hζbottom : ∀ x, ζ (x,a) = 0) :
    LipschitzWith L (fun z : PParabolic.Space n × ℝ => ζ (x₀+z.1,z.2)) ∧
      (∀ z : PParabolic.Space n × ℝ, 0 ≤ ζ (x₀+z.1,z.2) ∧ ζ (x₀+z.1,z.2) ≤ 1) ∧
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x₀+x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i| < R}) ∧
      (∀ t, Function.support (fun x : PParabolic.Space n => ζ (x₀+x,t)) =
        (Homeomorph.addLeft x₀) ⁻¹' Function.support (fun x => ζ (x,t))) ∧
      (∀ t, closure (Function.support (fun x : PParabolic.Space n => ζ (x₀+x,t))) =
        (Homeomorph.addLeft x₀) ⁻¹' closure (Function.support (fun x => ζ (x,t)))) ∧
      (∀ x, ζ (x₀+x,a) = 0) := by
  have hT : LipschitzWith 1 (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hd : dist (x₀+z.1,z.2) (x₀+w.1,w.2) = dist z w := by
      simp only [Prod.dist_eq, dist_add_left]
    rw [hd]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := hζ.comp hT
    simpa only [mul_one, Function.comp_def] using hh
  · intro z
    exact hζ01 (x₀+z.1,z.2)
  · intro t ht
    let e : PParabolic.Space n ≃ₜ PParabolic.Space n := Homeomorph.addLeft x₀
    have he : (fun x : PParabolic.Space n => ζ (x₀+x,t)) =
        (fun x : PParabolic.Space n => ζ (x,t)) ∘ e := by
      funext x
      rfl
    calc
      tsupport (fun x : PParabolic.Space n => ζ (x₀+x,t)) =
          e ⁻¹' tsupport (fun x : PParabolic.Space n => ζ (x,t)) := by
        rw [he, tsupport_comp_eq_preimage]
      _ ⊆ e ⁻¹' closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R} :=
        Set.preimage_mono (hζsupp t ht)
      _ = closure (e ⁻¹' {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R}) :=
        e.preimage_closure _
      _ = closure {x : PParabolic.Space n | ∀ i, |x i| < R} := by
        have hpre : e ⁻¹' {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R} =
            {x : PParabolic.Space n | ∀ i, |x i| < R} := by
          change (fun x : PParabolic.Space n => x₀+x) ⁻¹'
              {y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} = _
          exact dr1_1_centered_cube_preimage x₀ R
        rw [hpre]
  · intro t
    let e : PParabolic.Space n ≃ₜ PParabolic.Space n := Homeomorph.addLeft x₀
    ext x
    simp [Function.mem_support]
  · intro t
    let e : PParabolic.Space n ≃ₜ PParabolic.Space n := Homeomorph.addLeft x₀
    have hsup : Function.support (fun x : PParabolic.Space n => ζ (x₀+x,t)) =
        e ⁻¹' Function.support (fun x : PParabolic.Space n => ζ (x,t)) := by
      ext x
      simp [Function.mem_support, e]
    rw [hsup, ← e.preimage_closure]
  · intro x
    exact hζbottom (x₀+x)

private theorem dr1_1_step1_assertions {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (x₀ : PParabolic.Space n) (R a b : ℝ)
    (hQ : {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R} ×ˢ Ioo a b ⊆ U)
    (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L ζ)
    (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupp : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R})
    (hζbottom : ∀ x, ζ (x,a) = 0) :
    PParabolic.IsWeakSupersolutionWith p
        ((fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U)
        (fun z => u (x₀+z.1,z.2)) (fun z => G (x₀+z.1,z.2)) ∧
      IsOpen ((fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U) ∧
      {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b ⊆
        (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U ∧
      LipschitzWith L (fun z : PParabolic.Space n × ℝ => ζ (x₀+z.1,z.2)) ∧
      (∀ z : PParabolic.Space n × ℝ,
        0 ≤ ζ (x₀+z.1,z.2) ∧ ζ (x₀+z.1,z.2) ≤ 1) ∧
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x₀+x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i| < R}) ∧
      (∀ t, Function.support (fun x : PParabolic.Space n => ζ (x₀+x,t)) =
        (Homeomorph.addLeft x₀) ⁻¹' Function.support (fun x => ζ (x,t))) ∧
      (∀ t, closure (Function.support (fun x : PParabolic.Space n => ζ (x₀+x,t))) =
        (Homeomorph.addLeft x₀) ⁻¹' closure (Function.support (fun x => ζ (x,t)))) ∧
      (∀ x, ζ (x₀+x,a) = 0) ∧
      (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹'
          ({y : PParabolic.Space n | ∀ i, |y i-x₀ i| < R} ×ˢ Ioo a b) =
        {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b := by
  obtain ⟨hraw,hopen⟩ := dr1_1_translate_raw_supersolution p U hU u G hu x₀
  obtain ⟨hLip,h01,hsupp,hsuppEq,hclosureEq,hbottom⟩ :=
    dr1_1_translate_cutoff_properties x₀ R a b ζ L hζ hζ01 hζsupp hζbottom
  have hQ' : {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b ⊆
      (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U := by
    intro z hz
    change (x₀+z.1,z.2) ∈ U
    apply hQ
    refine ⟨?_,hz.2⟩
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using hz.1 i
  exact ⟨hraw,hopen,hQ',hLip,h01,hsupp,hsuppEq,hclosureEq,hbottom,
    dr1_1_centered_cylinder_preimage x₀ R a b⟩

private theorem dr1_1_original_truncation_weak_gradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ) :
    ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ U →
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          PParabolic.FunctionSpaces.HasWeakGradientOn D
            (fun x => max (k-u (x,t)) 0)
            (fun x i => if u (x,t) < k then -G (x,t) i else 0) := by
  have htr := hu.1.lower_positivePart k
  intro D hD hc a b hab hQ
  have hgrad := (htr.2.2 D hD hc a b hab hQ).weakGradient
  filter_upwards [hgrad] with t ht
  intro i
  have hfield : (fun x : PParabolic.Space n =>
      (if u (x,t) < k then -G (x,t) else 0).ofLp i) =ᵐ[volume.restrict D]
      (fun x => if u (x,t) < k then -(G (x,t)).ofLp i else 0) := by
    filter_upwards [] with x
    by_cases hx : u (x,t) < k <;> simp [hx]
  exact (ht i).congr_ae (Filter.Eventually.of_forall fun _ => rfl) hfield

private theorem dr1_1_translated_truncation_weak_gradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (x₀ : PParabolic.Space n) (k : ℝ) :
    ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ a b : ℝ, a < b →
        closure D ×ˢ Icc a b ⊆
          (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) ⁻¹' U →
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          PParabolic.FunctionSpaces.HasWeakGradientOn D
            (fun x => max (k-u (x₀+x,t)) 0)
            (fun x i => if u (x₀+x,t) < k then -G (x₀+x,t) i else 0) := by
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀+z.1,z.2)
  have hu' := (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hu) (x₀,0))
  have htr := hu'.1.lower_positivePart k
  intro D hD hc a b hab hQ
  have hQadd : closure D ×ˢ Icc a b ⊆
      (fun z : PParabolic.Space n × ℝ => (x₀,0)+z) ⁻¹' U := by
    intro z hz
    change (x₀,0)+z ∈ U
    have h := hQ hz
    have heq : (x₀,0)+z = (x₀+z.1,z.2) := by
      rcases z with ⟨x,t⟩
      simp
    rw [heq]
    exact h
  have hgrad := (htr.2.2 D hD hc a b hab hQadd).weakGradient
  filter_upwards [hgrad] with t ht
  have hpair (x : PParabolic.Space n) : (x₀,0)+(x,t) = (x₀+x,t) := by simp
  intro i
  have hvalue :
      (fun x => max (k-u ((x₀,0)+(x,t))) 0) =ᵐ[volume.restrict D]
        (fun x => max (k-u (x₀+x,t)) 0) := by
    filter_upwards [] with x
    rw [hpair x]
  have hgradEq :
      (fun x => (if u ((x₀,0)+(x,t)) < k then -G ((x₀,0)+(x,t)) else 0).ofLp i) =ᵐ[
        volume.restrict D] (fun x =>
          if u (x₀+x,t) < k then -(G (x₀+x,t)).ofLp i else 0) := by
    filter_upwards [] with x
    rw [hpair x]
    by_cases hx : u (x₀+x,t) < k <;> simp [hx]
  exact (ht i).congr_ae hvalue hgradEq

theorem _root_.PParabolic.Regularity.Internal.dr1_1_derivative_and_truncation_translation_identities {n : ℕ}
    (x₀ : PParabolic.Space n) (D : Set (PParabolic.Space n)) (hD : MeasurableSet D) (a b : ℝ)
    (ζ u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ)
    (L : ℝ≥0) (hζ : LipschitzWith L ζ) :
    MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2))
      (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), DifferentiableAt ℝ ζ z) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      DifferentiableAt ℝ (fun y => ζ (x₀+y.1,y.2)) z) ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun y => ζ (x₀+y.1,y.2)) z =
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x₀+z.1,z.2) ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (fun y => ζ (x₀+y.1,y.2)) z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x₀+z.1,z.2) ∧
      ((fun y => if (fun w => u (x₀+w.1,w.2)) y < k then
          -(fun w => G (x₀+w.1,w.2)) y else 0) z) =
        (fun y => if u y < k then -G y else 0) (x₀+z.1,z.2)) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hspace : MeasurePreserving (fun x : PParabolic.Space n => x₀+x)
      (volume : Measure (PParabolic.Space n)) volume :=
    measurePreserving_add_left (volume : Measure (PParabolic.Space n)) x₀
  have hprod := hspace.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hmp : MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2))
      (volume : Measure (PParabolic.Space n × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  refine ⟨hmp,hζ.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ))), ?_, ?_⟩
  · have hT : LipschitzWith 1 (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2)) := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      have hd : dist (x₀+z.1,z.2) (x₀+w.1,w.2) = dist z w := by
        simp only [Prod.dist_eq, dist_add_left]
      rw [hd]
      simp
    have hζ' := hζ.comp hT
    have hζ'' : LipschitzWith L (fun y : PParabolic.Space n × ℝ => ζ (x₀+y.1,y.2)) := by
      simpa only [mul_one, Function.comp_def] using hζ'
    exact hζ''.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ)))
  · intro z
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translation_energy_identities
      x₀ D hD a b ζ u G k).2.2.2 z

theorem _root_.PParabolic.Regularity.Internal.dr1_1_integral_translation_identities {n : ℕ}
    (x₀ : PParabolic.Space n) (D : Set (PParabolic.Space n)) (hD : MeasurableSet D) (a b : ℝ)
    (ζ u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ) :
    MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D) a b)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∀ (f : PParabolic.Space n × ℝ → ℝ≥0∞) (t : ℝ), t ∈ Ioo a b →
        (∫⁻ x in ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D), f (x₀+x,t) ∂volume) =
        ∫⁻ x in D, f (x,t) ∂volume) ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
        (∫⁻ z, f (x₀+z.1,z.2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D) a b) =
        ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
        essSup (fun t => ∫⁻ x in ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D),
          f (x₀+x,t)) (volume.restrict (Ioo a b)) =
        essSup (fun t => ∫⁻ x in D, f (x,t)) (volume.restrict (Ioo a b))) := by
  let h := PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translation_energy_identities x₀ D hD a b ζ u G k
  have hspace : MeasurePreserving (fun x : PParabolic.Space n => x₀+x)
      (volume.restrict ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D)) (volume.restrict D) :=
    (measurePreserving_add_left (volume : Measure (PParabolic.Space n)) x₀).restrict_preimage hD
  have hemb : MeasurableEmbedding (fun x : PParabolic.Space n => x₀+x) :=
    (Homeomorph.addLeft x₀).measurableEmbedding
  exact ⟨h.1, (by intro f t _ht; exact hspace.lintegral_comp_emb hemb (fun x => f (x,t))),
    h.2.1,h.2.2.1⟩

theorem _root_.PParabolic.Regularity.Internal.dr1_1_raw_witness_of_weak_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G :=
  (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu

theorem _root_.PParabolic.Regularity.Internal.dr1_1_translated_energy_composition (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (hu : PParabolic.IsWeakSupersolutionWith p U u G) →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      (hζ : LipschitzWith L ζ) →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R}) →
      (∀ x, ζ (x,a) = 0) →
      let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
      let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀+z.1,z.2)
      let u' : PParabolic.Space n × ℝ → ℝ := fun z => u (τ z)
      let G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (τ z)
      let ζ' : PParabolic.Space n × ℝ → ℝ := fun z => ζ (τ z)
      PParabolic.IsWeakSupersolutionWith p (τ ⁻¹' U) u' G' ∧
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k-u (x,t)) 0)
              (fun x i => if u (x,t) < k then -G (x,t) i else 0)) ∧
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ τ ⁻¹' U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k-u' (x,t)) 0)
              (fun x i => if u' (x,t) < k then -G' (x,t) i else 0)) ∧
      ((essSup (fun t => ∫⁻ x in D₀,
          ENNReal.ofReal (ζ' (x,t)^q*(max (k-u' (x,t)) 0)^2))
          (volume.restrict (Ioo a b))) +
        (∫⁻ z, ENNReal.ofReal
          (ζ' z^q*‖if u' z < k then -G' z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) ≤
        ENNReal.ofReal C *
          (∫⁻ z, ENNReal.ofReal
            ((max (k-u' z) 0)^p.val*ζ' z^(q-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
              (max (k-u' z) 0)^2*ζ' z^(q-1)*
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b)) ∧
      ((essSup (fun t => ∫⁻ x in D₀,
          ENNReal.ofReal (ζ' (x,t)^q*(max (k-u' (x,t)) 0)^2))
          (volume.restrict (Ioo a b))) +
        (∫⁻ z, ENNReal.ofReal
          (ζ' z^q*‖if u' z < k then -G' z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
        (essSup (fun t => ∫⁻ x in D₁,
          ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
          (volume.restrict (Ioo a b))) +
        (∫⁻ z, ENNReal.ofReal
          (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
      (ENNReal.ofReal C *
          (∫⁻ z, ENNReal.ofReal
            ((max (k-u' z) 0)^p.val*ζ' z^(q-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
              (max (k-u' z) 0)^2*ζ' z^(q-1)*
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
        ENNReal.ofReal C *
          (∫⁻ z, ENNReal.ofReal
            ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
              (max (k-u z) 0)^2*ζ z^(q-1)*
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
      ((essSup (fun t => ∫⁻ x in D₁,
          ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
          (volume.restrict (Ioo a b))) +
        (∫⁻ z, ENNReal.ofReal
          (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ≤
        ENNReal.ofReal C *
          (∫⁻ z, ENNReal.ofReal
            ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
              (max (k-u z) 0)^2*ζ z^(q-1)*
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) := by
  obtain ⟨C,hC,hEnergy⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended_open_source p q hq
  refine ⟨C,hC,?_⟩
  intro n _hn U hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
  let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
  let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀+z.1,z.2)
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u (τ z)
  let G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (τ z)
  let ζ' : PParabolic.Space n × ℝ → ℝ := fun z => ζ (τ z)
  obtain ⟨hu',hU'⟩ := Wiener.dr1_1_translate_raw_supersolution p U hU u G hu x₀
  have hD₁open : IsOpen D₁ := by
    have heq : D₁ = ⋂ i : Fin n, {x : PParabolic.Space n | |x i-x₀ i| < R} := by
      ext x
      simp [D₁]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hD₁meas : MeasurableSet D₁ := hD₁open.measurableSet
  have hpre : (fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁ = D₀ := by
    simpa only [D₁,D₀] using Wiener.dr1_1_centered_cube_preimage x₀ R
  have hQ' : D₀ ×ˢ Ioo a b ⊆ (fun z : PParabolic.Space n × ℝ => τ z) ⁻¹' U := by
    intro z hz
    change τ z ∈ U
    apply hQ
    refine ⟨?_,hz.2⟩
    intro i
    have hi := hz.1 i
    change |(x₀+z.1) i-x₀ i| < R
    simpa only [Pi.add_apply, add_sub_cancel_left] using hi
  obtain ⟨hζ'Lip,hζ'01,hζ'supp,_hsuppEq,_hclosureEq,hζ'bottom⟩ :=
    Wiener.dr1_1_translate_cutoff_properties x₀ R a b ζ L hζ hζ01 hζsupp hζbottom
  have hcenter := hEnergy n (τ ⁻¹' U) hU' u' G' hu' R a b k hR hab hQ' ζ' L
    hζ'Lip hζ'01 hζ'supp hζ'bottom
  have hshift := PParabolic.Regularity.Internal.dr1_1_integral_translation_identities x₀ D₁ hD₁meas a b ζ u G k
  have hderiv := PParabolic.Regularity.Internal.dr1_1_derivative_and_truncation_translation_identities
    x₀ D₁ hD₁meas a b ζ u G k L hζ
  let f₀ : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (ζ z^q*(max (k-u z) 0)^2)
  let f₁ : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
  let f₂ : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
      (max (k-u z) 0)^2*ζ z^(q-1)*
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
  have hsup :
      essSup (fun t => ∫⁻ x in D₀,
        ENNReal.ofReal (ζ' (x,t)^q*(max (k-u' (x,t)) 0)^2))
        (volume.restrict (Ioo a b)) =
      essSup (fun t => ∫⁻ x in D₁,
        ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
        (volume.restrict (Ioo a b)) := by
    have hh := hshift.2.2.2 f₀
    rw [hpre] at hh
    simpa only [f₀,ζ',u',τ] using hh
  have hgrad :
      (∫⁻ z, ENNReal.ofReal
        (ζ' z^q*‖if u' z < k then -G' z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
      ∫⁻ z, f₁ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b := by
    have hh := hshift.2.2.1 f₁
    rw [hpre] at hh
    calc
      _ = ∫⁻ z, f₁ (τ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b := by
        apply lintegral_congr_ae
        filter_upwards with z
        dsimp [f₁,ζ',u',G',τ]
      _ = _ := hh
  have hrhs :
      (∫⁻ z, ENNReal.ofReal
        ((max (k-u' z) 0)^p.val*ζ' z^(q-p.val)*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
          (max (k-u' z) 0)^2*ζ' z^(q-1)*
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
      ∫⁻ z, f₂ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b := by
    have hh := hshift.2.2.1 f₂
    rw [hpre] at hh
    calc
      _ = ∫⁻ z, f₂ (τ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b := by
        apply lintegral_congr_ae
        filter_upwards with z
        dsimp [f₂,ζ',u',τ]
        rw [(hderiv.2.2.2 z).1, (hderiv.2.2.2 z).2.1]
      _ = _ := hh
  have hleft :
      (essSup (fun t => ∫⁻ x in D₀,
        ENNReal.ofReal (ζ' (x,t)^q*(max (k-u' (x,t)) 0)^2))
        (volume.restrict (Ioo a b))) +
      (∫⁻ z, ENNReal.ofReal
        (ζ' z^q*‖if u' z < k then -G' z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
      (essSup (fun t => ∫⁻ x in D₁,
        ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
        (volume.restrict (Ioo a b))) +
      (∫⁻ z, ENNReal.ofReal
        (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) := by
    rw [hsup,hgrad]
  have hright : ENNReal.ofReal C *
      (∫⁻ z, ENNReal.ofReal
        ((max (k-u' z) 0)^p.val*ζ' z^(q-p.val)*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z‖^p.val +
          (max (k-u' z) 0)^2*ζ' z^(q-1)*
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
      ENNReal.ofReal C *
        (∫⁻ z, ENNReal.ofReal
          ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            (max (k-u z) 0)^2*ζ z^(q-1)*
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) := by
    simpa only [f₂] using
      congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal C * r) hrhs
  have htranslated := hcenter
  rw [hsup,hgrad,hrhs] at htranslated
  dsimp only [D₁,D₀,τ,u',G',ζ']
  have htrGradOriginal := Wiener.dr1_1_original_truncation_weak_gradient p U u G hu k
  have htrGrad := Wiener.dr1_1_translated_truncation_weak_gradient p U u G hu x₀ k
  have htrGrad' : ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ τ ⁻¹' U →
        ∀ᵐ t ∂volume.restrict (Ioo c d),
          PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (k-u' (x,t)) 0)
            (fun x i => if u' (x,t) < k then -G' (x,t) i else 0) := by
    simpa only [u',G',τ] using htrGrad
  exact ⟨hu',htrGradOriginal,htrGrad',hcenter,hleft,hright,htranslated⟩

/-- Assuming `hraw` gives a raw weak supersolution pair, the derivative,
gradient, integral, and energy identities hold, including fixed-time spatial
changes of variables. -/
private theorem dr1_1_step2_prescribed_raw_composition (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (hraw : PParabolic.IsWeakSupersolutionWith p U u G) →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      (hζ : LipschitzWith L ζ) →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R}) →
      (∀ x, ζ (x,a) = 0) →
      let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
      let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀+z.1,z.2)
      MeasurePreserving τ (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), DifferentiableAt ℝ ζ z) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        DifferentiableAt ℝ (fun y => ζ (x₀+y.1,y.2)) z) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (fun y => ζ (x₀+y.1,y.2)) z =
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x₀+z.1,z.2) ∧
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (fun y => ζ (x₀+y.1,y.2)) z =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x₀+z.1,z.2) ∧
          ((fun y => if (fun w => u (x₀+w.1,w.2)) y < k then
              -(fun w => G (x₀+w.1,w.2)) y else 0) z) =
            (fun y => if u y < k then -G y else 0) (x₀+z.1,z.2)) ∧
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ τ ⁻¹' U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k-u (τ (x,t))) 0)
              (fun x i => if u (τ (x,t)) < k then -G (τ (x,t)) i else 0)) ∧
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k-u (x,t)) 0)
              (fun x i => if u (x,t) < k then -G (x,t) i else 0)) ∧
      MeasurePreserving τ (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
        MeasurePreserving τ
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁) a b)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
        (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
          (∫⁻ z, f (τ z)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁) a b) =
          ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
        (∀ (f : PParabolic.Space n × ℝ → ℝ≥0∞) (t : ℝ), t ∈ Ioo a b →
          (∫⁻ x in D₀, f (x₀+x,t) ∂volume) = ∫⁻ x in D₁, f (x,t) ∂volume) ∧
        (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
          essSup (fun t => ∫⁻ x in ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁),
            f (x₀+x,t)) (volume.restrict (Ioo a b)) =
          essSup (fun t => ∫⁻ x in D₁, f (x,t)) (volume.restrict (Ioo a b))) ∧
        PParabolic.IsWeakSupersolutionWith p (τ ⁻¹' U)
          (fun z => u (τ z)) (fun z => G (τ z)) ∧
        ((essSup (fun t => ∫⁻ x in D₀,
            ENNReal.ofReal (ζ (x₀+x,t)^q*(max (k-u (x₀+x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ (τ z)^q*‖if u (τ z) < k then -G (τ z) else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) ≤
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u (τ z)) 0)^p.val*ζ (τ z)^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ (τ y)) z‖^p.val +
                (max (k-u (τ z)) 0)^2*ζ (τ z)^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => ζ (τ y)) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b)) ∧
        ((essSup (fun t => ∫⁻ x in D₀,
            ENNReal.ofReal (ζ (x₀+x,t)^q*(max (k-u (x₀+x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ (τ z)^q*‖if u (τ z) < k then -G (τ z) else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
          (essSup (fun t => ∫⁻ x in D₁,
            ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
        (ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u (τ z)) 0)^p.val*ζ (τ z)^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ (τ y)) z‖^p.val +
                (max (k-u (τ z)) 0)^2*ζ (τ z)^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => ζ (τ y)) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                (max (k-u z) 0)^2*ζ z^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
        ((essSup (fun t => ∫⁻ x in D₁,
            ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ≤
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                (max (k-u z) 0)^2*ζ z^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) := by
  obtain ⟨C,hC,hmain⟩ := PParabolic.Regularity.Internal.dr1_1_translated_energy_composition p q hq
  refine ⟨C,hC,?_⟩
  intro n hn U hU u G hraw x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
  let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
  let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀+z.1,z.2)
  have hD₁open : IsOpen D₁ := by
    have heq : D₁ = ⋂ i : Fin n, {x : PParabolic.Space n | |x i-x₀ i| < R} := by
      ext x
      simp [D₁]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hD₁meas : MeasurableSet D₁ := hD₁open.measurableSet
  have hpre : (fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁ = D₀ := by
    simpa only [D₁,D₀] using dr1_1_centered_cube_preimage x₀ R
  have hderiv := PParabolic.Regularity.Internal.dr1_1_derivative_and_truncation_translation_identities
    x₀ D₁ hD₁meas a b ζ u G k L hζ
  have hshift := PParabolic.Regularity.Internal.dr1_1_integral_translation_identities
    x₀ D₁ hD₁meas a b ζ u G k
  have hslice : ∀ (f : PParabolic.Space n × ℝ → ℝ≥0∞) (t : ℝ), t ∈ Ioo a b →
      (∫⁻ x in D₀, f (x₀+x,t) ∂volume) = ∫⁻ x in D₁, f (x,t) ∂volume := by
    intro f t ht
    rw [← hpre]
    exact hshift.2.1 f t ht
  have hparent := hmain n hn U hU u G hraw x₀ R a b k hR hab hQ ζ L
    hζ hζ01 hζsupp hζbottom
  exact ⟨hderiv.1,hderiv.2.1,hderiv.2.2.1,hderiv.2.2.2,
    hparent.2.2.1,hparent.2.1,
    hderiv.1,hshift.1,hshift.2.2.1,hslice,hshift.2.2.2,
    hparent.1,hparent.2.2.2.1,hparent.2.2.2.2.1,
    hparent.2.2.2.2.2.1,hparent.2.2.2.2.2.2⟩


/-- For every raw weak supersolution pair (`hraw`), the source identities hold;
every weak supersolution also has a raw gradient representative with these
identities. -/
private theorem dr1_1_step2_composition (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        let Step2Result (u : PParabolic.Space n × ℝ → ℝ)
            (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
      (hζ : LipschitzWith L ζ) →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R}) →
      (∀ x, ζ (x,a) = 0) →
      let D₁ : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
      let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
      let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀+z.1,z.2)
      MeasurePreserving τ (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)), DifferentiableAt ℝ ζ z) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
        DifferentiableAt ℝ (fun y => ζ (x₀+y.1,y.2)) z) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (fun y => ζ (x₀+y.1,y.2)) z =
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x₀+z.1,z.2) ∧
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              (fun y => ζ (x₀+y.1,y.2)) z =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x₀+z.1,z.2) ∧
          ((fun y => if (fun w => u (x₀+w.1,w.2)) y < k then
              -(fun w => G (x₀+w.1,w.2)) y else 0) z) =
            (fun y => if u y < k then -G y else 0) (x₀+z.1,z.2)) ∧
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ τ ⁻¹' U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k-u (τ (x,t))) 0)
              (fun x i => if u (τ (x,t)) < k then -G (τ (x,t)) i else 0)) ∧
      (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
        ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
          ∀ᵐ t ∂volume.restrict (Ioo c d),
            PParabolic.FunctionSpaces.HasWeakGradientOn D
              (fun x => max (k-u (x,t)) 0)
              (fun x i => if u (x,t) < k then -G (x,t) i else 0)) ∧
      MeasurePreserving τ (volume : Measure (PParabolic.Space n × ℝ)) volume ∧
        MeasurePreserving τ
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁) a b)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
        (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
          (∫⁻ z, f (τ z)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁) a b) =
          ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ∧
        (∀ (f : PParabolic.Space n × ℝ → ℝ≥0∞) (t : ℝ), t ∈ Ioo a b →
          (∫⁻ x in D₀, f (x₀+x,t) ∂volume) = ∫⁻ x in D₁, f (x,t) ∂volume) ∧
        (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
          essSup (fun t => ∫⁻ x in ((fun x : PParabolic.Space n => x₀+x) ⁻¹' D₁),
            f (x₀+x,t)) (volume.restrict (Ioo a b)) =
          essSup (fun t => ∫⁻ x in D₁, f (x,t)) (volume.restrict (Ioo a b))) ∧
        PParabolic.IsWeakSupersolutionWith p (τ ⁻¹' U)
          (fun z => u (τ z)) (fun z => G (τ z)) ∧
        ((essSup (fun t => ∫⁻ x in D₀,
            ENNReal.ofReal (ζ (x₀+x,t)^q*(max (k-u (x₀+x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ (τ z)^q*‖if u (τ z) < k then -G (τ z) else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) ≤
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u (τ z)) 0)^p.val*ζ (τ z)^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ (τ y)) z‖^p.val +
                (max (k-u (τ z)) 0)^2*ζ (τ z)^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => ζ (τ y)) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b)) ∧
        ((essSup (fun t => ∫⁻ x in D₀,
            ENNReal.ofReal (ζ (x₀+x,t)^q*(max (k-u (x₀+x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ (τ z)^q*‖if u (τ z) < k then -G (τ z) else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
          (essSup (fun t => ∫⁻ x in D₁,
            ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
        (ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u (τ z)) 0)^p.val*ζ (τ z)^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => ζ (τ y)) z‖^p.val +
                (max (k-u (τ z)) 0)^2*ζ (τ z)^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => ζ (τ y)) z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                (max (k-u z) 0)^2*ζ z^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b)) ∧
        ((essSup (fun t => ∫⁻ x in D₁,
            ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
            (volume.restrict (Ioo a b))) +
          (∫⁻ z, ENNReal.ofReal
            (ζ z^q*‖if u z < k then -G z else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b) ≤
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal
              ((max (k-u z) 0)^p.val*ζ z^(q-p.val)*
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                (max (k-u z) 0)^2*ζ z^(q-1)*
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₁ a b));
        (∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p U u G → Step2Result u G) ∧
        (∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
            ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.IsWeakSupersolutionWith p U u G ∧ Step2Result u G) := by
  obtain ⟨C,hC,hraw⟩ := dr1_1_step2_prescribed_raw_composition p q hq
  refine ⟨C,hC,?_⟩
  intro n hn U hU
  dsimp only
  refine ⟨hraw n hn U hU,?_⟩
  intro u hu
  obtain ⟨G,hG⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  exact ⟨G,hG,hraw n hn U hU u G hG⟩

end Wiener

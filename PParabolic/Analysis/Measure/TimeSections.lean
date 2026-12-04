/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.MeasureTheory.Integral.Prod
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Restricted product measure and Fubini interfaces for time sections. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory Set

namespace PParabolic.Analysis

/-- The product-measure and section interface for space-time cylinders; see
(manuscript, `full:thm:weak-harnack`). -/
structure RestrictedTimeSectionFacts {n : ℕ}
    (D : Set (PParabolic.Space n)) (a d : ℝ) : Prop where
  /-- The raw restricted volume is the product of the spatial and time
  restrictions (manuscript, `full:thm:weak-harnack`). -/
  measure_eq_product :
    volume.restrict (PParabolic.spaceTimeCylinder D a d) =
      (volume.restrict D).prod (volume.restrict (Ioo a d))
  /-- Raw product-a.e. statements have time-first spatial sections (manuscript,
  `full:thm:weak-harnack`). -/
  raw_ae_sections :
    ∀ {P : PParabolic.Space n × ℝ → Prop},
      (∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D a d), P y) →
      ∀ᵐ t ∂volume.restrict (Ioo a d),
        ∀ᵐ x ∂volume.restrict D, P (x, t)
  /-- Product-integrable values have integrable spatial sections for almost
  every time (manuscript, `full:thm:weak-harnack`). -/
  integrable_sections :
    ∀ {E : Type} [NormedAddCommGroup E]
      (f : PParabolic.Space n × ℝ → E),
      Integrable f (volume.restrict (PParabolic.spaceTimeCylinder D a d)) →
      ∀ᵐ t ∂volume.restrict (Ioo a d),
        Integrable (fun x : PParabolic.Space n => f (x, t)) (volume.restrict D)
  /-- For real- or Hilbert-valued representatives, spatial section equality and
  joint AEStronglyMeasurability imply product-a.e. equality (manuscript,
  `full:thm:weak-harnack`). -/
  ae_eq_of_sections :
    ∀ {E : Type} [NormedAddCommGroup E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      {f g : PParabolic.Space n × ℝ → E},
      AEStronglyMeasurable f (volume.restrict (PParabolic.spaceTimeCylinder D a d)) →
      AEStronglyMeasurable g (volume.restrict (PParabolic.spaceTimeCylinder D a d)) →
      (∀ᵐ t ∂volume.restrict (Ioo a d),
        ∀ᵐ x ∂volume.restrict D, f (x, t) = g (x, t)) →
      f =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D a d)] g

/-- Assemble the restricted-product identity, Fubini section statements, and
the converse from sectionwise equality; see (manuscript,
`full:thm:weak-harnack`). -/
theorem restricted_time_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (a d : ℝ) (_had : a < d) :
    RestrictedTimeSectionFacts D a d := by
  have hmeasure :
      volume.restrict (PParabolic.spaceTimeCylinder D a d) =
        (volume.restrict D).prod (volume.restrict (Ioo a d)) := by
    rw [PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine ⟨hmeasure, ?_, ?_, ?_⟩
  · intro P hP
    have hprod :
        ∀ᵐ y ∂((volume.restrict D).prod (volume.restrict (Ioo a d))), P y := by
      rw [← hmeasure]
      exact hP
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo a d))
        (ν := volume.restrict D)).quasiMeasurePreserving.ae hprod)
  · intro E _ f hf
    have hprod : Integrable f ((volume.restrict D).prod (volume.restrict (Ioo a d))) := by
      rw [← hmeasure]
      exact hf
    exact Integrable.prod_left_ae hprod
  · intro E _ _ _ _ f g hf hg hsections
    have hfp : AEStronglyMeasurable f
        ((volume.restrict D).prod (volume.restrict (Ioo a d))) := by
      rw [← hmeasure]
      exact hf
    have hgp : AEStronglyMeasurable g
        ((volume.restrict D).prod (volume.restrict (Ioo a d))) := by
      rw [← hmeasure]
      exact hg
    have hprod : f =ᵐ[(volume.restrict D).prod (volume.restrict (Ioo a d))] g :=
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
        hfp hgp hsections
    rw [← hmeasure] at hprod
    exact hprod

end PParabolic.Analysis

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.FunctionSpaces.TimeDependent.TimeMeasureLemmas

/-! Pointwise order and comparison bounds on open space-time cylinders. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace PParabolic.FunctionSpaces.Evolution

/-- A nested almost-everywhere order between continuous cylinder profiles is
pointwise throughout the open cylinder. -/
theorem le_on_cylinder_of_continuousOn_of_ae_sections
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    {F G : PParabolic.Space n × ℝ → ℝ}
    (hF : ContinuousOn F (D ×ˢ Ioo b T))
    (hG : ContinuousOn G (D ×ˢ Ioo b T))
    (hSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, F (x,t.val) ≤ G (x,t.val)) :
    ∀ x ∈ D, ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      F (x,t.val) ≤ G (x,t.val) := by
  have hAllX : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ x ∈ D, F (x,t.val) ≤ G (x,t.val) := by
    filter_upwards [hSections] with t ht
    intro x hx
    have hFslice : ContinuousOn (fun y => F (y,t.val)) D := by
      have hmap : ContinuousOn (fun y : PParabolic.Space n => (y,t.val)) D :=
        continuousOn_id.prodMk continuousOn_const
      exact hF.comp hmap (by intro y hy; exact ⟨hy,t.property⟩)
    have hGslice : ContinuousOn (fun y => G (y,t.val)) D := by
      have hmap : ContinuousOn (fun y : PParabolic.Space n => (y,t.val)) D :=
        continuousOn_id.prodMk continuousOn_const
      exact hG.comp hmap (by intro y hy; exact ⟨hy,t.property⟩)
    exact PParabolic.Analysis.leOn_of_continuousOn_of_ae_le
      hD hFslice hGslice ht x hx
  intro x hx t
  have hAE : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      F (x,s.val) ≤ G (x,s.val) := by
    filter_upwards [hAllX] with s hs
    exact hs x hx
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let ψ : PParabolic.FunctionSpaces.Evolution.Time b T → Q := fun s =>
    ⟨(x,s.val), ⟨hx,s.property⟩⟩
  have hψ : Continuous ψ := by
    apply (continuous_const.prodMk continuous_subtype_val).subtype_mk
  have hFtime : Continuous
      (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => F (x,s.val)) := by
    have hFsub : Continuous (Q.domRestrict F) :=
      continuousOn_iff_continuous_domRestrict.mp (by simpa [Q] using hF)
    change Continuous (fun s => (Q.domRestrict F) (ψ s))
    exact hFsub.comp hψ
  have hGtime : Continuous
      (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => G (x,s.val)) := by
    have hGsub : Continuous (Q.domRestrict G) :=
      continuousOn_iff_continuous_domRestrict.mp (by simpa [Q] using hG)
    change Continuous (fun s => (Q.domRestrict G) (ψ s))
    exact hGsub.comp hψ
  exact PParabolic.FunctionSpaces.Evolution.le_of_continuous_of_ae_le_timeMeasure
    (fun s => F (x,s.val)) (fun s => G (x,s.val)) hFtime hGtime hAE t

/-- Bounds on almost-everywhere representatives of an `HPath` transfer to a
continuous profile on the open space-time cylinder. -/
theorem bounds_on_cylinder_of_continuousOn_of_ae_sections
    {n : ℕ} {D : Set (PParabolic.Space n)} {τ T : ℝ}
    (hD : IsOpen D) (P : PParabolic.FunctionSpaces.Evolution.HPath D τ T)
    (W : PParabolic.Space n × ℝ → ℝ)
    (hWcont : ContinuousOn W (D ×ˢ Ioo τ T))
    (hWrep : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time τ T ∂
      PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        W (x,t.val) = P.interior t x)
    (F G : PParabolic.Space n × ℝ → ℝ)
    (hFcont : ContinuousOn F (D ×ˢ Ioo τ T))
    (hGcont : ContinuousOn G (D ×ˢ Ioo τ T))
    (hBound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        F (x,t.val) ≤ P t x ∧ P t x ≤ G (x,t.val)) :
    ∀ x ∈ D, ∀ t : PParabolic.FunctionSpaces.Evolution.Time τ T,
      F (x,t.val) ≤ W (x,t.val) ∧ W (x,t.val) ≤ G (x,t.val) := by
  have hLowerSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        F (x,t.val) ≤ W (x,t.val) := by
    filter_upwards [hWrep] with t hrep
    filter_upwards [hBound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hrep]
        with x hbound hrep
    rw [hrep]
    simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hbound.1
  have hUpperSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        W (x,t.val) ≤ G (x,t.val) := by
    filter_upwards [hWrep] with t hrep
    filter_upwards [hBound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hrep]
        with x hbound hrep
    rw [hrep]
    simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hbound.2
  intro x hx t
  exact ⟨le_on_cylinder_of_continuousOn_of_ae_sections hD hFcont hWcont
      hLowerSections x hx t,
    le_on_cylinder_of_continuousOn_of_ae_sections hD hWcont hGcont
      hUpperSections x hx t⟩

end PParabolic.FunctionSpaces.Evolution

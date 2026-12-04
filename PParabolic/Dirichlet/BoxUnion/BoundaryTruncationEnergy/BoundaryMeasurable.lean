/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The literal boundary truncation and its strict-mask gradient are measurable on the source neighborhood. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.boundary_zeroExtension_measurable {n : ℕ}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable uraw (volume.restrict (PParabolic.spaceTimeCylinder D a b)))
    (hG : AEStronglyMeasurable G (volume.restrict (PParabolic.spaceTimeCylinder D a b)))
    (k : ℝ) (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hQtime : Q ⊆ univ ×ˢ Ioo a b) :
    AEStronglyMeasurable (fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1)
        (volume.restrict Q) ∧
    AEStronglyMeasurable (fun z => D.indicator (fun x =>
      if k < uraw (x,z.2) then G (x,z.2) else 0) z.1) (volume.restrict Q) := by
  classical
  let E := PParabolic.spaceTimeCylinder D a b
  have hEm : MeasurableSet E := hD.measurableSet.prod measurableSet_Ioo
  let u0 := hu.mk uraw
  let G0 := hG.mk G
  have hu0 : StronglyMeasurable u0 := hu.stronglyMeasurable_mk
  have hG0 : StronglyMeasurable G0 := hG.stronglyMeasurable_mk
  have hue : ∀ᵐ z ∂volume, z ∈ E → uraw z = u0 z := (ae_restrict_iff' hEm).1 hu.ae_eq_mk
  have hGe : ∀ᵐ z ∂volume, z ∈ E → G z = G0 z := (ae_restrict_iff' hEm).1 hG.ae_eq_mk
  let v0 : PParabolic.Space n × ℝ → ℝ := fun z => if z.1 ∈ D then max (u0 z-k) 0 else 0
  let g0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if z.1 ∈ D ∧ k < u0 z then G0 z else 0
  have hDset : MeasurableSet {z : PParabolic.Space n × ℝ | z.1 ∈ D} := hD.measurableSet.preimage measurable_fst
  have hv0 : StronglyMeasurable v0 := by
    have h : StronglyMeasurable (fun z => max (u0 z-k) 0) :=
      (LipschitzWith.id.max_const (0 : ℝ)).continuous.comp_stronglyMeasurable
        (hu0.sub stronglyMeasurable_const)
    exact h.piecewise hDset stronglyMeasurable_const
  have hg0 : StronglyMeasurable g0 := by
    have hs : MeasurableSet {z : PParabolic.Space n × ℝ | z.1 ∈ D ∧ k < u0 z} :=
      hDset.inter (measurableSet_lt measurable_const hu0.measurable)
    exact hG0.piecewise hs stronglyMeasurable_const
  have heqv : (fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1) =ᵐ[volume.restrict Q] v0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hue, ae_restrict_mem hQ.measurableSet] with z hz hzQ
    by_cases hzD : z.1 ∈ D
    · have hzE : z ∈ E := ⟨hzD,(hQtime hzQ).2⟩
      change D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1 =
        if z.1 ∈ D then max (u0 z-k) 0 else 0
      rw [indicator_of_mem hzD, if_pos hzD, hz hzE]
    · change D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1 =
        if z.1 ∈ D then max (u0 z-k) 0 else 0
      rw [indicator_of_notMem hzD, if_neg hzD]
  have heqg : (fun z => D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1)
      =ᵐ[volume.restrict Q] g0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hue, ae_mono Measure.restrict_le_self hGe,
      ae_restrict_mem hQ.measurableSet] with z hz hgz hzQ
    by_cases hzD : z.1 ∈ D
    · have hzE : z ∈ E := ⟨hzD,(hQtime hzQ).2⟩
      change D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1 =
        if z.1 ∈ D ∧ k < u0 z then G0 z else 0
      rw [indicator_of_mem hzD, hz hzE, hgz hzE]
      simp only [hzD, true_and]
    · change D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1 =
        if z.1 ∈ D ∧ k < u0 z then G0 z else 0
      rw [indicator_of_notMem hzD]
      simp only [hzD, false_and, if_false]
  exact ⟨hv0.aestronglyMeasurable.congr heqv.symm, hg0.aestronglyMeasurable.congr heqg.symm⟩
end Wiener.Resolutivity.Dirichlet

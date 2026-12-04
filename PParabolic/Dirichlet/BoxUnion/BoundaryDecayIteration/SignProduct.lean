/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener

/-- Spatial almost-everywhere compatibility of negation for a mixed source value. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_ae_space {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-v) x = -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x := by
  have hclass : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-v) =
      (-1 : ℝ) • PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v := by
    rw [map_neg]
    simp
  have hmul := Lp.coeFn_smul (-1 : ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  filter_upwards [hmul] with x hx
  rw [hclass]
  change _ = _ at hx
  simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using hx

/-- The source decomposition and local smooth lift make the actual positive representative
jointly measurable on the source cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_joint_measurable_of_source {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (u F : PParabolic.Space n × ℝ → ℝ) (w : ℝ → PParabolic.MixedGraph p hD)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) u)
    (hF : ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1) :
    AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) := by
  obtain ⟨U, _hU, hcontain, hF⟩ := hF
  have hsub : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact hcontain ⟨subset_closure hx, ⟨ht.1.le,ht.2.le⟩⟩
  have hFmeas : AEStronglyMeasurable F
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) := by
    exact (hF.continuousOn.mono hsub).aestronglyMeasurable
      (hD.measurableSet.prod measurableSet_Ioo)
  apply (hu.1.sub hFmeas).congr
  filter_upwards [hdecomp] with z hz
  change u z - F z = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1
  linarith

/-- The original space-time decomposition gives the negated decomposition on
almost every time slice, using the same graph path and spatial Lp classes. -/
private theorem sourceMixedInclusion_neg_decomposition_ae_sections {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (u F : PParabolic.Space n × ℝ → ℝ) (w : ℝ → PParabolic.MixedGraph p hD)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        -u (x,t) = -F (x,t) + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t) x := by
  have hprod : (PParabolic.FunctionSpaces.spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b) := by
    simp only [PParabolic.FunctionSpaces.spatialMeasure, PParabolic.spaceTimeCylinder,
      Measure.prod_restrict, Measure.volume_eq_prod]
  have hsource : ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b)),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1 := by
    rw [hprod]
    exact hdecomp
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u (x,t) = F (x,t) + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsource)
  filter_upwards [hsections] with t ht
  filter_upwards [ht,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_ae_space p hD (w t)] with x hx hneg
  rw [hx,hneg]
  ring

/-- Fubini lifts the spatial sign identity when the actual representatives are jointly measurable. -/
private theorem sourceMixedInclusion_neg_ae_product_of_joint_measurable
    {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hD : IsOpen D)
    (ν : Measure ℝ) [SFinite ν] (w : ℝ → PParabolic.MixedGraph p hD)
    (hpos : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1)
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν))
    (hneg : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w z.2) z.1)
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν)) :
    ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w z.2) z.1 =
        -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1 := by
  let f : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1
  let g : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w z.2) z.1
  have hslices : ∀ᵐ t ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, g (x,t) = -f (x,t) := by
    exact Filter.Eventually.of_forall (fun t => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_ae_space p hD (w t))
  have hfs : ∀ᵐ t ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f (x,t) = hpos.mk f (x,t) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpos.ae_eq_mk)
  have hgs : ∀ᵐ t ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, g (x,t) = hneg.mk g (x,t) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hneg.ae_eq_mk)
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hneg.mk g (x,t) = -hpos.mk f (x,t) := by
    filter_upwards [hslices,hfs,hgs] with t ht hf hg
    filter_upwards [ht,hf,hg] with x htx hfx hgx
    rw [← hgx, ← hfx]
    exact htx
  have hm : MeasurableSet {z : PParabolic.Space n × ℝ | hneg.mk g z = -hpos.mk f z} :=
    measurableSet_eq_fun hneg.stronglyMeasurable_mk.measurable
      hpos.stronglyMeasurable_mk.neg.measurable
  have hprod : ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν, hneg.mk g z = -hpos.mk f z :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsections)
  filter_upwards [hprod,hpos.ae_eq_mk,hneg.ae_eq_mk] with z hz hf hg
  change f z = hpos.mk f z at hf
  change g z = hneg.mk g z at hg
  change g z = -f z
  rw [hg,hf]
  exact hz
end Wiener.Resolutivity.Dirichlet

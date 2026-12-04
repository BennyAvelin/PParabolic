/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy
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
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

/-- Product decomposition and the graph's spatial class identify the value
slices, including for a joint negative representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_value_slices {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (a b : ℝ) (u F rep : PParabolic.Space n × ℝ → ℝ)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      u z = F z + rep z) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (x,t.val) = (w t.val).val.snd x + F (x,t.val) := by
  have hprod : (PParabolic.FunctionSpaces.spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    simp only [PParabolic.FunctionSpaces.spatialMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,Measure.volume_eq_prod]
  have hdata : ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b)),
      u z = F z + rep z := by rw [hprod]; exact hdecomp
  have hslice : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u (x,t) = F (x,t) + rep (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdata)
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := b)
    (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (x,t) = (w t).val.snd x + F (x,t))).mpr
  filter_upwards [hslice,hrep] with t ht hr
  filter_upwards [ht,hr] with x hx hxr
  have hclass : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = (w t).val.snd := rfl
  rw [hxr,hclass] at hx
  linarith
end Wiener.Resolutivity.Dirichlet

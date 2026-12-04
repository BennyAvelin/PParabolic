/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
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
open scoped Topology ENNReal

/-- Two coherent gradients for the same original local Sobolev function agree
on the original spatial sections at almost every source time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_coherent_gradients_equal_slices {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a b) u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u H) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G (x,t.val) = H (x,t.val) := by
  have hopen : IsOpen (PParabolic.spaceTimeCylinder D a b) := hD.prod isOpen_Ioo
  obtain ⟨K,_hKm,_hKE,_hKI,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hopen u hu
  have hprod : G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)] H :=
    (huniq G hG.1 hG.2).1.symm.trans (huniq H hH.1 hH.2).1
  have hmeasure : (PParabolic.FunctionSpaces.spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b)) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    simp only [PParabolic.FunctionSpaces.spatialMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,Measure.volume_eq_prod]
  have hproduct : ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b)),
      G z = H z := by rw [hmeasure]; exact hprod
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, G (x,t) = H (x,t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hproduct)
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := b)
    (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, G (x,t) = H (x,t))).mpr hsections
end Wiener.Resolutivity.Dirichlet

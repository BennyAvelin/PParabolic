/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Assuming `hu` identifies the graph value with the lifted solution almost everywhere and `hT`
gives integrability of the primitive-time integrand, the displayed time integral equals its
space-time integral over the cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_time_chain_term_original {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (uraw : PParabolic.Space n × ℝ → ℝ) (k ε : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hT : Integrable (fun y => (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y)
      (volume.restrict (PParabolic.spaceTimeCylinder D a b))) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x in D,
      (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
        fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    ∫ y in PParabolic.spaceTimeCylinder D a b, (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y := by
  let H : PParabolic.Space n × ℝ → ℝ := fun y => (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hμ : μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [show μ = (volume.restrict D).prod (volume.restrict (Ioo a b)) from rfl,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hTμ : Integrable H μ := by rw [hμ]; exact hT
  have hST : Integrable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => H (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
    apply memLp_one_iff_integrable.mp
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (f := H)).2 (memLp_one_iff_integrable.mpr hTμ)
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, H (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hu] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      change _ = (∫ r in (0 : ℝ)..(uraw (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * _
      rw [hx]
      rfl
    _ = ∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b, H (z.1,z.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b := by
      rw [show PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b = (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) from rfl,
        integral_prod_symm _ hST]
    _ = ∫ y, H y ∂μ := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b H
    _ = _ := by rw [hμ]
end Wiener.Resolutivity.Dirichlet

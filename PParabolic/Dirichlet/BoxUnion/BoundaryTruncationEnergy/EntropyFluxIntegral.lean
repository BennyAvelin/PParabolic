/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyFluxSection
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

/-- The graph flux action is the negative of the two actual source entropy
integrals, after Fubini on the original space-time cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_graph_flux_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (k ε : ℝ) (hε : 0 < ε) (φ : PParabolic.Space n × ℝ → ℝ)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ z : PParabolic.MixedGraph p hD,
      d t z = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D))
    (hwgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
      (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw (x,t.val)-k) *
          (if k < uraw (x,t.val) then G (x,t.val) i else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw (x,t.val)-k) * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val) i)
    (hR : Integrable (fun y => φ y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val)
      (volume.restrict (PParabolic.spaceTimeCylinder D a b)))
    (hB : Integrable (fun y => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) *
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) (volume.restrict (PParabolic.spaceTimeCylinder D a b))) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -((∫ y in PParabolic.spaceTimeCylinder D a b, φ y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) +
        (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) *
          inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))) := by
  let R : PParabolic.Space n × ℝ → ℝ := fun y => φ y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val
  let B : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) *
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hμ : μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [show μ = (volume.restrict D).prod (volume.restrict (Ioo a b)) from rfl,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hsum : Integrable (fun y => R y + B y) μ := by
    rw [hμ]
    exact hR.add hB
  have hST : Integrable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => R (z.1,z.2.val) + B (z.1,z.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
    apply memLp_one_iff_integrable.mp
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff (f := fun y => R y + B y)).2
      (memLp_one_iff_integrable.mpr hsum)
  have hsec := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_graph_flux_section p hD uraw G k ε hε φ w d hd hwgrad
  calc
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, R (x,t.val) + B (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hsec] with t ht
      exact ht
    _ = -(∫ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b, R (z.1,z.2.val) + B (z.1,z.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
      rw [show PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b = (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) from rfl,
        integral_prod_symm _ hST]
    _ = -(∫ y, R y + B y ∂μ) := by
      exact congrArg Neg.neg (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b (fun y => R y + B y))
    _ = _ := by
      rw [hμ,integral_add hR hB]
end Wiener.Resolutivity.Dirichlet

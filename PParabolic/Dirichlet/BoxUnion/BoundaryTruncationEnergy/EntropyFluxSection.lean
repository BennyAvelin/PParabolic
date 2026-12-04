/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyFluxExpansion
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

/-- On one common source-time set, the physical flux dual acting on the same
entropy graph test is the exact expanded spatial integral. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_graph_flux_section {n : ℕ} (p : PParabolic.Exponent)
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
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw (x,t.val)-k) * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val) i) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, d t (w t) = -(∫ x,
      (φ (x,t.val) * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw (x,t.val)-k) * ‖G (x,t.val)‖ ^ p.val +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw (x,t.val)-k) * inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val))) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  filter_upwards [hd,hwgrad] with t ht hgrad
  rw [ht (w t)]
  congr 1
  apply integral_congr_ae
  have hcoords : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
      (w t).val.fst.val.snd x i = φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw (x,t.val)-k) *
        (if k < uraw (x,t.val) then G (x,t.val) i else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw (x,t.val)-k) * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val) i :=
    ae_all_iff.mpr hgrad
  filter_upwards [hcoords] with x hx
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_flux_expansion_of_coordinate_gradient p hε (uraw (x,t.val)) k (φ (x,t.val))
    (G (x,t.val)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val)) ((w t).val.fst.val.snd x) hx
end Wiener.Resolutivity.Dirichlet

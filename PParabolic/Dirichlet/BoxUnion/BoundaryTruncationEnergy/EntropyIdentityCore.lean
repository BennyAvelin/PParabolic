/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyRawGraph
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyTermIntegrable
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyFluxIntegral
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyTimeIntegral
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

/-- Assuming `hsolution` and `hGp` give a weak solution with an integrable gradient, `hM` bounds
the solution, `hu` and `hG` identify its graph value and gradient, `hw` and `hwgrad` identify the
entropy test, and `hd`, `hlocal`, and `hchain` give the flux and time-chain identities, the
displayed entropy integral identity holds. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_identity_of_graph_time_chain {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (u w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) uraw)
    (hGp : MemLp G p.q (volume.restrict (PParabolic.spaceTimeCylinder D a b)))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), |uraw z| ≤ M)
    (k ε : ℝ) (hε : 0 < ε) (Q : Set (PParabolic.Space n × ℝ)) (φ : PParabolic.Analysis.smoothTestSubmodule Q)
    (hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
      G (x,t.val) i = (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (w t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ.val (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k))
    (hwgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
      (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ.val (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
          (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) * fderiv ℝ (fun y => φ.val (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (f d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ z : PParabolic.MixedGraph p hD,
      d t z = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D))
    (hlocal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, f t (w t) = d t (w t))
    (hchain : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x in D,
        (∫ r in (0 : ℝ)..((u t).val.snd x + F.toFun (x,t.val)-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
          fderiv ℝ φ.val (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ y in PParabolic.spaceTimeCylinder D a b, -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) +
    (∫ y in PParabolic.spaceTimeCylinder D a b, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) = 0 := by
  let hr := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_graph_original_value_gradient p hD F u w uraw G k ε φ.val φ.property.1 hu hG hw hwgrad
  let hi := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_three_terms_integrable p hD hDb uraw G hsolution hGp M hM k ε hε Q φ
  have hflux := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_graph_flux_integral p hD uraw G k ε hε φ.val w d hd hr.2 hi.1 hi.2.1
  have htime := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_time_chain_term_original p hD F u uraw k ε φ.val hu hi.2.2
  have hpair : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := integral_congr_ae hlocal
  have hmain : (∫ y in PParabolic.spaceTimeCylinder D a b, (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) =
      (∫ y in PParabolic.spaceTimeCylinder D a b, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) +
      (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) := by
    rw [htime] at hchain
    linarith only [hchain,hpair,hflux]
  simp_rw [neg_mul]
  have hh := integral_add hi.2.2.neg hi.2.1
  simp only [Pi.neg_apply, integral_neg] at hh
  linarith only [hmain, hh]
end Wiener.Resolutivity.Dirichlet

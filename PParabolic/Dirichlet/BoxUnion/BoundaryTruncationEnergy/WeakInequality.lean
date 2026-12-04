/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ZeroExtensionWeakInequality
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ZeroExtension
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedEntropyTimeChainUnconditional
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Assuming `hu` and `hUrep` give the source evolution path, `hweak` is its
weak evolution equation, `hsolution` and `hG` give a weak solution with coherent
gradient, `huident` and `hGident` identify the representatives, and `hM` and
`horder` give the boundedness and boundary majorant, the boundary truncation
satisfies the entropy expansion, limiting flux inequality, local energy
estimate, and Lebesgue-time conclusions. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_weak_inequality {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (Nbox : ℕ) (lo hi : Fin Nbox → PParabolic.Space n)
    (hboxes : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin Nbox × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (hDbox : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    {a T : ℝ} (hT : 0 < T) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+T))
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (η : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv η t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a (a+T)) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a (a+T)), |uraw z| ≤ M)
    (N Q : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (hQ : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQsub : closure Q ⊆ N ∩ (univ ×ˢ Ioo a (a+T))) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a (a+T) → F.toFun z ≤ k) :
    let E : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a (a+T)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p E uraw G ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ φ.val y) → ∀ ε : ℝ, 0 < ε →
      Integrable (fun y => -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) (volume.restrict E) ∧
      Integrable (fun y => φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) (volume.restrict E) ∧
      0 ≤ (∫ y in E, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) ∧
      (∫ y in E, -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) +
        (∫ y in E, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) = 0) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ φ.val y) →
      Tendsto (fun ε : ℝ => eLpNorm (fun y =>
        (∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) - max (uraw y-k) 0)
          1 (volume.restrict (tsupport φ.val ∩ E))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ y, |(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ |uraw y-k|) ∧
      Tendsto (fun ε : ℝ => eLpNorm (fun y =>
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) -
          (if k < uraw y then inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) else 0))
          1 (volume.restrict (tsupport φ.val ∩ E))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v Gv ∧ PParabolic.IsWeakSubsolution p Q v ∧
    (∀ K : Set (PParabolic.Space n), IsCompact K → ∀ c d : ℝ, c < d → K ×ˢ Icc c d ⊆ Q →
      Integrable (fun z : PParabolic.Space n × ℝ => v z) (volume.restrict (K ×ˢ Ioo c d)) ∧
      ∃ V : ℝ → Lp ℝ 1 (volume.restrict K),
        MemLp V 1 (volume.restrict (Ioo c d)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo c d), (V t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K]
          fun x => v (x,t)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo c d), Tendsto (fun r : ℝ => (2*r)⁻¹ *
          ∫ s in Ioo (t-r) (t+r), ‖V s - V t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ∀ H : ℝ, PParabolic.IsWeakSupersolutionWith p Q (fun y => H - v y) (fun y => -Gv y) := by
  apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_weak_inequality_of_zeroExtension_of_S2 hn hD hDb Nbox lo hi hboxes hfaces hDbox hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident M hM N Q hN hQ hQcompact hQsub k horder
  · intro χ hχ hcχ hsχ φ hφ hcφ hsφ htφ hφpos
    exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_zeroExtension_node hn hD hDb hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident N hN k horder χ hχ hcχ hsχ φ hφ hcφ hsφ htφ hφpos).1
  · intro φ hφ hcφ hsφ htφ hφpos
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_weighted_entropy_time_chain hn hD hDb hT p F u hu U hUrep f0 hf0 hweak N hN k horder φ hφ hcφ hsφ htφ hφpos

end Wiener.Resolutivity.Dirichlet
end

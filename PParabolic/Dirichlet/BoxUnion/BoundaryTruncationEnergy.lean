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
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeakInequalityBoundary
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

/-- Assuming `hweak` gives the evolution identity, `hUrep` identifies the graph with the path,
`hsolution` and `hG` give the weak solution and coherent gradient, `huident` and `hGident`
identify the graph value and gradient, `hM` bounds the solution, and `horder` gives the boundary
order, the boundary truncation on `Q` has the stated coherent gradient, weak subsolution, local
energy, Lebesgue-time, and weak supersolution properties. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_parent_boundary {n : ℕ} (hn : 1 ≤ n)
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
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQtime : closure Q ⊆ univ ×ˢ Ioo a (a+T)) (k : ℝ)
    (horder : ∀ z ∈ Q, z.1 ∈ frontier D → F.toFun z ≤ k) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      D.indicator (fun x => if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a (a+T)) uraw G ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v Gv ∧ PParabolic.IsWeakSubsolution p Q v ∧
    (∀ K : Set (PParabolic.Space n), IsCompact K → ∀ c d : ℝ, c < d → K ×ˢ Icc c d ⊆ Q →
      Integrable (fun z : PParabolic.Space n × ℝ => v z) (volume.restrict (K ×ˢ Ioo c d)) ∧
      ∃ V : ℝ → Lp ℝ 1 (volume.restrict K),
        MemLp V 1 (volume.restrict (Ioo c d)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo c d), (V t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict K]
          fun x => v (x,t)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo c d), Tendsto (fun r : ℝ => (2*r)⁻¹ *
          ∫ s in Ioo (t-r) (t+r), ‖V s - V t‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ∀ H : ℝ, PParabolic.IsWeakSupersolutionWith p Q (fun y => H - v y) (fun y => -Gv y) ∧
      PParabolic.IsWeakSupersolution p Q (fun y => H-v y) := by
  have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_truncation_weak_inequality_boundary hn hD hDb Nbox lo hi hboxes hfaces hDbox hT p F u hu U hUrep f0 hf0 hweak uraw G hsolution hG huident hGident M hM Q hQ hQcompact hQtime k horder
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
end Wiener.Resolutivity.Dirichlet
end

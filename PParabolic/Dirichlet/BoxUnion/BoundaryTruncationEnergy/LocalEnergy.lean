/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffProfile
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.BoundaryMeasurable
import PParabolic.Analysis.SmoothCompactCutoff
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
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_boundary_zeroExtension_local_energy {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) uraw G)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hQcompact : IsCompact (closure Q))
    (hQsub : closure Q ⊆ N ∩ (univ ×ˢ Ioo a b)) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => D.indicator (fun x =>
      if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v Gv ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v Gv ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v := by
  have hQN : closure Q ⊆ N := fun z hz => (hQsub hz).1
  have hQtime : Q ⊆ univ ×ˢ Ioo a b := fun z hz => (hQsub (subset_closure hz)).2
  obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hQcompact hN hQN
  have hχnear : ∀ z ∈ Q, χ =ᶠ[𝓝 z] (fun _ => 1) := by
    intro z hz
    exact (eventually_nhdsSet_iff_forall.mp hχone) z (subset_closure hz)
  obtain ⟨hv,hg⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.boundary_zeroExtension_measurable hD uraw G hsolution.1.1 hG.1 k Q hQ hQtime
  obtain ⟨Z,hZ,hZv,hZg⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_profile_original hn hD hDb hab p F u hu U hUrep uraw G huident hGident N hN k horder χ hχ hcχ hsχ
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cutoff_profile_local_energy p uraw G k Q hQtime χ hχnear Z hZ hZv hZg hv hg
end Wiener.Resolutivity.Dirichlet

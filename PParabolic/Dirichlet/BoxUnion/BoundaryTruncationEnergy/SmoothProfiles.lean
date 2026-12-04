/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothJoint
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Smooth composition of the actual graph's joint representatives produces
Lp-in-time value and chain-gradient profiles on the same source slices. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_Lp_profiles {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (hzero : h 0 = 0)
    (C : ℝ) (hbound : ∀ r, |deriv h r| ≤ C) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.Time a b → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (H : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      MemLp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h ((q t).val.snd x)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (H t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          deriv h ((q t).val.snd x) • (q t).val.fst.val.snd x := by
  obtain ⟨v,G,_hv,_hG,hvsec,hGsec,hvcomp,hGcomp⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_joint_fields p hD hDb a b q hq h hc hzero C hbound
  let vcomp := fun z => h (v z)
  let Gcomp := fun z => deriv h (v z) • G z
  obtain ⟨ev, hev, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := ℝ) p
  obtain ⟨eg, heg, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := PParabolic.HilbertVec n) p
  let V0 := ev (hvcomp.toLp vcomp)
  let H0 := eg (hGcomp.toLp Gcomp)
  have hvsects : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => (hvcomp.toLp vcomp) (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => vcomp (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hvcomp.coeFn_toLp)
  have hGsects : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => (hGcomp.toLp Gcomp) (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gcomp (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hGcomp.coeFn_toLp)
  refine ⟨(fun t => V0 t), (fun t => H0 t), Lp.memLp V0, Lp.memLp H0, ?_, ?_⟩
  · filter_upwards [hev (hvcomp.toLp vcomp), hvsects, hvsec] with t h1 h2 h3
    filter_upwards [h1,h2,h3] with x hx hy hz
    rw [hx,hy]
    exact congrArg h hz
  · filter_upwards [heg (hGcomp.toLp Gcomp), hGsects, hvsec, hGsec] with t h1 h2 h3 h4
    filter_upwards [h1,h2,h3,h4] with x hx hy hz hGz
    rw [hx,hy]
    change deriv h (v (x,t)) • G (x,t) = _
    rw [hz,hGz]

end Wiener.Resolutivity.Dirichlet
end

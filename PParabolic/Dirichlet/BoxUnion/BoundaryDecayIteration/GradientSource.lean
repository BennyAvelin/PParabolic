/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LiftedJoint
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.JointIdentification
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SliceAdapt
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

/-- The original coherent gradient is the actual graph gradient plus the
classical gradient of the original smooth lift on almost every source slice. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_graph_lift_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (hw : MemLp w p.q (volume.restrict (Ioo a b)))
    (u rep : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a b) u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      u z = F.toFun z + rep z) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (w t.val).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  have hwtime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hw
  obtain ⟨V,H,_hVsm,_hHsm,hsections,hV,hH⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_graph_lift_joint_representatives p hD hDb a b F (fun t => w t.val) hwtime
  have hsource := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_value_slices p hD a b u F.toFun rep w hrep hdecomp
  have hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t) = u (x,t.val) := by
    filter_upwards [hsections,hsource] with t ht hs
    filter_upwards [ht.1,hs] with x hv hu'
    exact hv.trans hu'.symm
  have hweak : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => V (x,t)) (fun x i => H (x,t) i) := by
    filter_upwards [hsections] with t ht
    exact ht.2.2
  have hcompare := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_original_gradient_eq_joint p hD a b u G hu hG V H hV hH hweak hvalue
  filter_upwards [hsections,hcompare] with t ht hc
  filter_upwards [ht.2.1,hc] with x hx hcx
  intro i
  exact (congrArg (fun v : PParabolic.HilbertVec n => v i) hcx).trans (hx i)
end Wiener.Resolutivity.Dirichlet

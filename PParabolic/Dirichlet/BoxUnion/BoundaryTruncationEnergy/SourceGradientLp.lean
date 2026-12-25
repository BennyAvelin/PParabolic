/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.ForcedEnergyEquation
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

/-- The original graph correction and smooth lift give the actual source gradient global Lp membership. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_gradient_memLp_of_graph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) uraw G)
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :
    MemLp G p.q (volume.restrict (PParabolic.spaceTimeCylinder D a b)) := by
  obtain ⟨_v, G0, _hv, hG0, _hvsect, hG0sect⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_joint_value_gradient p hD hDb a b u hu
  obtain ⟨F0,hF0,hcF0,hFeq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hFgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F0) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (hF0.of_le (by norm_num)) hcF0 p.q volume
    rw [hμ]
    exact h.mono_measure Measure.restrict_le_self
  have hFjoint : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F0 (z.1,z.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hFgrad
  have hraw : AEStronglyMeasurable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b =>
      G (z.1,z.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
    have hm : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable, PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
    have hg : AEStronglyMeasurable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
      rw [hμ]
      exact hG.1
    exact hg.comp_measurePreserving hm
  have htotal : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b =>
      G0 z + PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F0 (z.1,z.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    hG0.add hFjoint
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G (x,t.val) = G0 (x,t) + PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F0 (x,t.val) := by
    filter_upwards [hGident, hG0sect] with t ht hs
    filter_upwards [ht, hs, ae_restrict_mem hD.measurableSet] with x hx h0 hxD
    apply PiLp.ext
    intro i
    change G (x,t.val) i = G0 (x,t) i + fderiv ℝ F0 (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hx i, h0]
    have he : (fun y : PParabolic.Space n => F0 (y,t.val)) =ᶠ[𝓝 x]
        (fun y => F.toFun (y,t.val)) :=
      (hFeq (x,t.val) ⟨subset_closure hxD, ⟨t.property.1.le,t.property.2.le⟩⟩).comp_tendsto
        ((continuous_id.prodMk continuous_const).tendsto x)
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
      (hF0.differentiable (by norm_num)), he.fderiv_eq]
  have heq : (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => G (z.1,z.2.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b] fun z => G0 z + PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F0 (z.1,z.2.val) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hraw htotal.aestronglyMeasurable hsections
  have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).1 (htotal.ae_eq heq.symm)
  rw [hμ] at h
  exact h
end Wiener.Resolutivity.Dirichlet

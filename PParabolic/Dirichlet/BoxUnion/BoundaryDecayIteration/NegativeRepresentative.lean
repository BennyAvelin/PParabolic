/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener

/-- The negative of the source representative is a joint representative of the
negative graph path; it preserves both the source decomposition and spatial classes. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_joint_representative {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (u F : PParabolic.Space n × ℝ → ℝ) (w : ℝ → PParabolic.MixedGraph p hD)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) u)
    (hF : ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1) :
    AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      -u z = -F z + -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1) ∧
    (∀ t : ℝ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) x = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t) x) := by
  obtain ⟨U, _hU, hcontain, hFsmooth⟩ := hF
  have hsub : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact hcontain ⟨subset_closure hx, ⟨ht.1.le,ht.2.le⟩⟩
  have hFmeas : AEStronglyMeasurable F
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) :=
    (hFsmooth.continuousOn.mono hsub).aestronglyMeasurable
      (hD.measurableSet.prod measurableSet_Ioo)
  have hpos : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w z.2) z.1)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) := by
    apply (hu.1.sub hFmeas).congr
    filter_upwards [hdecomp] with z hz
    change u z - F z = _
    linarith
  refine ⟨hpos.neg, ?_, ?_⟩
  · filter_upwards [hdecomp] with z hz
    linarith
  · intro t
    have hclass : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t) =
        -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) := map_neg _ _
    have hneg := Lp.coeFn_neg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
    filter_upwards [hneg] with x hx
    rw [hclass]
    exact hx.symm
end Wiener.Resolutivity.Dirichlet

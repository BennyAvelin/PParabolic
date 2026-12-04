/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegativeRepresentative
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak

/-- Source data for the lower boundary branch, with one explicit representative
of the negative graph path for each member of the family. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negative_family_data {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b k : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (w : ι → ℝ → PParabolic.MixedGraph p hD)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a b) (u i))
    (hF : ∀ i, ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Ioo a b)))
    (hwcont : ∀ i, ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t)) (Icc a b))
    (hderiv : ∀ i, ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) = -(∫ t in Ioo a b, d i t v * φ t))
    (hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      u i z = F i z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)
    (horder : ∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) :
    ∀ i,
    (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fun z => -F i z) U) ∧
    (∀ z ∈ (((frontier D ×ˢ Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), -F i z ≤ -k) ∧
    MemLp (fun t => -w i t) p.q (volume.restrict (Ioo a b)) ∧
    ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t)) (Icc a b) ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) = -(∫ t in Ioo a b, (-d i t) v * φ t)) ∧
    AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t) x = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) x) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      -u i z = -F i z + -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1) := by
  intro i
  have hf := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_lift_data D a b k Nbd (F i) (hF i) (horder i)
  have hw := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path p hD a b (w i) (hwlp i) (hwcont i)
  have hr := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_joint_representative p hD a b
    (u i) (F i) (w i) (hboch i) (hF i) (hdecomp i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.1
  · exact hf.2
  · exact hw.1
  · exact hw.2.1
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_derivative p hD a b (w i) (d i) (hderiv i)
  · exact hr.1
  · exact Filter.Eventually.of_forall hr.2.2
  · exact hr.2.1
end Wiener.Resolutivity.Dirichlet

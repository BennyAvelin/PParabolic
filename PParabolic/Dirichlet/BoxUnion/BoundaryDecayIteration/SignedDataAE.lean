/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegativeRepresentative
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegData
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegDataAE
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

/-- Assuming `hboch`, `hF`, `hwlp`, `hUrep`, `hderiv`, `hdecomp`, and `horder` give the stated
regularity, lifting, path, derivative, decomposition, and lower-bound data, negating each family
member yields the corresponding upper-bound data and almost-everywhere graph representatives. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negative_family_data_ae {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b k : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (w : ι → ℝ → PParabolic.MixedGraph p hD)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) (u i))
    (hF : ∀ i, ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Ioo a b)))
    (U : ι → PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : ∀ i, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (U i).interior)
    (hderiv : ∀ i, ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Ioo a b, d i t v * φ t))
    (hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u i z = F i z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)
    (horder : ∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) :
    ∀ i,
    (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fun z => -F i z) U) ∧
    (∀ z ∈ (((frontier D ×ˢ Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd),
      -F i z ≤ -k) ∧
    MemLp (fun t => -w i t) p.q (volume.restrict (Ioo a b)) ∧
    (∃ Uneg : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      Uneg = -(U i) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Uneg.interior) ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Ioo a b, (-d i t) v * φ t)) ∧
    AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t) x =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) x) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      -u i z = -F i z + -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1) := by
  intro i
  have hf := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_lift_data D a b k Nbd (F i) (hF i) (horder i)
  have hwneg : MemLp (-w i) p.q (volume.restrict (Ioo a b)) := (hwlp i).neg
  have hnegRep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (-(U i)).interior := by
    filter_upwards [hUrep i] with t ht
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t.val) =
          -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t.val) := by simp [map_neg]
      _ = -(U i).interior t := congrArg Neg.neg ht
      _ = (-(U i)).interior t := by rfl
  have hr := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_joint_representative p hD a b
    (u i) (F i) (w i) (hboch i) (hF i) (hdecomp i)
  refine ⟨hf.1, hf.2, hwneg, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨-(U i), rfl, hnegRep⟩
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_derivative p hD a b (w i) (d i) (hderiv i)
  · exact hr.1
  · exact Filter.Eventually.of_forall hr.2.2
  · exact hr.2.1

/-- Assuming `hwlp` gives integrability and `hwcont` gives continuity of each graph path,
negating each path preserves these properties and gives the pointwise sign identity. -/
private theorem dd34_negative_family_path_continuous_compat {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ)
    (w : ι → ℝ → PParabolic.MixedGraph p hD)
    (hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Ioo a b)))
    (hwcont : ∀ i, ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t)) (Icc a b)) :
    ∀ i, MemLp (fun t => -w i t) p.q (volume.restrict (Ioo a b)) ∧
      ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t)) (Icc a b) ∧
      (∀ t : ℝ, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) =
        -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t)) := by
  intro i
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path_continuous_compat p hD a b (w i)
    (hwlp i) (hwcont i)

/-- The statement that a negated signed family has the displayed boundary, integrability,
continuity, derivative, and almost-everywhere representative properties. -/
private abbrev DD34NegativeFamilyDataResult {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b k : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (w : ι → ℝ → PParabolic.MixedGraph p hD)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) (i : ι) :=
    (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fun z => -F i z) U) ∧
    (∀ z ∈ (((frontier D ×ˢ Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), -F i z ≤ -k) ∧
    MemLp (fun t => -w i t) p.q (volume.restrict (Ioo a b)) ∧
    ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t)) (Icc a b) ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Ioo a b, (-d i t) v * φ t)) ∧
    AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t) x =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) x) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      -u i z = -F i z + -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)

/-- Assuming `hboch`, `hF`, `hwlp`, `hwcont`, `hderiv`, `hdecomp`, and `horder` give the stated
regularity, lifting, path, derivative, decomposition, and boundary-order data, each negated family
member satisfies `DD34NegativeFamilyDataResult`. -/
private theorem dd34_negative_family_data_ae_continuous_compat {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b k : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (w : ι → ℝ → PParabolic.MixedGraph p hD)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) (u i))
    (hF : ∀ i, ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Ioo a b)))
    (hwcont : ∀ i, ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t)) (Icc a b))
    (hderiv : ∀ i, ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Ioo a b, d i t v * φ t))
    (hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u i z = F i z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i z.2) z.1)
    (horder : ∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) :
    ∀ i, DD34NegativeFamilyDataResult p D hD a b k Nbd u F w d i :=
    fun i =>
      let hAE := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negative_family_data_ae p D hD a b k Nbd u F w d
        hboch hF hwlp (fun j =>
          ⟨fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t),
            (hwcont j).domRestrict⟩)
        (fun j => by
          filter_upwards with t
          rfl)
        hderiv hdecomp horder i
      let hPath := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path_continuous_compat p hD a b
        (w i) (hwlp i) (hwcont i)
      And.intro hAE.1 <| And.intro hAE.2.1 <| And.intro hPath.1 <|
        And.intro hPath.2.1 <| And.intro hAE.2.2.2.2.1 <|
          And.intro hAE.2.2.2.2.2.1 <|
            And.intro hAE.2.2.2.2.2.2.1 hAE.2.2.2.2.2.2.2

end Wiener.Resolutivity.Dirichlet

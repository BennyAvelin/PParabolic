/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SignedDataAE
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SignProduct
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
open Classical

/-- Negative-family source data with the fixed jointly measurable representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negative_family_data_joint_ae {n : ℕ} {ι : Type*}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b k : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (w : ι → ℝ → PParabolic.MixedGraph p hD)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (rep : ι → PParabolic.Space n × ℝ → ℝ)
    (_hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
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
    (hrepmeas : ∀ i, AEStronglyMeasurable (rep i)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)))
    (hrepsec : ∀ i, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t) x)
    (hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), u i z = F i z + rep i z)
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
    AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => -rep i z)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      -rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) x) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b),
      -u i z = -F i z + -rep i z) := by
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
  have hnegsec : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        -rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) x := by
    filter_upwards [hrepsec i] with t ht
    filter_upwards [ht, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_neg_ae_space p hD (w i t)] with x hx hneg
    calc
      -rep i (x,t) = -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w i t) x := by rw [hx]
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w i t) x := hneg.symm
  have hnegdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), -u i z = -F i z + -rep i z := by
    filter_upwards [hdecomp i] with z hz
    linarith
  refine ⟨hf.1, hf.2, hwneg, ?_, ?_, (hrepmeas i).neg, hnegsec, hnegdecomp⟩
  · exact ⟨-(U i), rfl, hnegRep⟩
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_derivative p hD a b (w i) (d i) (hderiv i)

/-- Recover the default-value signed-data estimate by specializing the
representative to the source mixed inclusion. -/
private theorem dd34_negative_family_data_ae_joint_compat {n : ℕ} {ι : Type*}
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
  let rep : ι → PParabolic.Space n × ℝ → ℝ := fun j z =>
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j z.2) z.1
  have hrepmeas : ∀ j, AEStronglyMeasurable (rep j)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) := by
    intro j
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_joint_measurable_of_source p hD a b (u j) (F j)
      (w j) (hboch j) (hF j) (hdecomp j)
  have hrepsec : ∀ j, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, rep j (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w j t) x := by
    intro j
    filter_upwards with t
    filter_upwards with x
    rfl
  have hdecompRep : ∀ j, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), u j z = F j z + rep j z := by
    intro j
    simpa [rep] using hdecomp j
  simpa only [rep] using PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negative_family_data_joint_ae p D hD a b k Nbd u F w d
    rep hboch hF hwlp U hUrep hderiv hrepmeas hrepsec hdecompRep horder i

end Wiener.Resolutivity.Dirichlet

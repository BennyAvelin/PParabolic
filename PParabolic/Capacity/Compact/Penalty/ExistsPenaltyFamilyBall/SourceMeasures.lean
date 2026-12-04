/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
import PParabolic.Analysis.TestFunctions.DensityUniqueness

/-!
Source-measure identification for the penalty-family existence proof.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

private theorem comap_withDensity_subtype {n : ℕ}
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (g : PParabolic.Space n × ℝ → ℝ≥0∞) :
    Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) (volume.withDensity g) =
      (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume).withDensity
        (fun z : Ω => g z.val) := by
  classical
  ext s hs
  rw [comap_subtype_coe_apply hΩ.measurableSet,
    withDensity_apply _
      ((MeasurableEmbedding.subtype_coe hΩ.measurableSet).measurableSet_image.mpr hs),
    withDensity_apply _ hs]
  exact (MeasureTheory.setLIntegral_subtype hΩ.measurableSet s g).symm

private theorem finite_of_compact_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [Measure.Regular μ] {K : Set X} (hK : IsCompact K)
    (hsupp : μ.support ⊆ K) : IsFiniteMeasure μ := by
  have hKae : K ∈ ae μ := by
    filter_upwards [Measure.support_mem_ae_of_regular (μ := μ)] with x hx
    exact hsupp hx
  have hrestrict : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem hKae
  have hfinite : μ Set.univ < ∞ := by
    rw [← hrestrict]
    simpa using hK.measure_lt_top
  exact ⟨hfinite⟩

/-- Identify every actual penalty source
measure with its density on Ω, keep the selected limit measure, and carry the
same approximating value/gradient family. -/
theorem source_measures_eq_penalty_densities
    {n : ℕ} {Ω : Set (PParabolic.Space n × ℝ)}
    (p : PParabolic.Exponent) (hΩ : IsOpen Ω)
    (KΩ : Set Ω) (hKΩ : IsCompact KΩ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, Continuous (fun z : Ω => u j z.val))
    (hu0 : ∀ (j : ℕ) (z : Ω), 0 ≤ u j z.val)
    (hψzero : ∀ z : Ω, z ∉ KΩ → ψ z.val = 0)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (D : Set (PParabolic.Space n)) (b c : ℝ)
    (paths : ℕ → (T : ℝ) → (hT : b < T) →
      PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hpath : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t :
            PParabolic.Space n → ℝ))
    (hG : ∀ j,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (u j) (G j) ∧
      ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable H (volume.restrict Ω) →
        (∀ E, IsOpen E → ∀ s t, s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) →
          closure (PParabolic.spaceTimeCylinder E s t) ⊆ Ω →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t (u j) H) →
        G j =ᵐ[volume.restrict Ω] H)
    (νΩ : ℕ → Measure Ω)
    (hνΩloc : ∀ j, IsLocallyFiniteMeasure (νΩ j))
    (hνΩreg : ∀ j, Measure.Regular (νΩ j))
    (hbase : IsLocallyFiniteMeasure
      (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume))
    (hsource : ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule Ω),
      (∫ z : Ω,
        (((j + 1 : ℕ) : ℝ) * max (ψ z.val - u j z.val) 0) * φ.val z.val
          ∂Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume) =
        ∫ z : Ω, φ.val z.val ∂νΩ j)
    (μΩ : Measure Ω)
    (hμΩloc : IsLocallyFiniteMeasure μΩ)
    (hμΩreg : Measure.Regular μΩ)
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂νΩ j) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μΩ)))
    (μT : ∀ T (_hct : c < T),
      Measure (PParabolic.spaceTimeCylinder D b T))
    (νT : ∀ T (_hct : c < T),
      ℕ → Measure (PParabolic.spaceTimeCylinder D b T))
    (hμcarrier : ∀ T (_hct : c < T)
      (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T)),
      (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂μT T _hct) =
        ∫ z : Ω, φ.val z.val ∂μΩ)
    (hνcarrier : ∀ T (_hct : c < T) j
      (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T)),
      (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂νT T _hct j) =
        ∫ z : Ω, φ.val z.val ∂νΩ j)
    :
    (((∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t :
            PParabolic.Space n → ℝ)) ∧
      (∀ T (_hct : c < T),
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T),
        (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂μT T _hct) =
          ∫ z : Ω, φ.val z.val ∂μΩ) ∧
      ∀ (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T)),
        (∫ z : PParabolic.spaceTimeCylinder D b T, φ.val z.val ∂νT T _hct j) =
          ∫ z : Ω, φ.val z.val ∂Measure.comap (Subtype.val : Ω →
            PParabolic.Space n × ℝ) (volume.withDensity (fun z :
              PParabolic.Space n × ℝ => ENNReal.ofReal (((j + 1 : ℕ) : ℝ) *
                max (ψ z - u j z) 0)))))) ∧
      (IsFiniteMeasure μΩ ∧ Measure.Regular μΩ ∧ μΩ.support ⊆ KΩ) ∧
      (∀ j, νΩ j = Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun z : PParabolic.Space n × ℝ =>
          ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0))) ∧
        IsFiniteMeasure (νΩ j) ∧ Measure.Regular (νΩ j) ∧
        (νΩ j).support ⊆ KΩ ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
          p Ω (u j) (G j) ∧
        (∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          AEStronglyMeasurable H (volume.restrict Ω) →
          (∀ E, IsOpen E → ∀ s t, s < t →
            IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) →
            closure (PParabolic.spaceTimeCylinder E s t) ⊆ Ω →
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t (u j) H) →
          G j =ᵐ[volume.restrict Ω] H)) := by
  classical
  let base : Measure Ω :=
    Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume
  haveI : IsLocallyFiniteMeasure base := hbase
  let r : ℕ → Ω → ℝ := fun j z =>
    ((j + 1 : ℕ) : ℝ) * max (ψ z.val - u j z.val) 0
  have hr (j : ℕ) : Continuous (r j) := by
    dsimp [r]
    exact Continuous.mul continuous_const
      (Continuous.max ((hψ.comp continuous_subtype_val).sub (hu j)) continuous_const)
  have hr0 (j : ℕ) (z : Ω) : 0 ≤ r j z := by
    dsimp [r]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hrzero (j : ℕ) (z : Ω) (hz : z ∉ KΩ) : r j z = 0 := by
    dsimp [r]
    rw [hψzero z hz]
    rw [max_eq_right (sub_nonpos.mpr (hu0 j z))]
    simp
  let ρ : ℕ → Measure Ω := fun j =>
    (Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume).withDensity
      (fun z => ENNReal.ofReal (r j z))
  have hρloc (j : ℕ) : IsLocallyFiniteMeasure (ρ j) := by
    dsimp [ρ, base]
    exact IsLocallyFiniteMeasure.withDensity_ofReal (hr j)
  have hρreg (j : ℕ) : Measure.Regular (ρ j) := by
    letI : IsLocallyFiniteMeasure (ρ j) := hρloc j
    letI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (ρ j)
  have hρzero (j : ℕ) : ρ j KΩᶜ = 0 := by
    dsimp [ρ, base]
    rw [withDensity_apply _ hKΩ.isClosed.measurableSet.compl]
    change (∫⁻ z, ENNReal.ofReal (r j z)
      ∂(Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ) volume).restrict KΩᶜ) = 0
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hKΩ.isClosed.measurableSet.compl] with z hz
    simp [hrzero j z hz]
  have hρae (j : ℕ) : KΩ ∈ ae (ρ j) := by
    simpa using (measure_eq_zero_iff_ae_notMem.mp (hρzero j))
  have hρsupport (j : ℕ) : (ρ j).support ⊆ KΩ :=
    Measure.support_subset_of_isClosed hKΩ.isClosed (hρae j)
  have hρfinite (j : ℕ) : IsFiniteMeasure (ρ j) :=
    letI : IsLocallyFiniteMeasure (ρ j) := hρloc j
    letI : Measure.Regular (ρ j) := hρreg j
    finite_of_compact_support (ρ j) hKΩ (hρsupport j)
  have hρeq (j : ℕ) : νΩ j = ρ j := by
    dsimp [ρ, r]
    exact PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.eq_withDensity_of_integral_smoothTest_eq
      hΩ (νΩ j) (hνΩloc j) (hνΩreg j)
      (fun z : Ω => ((j + 1 : ℕ) : ℝ) * max (ψ z.val - u j z.val) 0)
      (hr j) (hr0 j) hbase (hsource j)
  have hρexplicit (j : ℕ) : ρ j =
      Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun z : PParabolic.Space n × ℝ =>
          ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * max (ψ z - u j z) 0))) := by
    dsimp [ρ, r]
    symm
    exact comap_withDensity_subtype Ω hΩ _
  have hνsupport (j : ℕ) : (νΩ j).support ⊆ KΩ := by
    rw [hρeq j]
    exact hρsupport j
  haveI : ∀ j, IsLocallyFiniteMeasure (νΩ j) := hνΩloc
  haveI : ∀ j, Measure.Regular (νΩ j) := hνΩreg
  haveI : IsLocallyFiniteMeasure μΩ := hμΩloc
  haveI : Measure.Regular μΩ := hμΩreg
  have hμΩsupport : μΩ.support ⊆ KΩ :=
    (PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit
      Ω hΩ νΩ μΩ KΩ hKΩ hνsupport hlim).1
  have hμΩfinite : IsFiniteMeasure μΩ :=
    finite_of_compact_support μΩ hKΩ hμΩsupport
  refine ⟨⟨hpath, ?_⟩, ?_⟩
  · intro T _hct
    refine ⟨hμcarrier T _hct, ?_⟩
    intro j φ
    rw [hνcarrier T _hct j φ, hρeq j, hρexplicit j]
  refine ⟨⟨hμΩfinite, hμΩreg, hμΩsupport⟩, ?_⟩
  intro j
  refine ⟨?_, ?_, hνΩreg j, ?_, (hG j).1, (hG j).2⟩
  · exact (hρeq j).trans (hρexplicit j)
  · rw [hρeq j]
    exact hρfinite j
  · rw [hρeq j]
    exact hρsupport j

end PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Regularity.Moser.Cutoff.Measures

/-! Locality and uniqueness for potential Riesz measure representatives. -/

public section
noncomputable section

open Set MeasureTheory Filter

namespace PParabolic.IsRieszMeasure

/-- 
(manuscript, `def:riesz-measure`):
the full Riesz measure realization is unchanged when its real representative is
replaced by a pointwise equal function on the open carrier. -/
theorem congr_on {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g U)
    (μ : Measure U) (hf : PParabolic.IsRieszMeasure p U f μ) :
    PParabolic.IsRieszMeasure p U g μ := by
  obtain ⟨hloc, hreg, G, hG, hrep⟩ := hf
  have hAE : f =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hfg hz
  have hGG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U g G := by
    refine ⟨hG.1, ?_⟩
    intro D hD a c hac hc hsub
    have hC : PParabolic.spaceTimeCylinder D a c ⊆ U :=
      subset_closure.trans hsub
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤
        volume.restrict U := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hC le_rfl
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hG.2 D hD a c hac hc hsub) (ae_mono hm hAE) EventuallyEq.rfl
  refine ⟨hloc, hreg, G, hGG, ?_⟩
  intro φ
  have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ =ᵐ[volume.restrict U]
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g G φ := by
    filter_upwards [hAE] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
  exact ⟨(hrep φ).1.congr he, (integral_congr_ae he.symm).trans (hrep φ).2⟩

/-- A precompact spacetime cylinder contained in an open carrier. -/
private structure RieszInteriorCylinder {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) where
  D : Set (PParabolic.Space n)
  b : ℝ
  T : ℝ
  hD : IsOpen D
  hbT : b < T
  compact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))
  subset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U

/-- Every point of an open spacetime set lies in a precompact open cylinder. -/
private theorem point_precompact_cylinder {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) {y : PParabolic.Space n × ℝ} (hy : y ∈ U) :
    ∃ (D : Set (PParabolic.Space n)) (b T : ℝ), IsOpen D ∧ b < T ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) ∧
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U ∧
      y ∈ PParabolic.spaceTimeCylinder D b T := by
  obtain ⟨V, W, hV, hyV, hW, hyW, hVW⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hy)
  obtain ⟨D, hD, hxD, hDV, hcD⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({y.1} : Set (PParabolic.Space n))) hV
    (singleton_subset_iff.mpr hyV)
  obtain ⟨a, c, ⟨hac, htc⟩, hacW⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hyW)
  let b := (a + y.2) / 2
  let T := (y.2 + c) / 2
  have hb : b < y.2 := by dsimp [b]; linarith only [hac]
  have hT : y.2 < T := by dsimp [T]; linarith only [htc]
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (hb.trans hT).ne]
  refine ⟨D, b, T, hD, hb.trans hT, ?_, ?_, ?_⟩
  · rw [hclosed]
    exact hcD.prod isCompact_Icc
  · rw [hclosed]
    intro z hz
    apply hVW
    refine ⟨hDV hz.1, hacW ?_⟩
    dsimp [b, T] at hz
    exact ⟨by linarith only [hac, hz.2.1], by linarith only [htc, hz.2.2]⟩
  · exact ⟨hxD (mem_singleton _), hb, hT⟩

/-- Coherent local energy supplies the Bochner profiles required by the weak
supersolution definition. -/
private theorem localBochner_of_coherentGradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  classical
  let C (r : RieszInteriorCylinder U) := PParabolic.spaceTimeCylinder r.D r.b r.T
  have hCop (r : RieszInteriorCylinder U) : IsOpen (C r) := r.hD.prod isOpen_Ioo
  have hCsub (r : RieszInteriorCylinder U) : C r ⊆ U := subset_closure.trans r.subset
  have hwhole : U ⊆ ⋃ r : RieszInteriorCylinder U, C r := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hc, hs, hym⟩ := point_precompact_cylinder hU hy
    exact mem_iUnion.mpr ⟨⟨D, b, T, hD, hbT, hc, hs⟩, hym⟩
  obtain ⟨s, hs, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover C hCop hwhole
  let I := s
  let _ : Countable I := hs.to_subtype
  have hcover : U = ⋃ i : I, C i.val := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨r, hr⟩ := mem_iUnion.mp (hsub hy)
      obtain ⟨hrs, hyr⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨⟨r, hrs⟩, hyr⟩
    · exact iUnion_subset (fun i => hCsub i.val)
  have hlocalAEM (i : I) :
      AEStronglyMeasurable u (volume.restrict (C i.val)) := by
    let r := i.val
    have hE := hG.2 r.D r.hD r.b r.T r.hbT r.compact r.subset
    rw [← PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hE.value_memLp.aestronglyMeasurable
  have huAEM : AEStronglyMeasurable u (volume.restrict U) := by
    rw [hcover, aestronglyMeasurable_iUnion_iff]
    exact hlocalAEM
  refine ⟨huAEM, ?_⟩
  intro D hD a b hab hc hsub
  have hclosed :
      closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hDc : IsCompact (closure D) := by
    have hh := hc.image continuous_fst
    rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hab.le)] at hh
    exact hh
  have hDbounded : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  have hE := hG.2 D hD a b hab hc hsub
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDbounded a b u hE.value_memLp.aestronglyMeasurable).mpr ⟨G, hE⟩

/-- The positive measure in a full Riesz realization supplies the weak sign;
its coherent gradient and cylinder energies supply the local Bochner data. -/
private theorem weakSupersolution_of_rieszMeasure {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (μ : Measure U)
    (hμ : PParabolic.IsRieszMeasure p U u μ) :
    PParabolic.IsWeakSupersolution p U u := by
  obtain ⟨_, _, G, hG, hrep⟩ := hμ
  refine ⟨localBochner_of_coherentGradient p U hU u G hG, G, hG, ?_⟩
  intro φ hφ
  rw [(hrep φ).2]
  exact integral_nonneg (fun z => hφ z.val)

end PParabolic.IsRieszMeasure

namespace PParabolic.GeneralReference.IsPotentialRieszMeasure

/-- 
(manuscript, `def:riesz-measure`):
two realizations of the same finite EReal function have the same measure.
The real representatives are chosen internally, their equality follows from
the EReal representation clauses, and weak supersolution status follows from
the positive measure identity and coherent local energy. -/
theorem measure_eq {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : U → EReal)
    (μ ν : Measure U)
    (hμ : PParabolic.GeneralReference.IsPotentialRieszMeasure p U v μ)
    (hν : PParabolic.GeneralReference.IsPotentialRieszMeasure p U v ν) :
    μ = ν := by
  obtain ⟨hU, fμ, hfμ, hμRiesz⟩ := hμ
  obtain ⟨_hUν, fν, hfν, hνRiesz⟩ := hν
  have hEq : EqOn fμ fν U := by
    intro z hz
    exact EReal.coe_injective ((hfμ ⟨z, hz⟩).trans (hfν ⟨z, hz⟩).symm)
  have hνμ := PParabolic.IsRieszMeasure.congr_on p U hU fν fμ hEq.symm ν hνRiesz
  have hweak := PParabolic.IsRieszMeasure.weakSupersolution_of_rieszMeasure p U hU fμ μ hμRiesz
  obtain ⟨μ₀, _hμ₀, huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU fμ hweak
  exact (huniq μ hμRiesz).trans (huniq ν hνμ).symm

end PParabolic.GeneralReference.IsPotentialRieszMeasure

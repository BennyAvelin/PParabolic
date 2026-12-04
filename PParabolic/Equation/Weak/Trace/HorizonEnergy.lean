/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
import PParabolic.Regularity.Moser.Cutoff.Measures
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import Mathlib.Tactic

/-! Coherent gradients and local energy from horizon and ball estimates.-/

public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Equation.Internal.LocalEnergy.Weak
/-- Pass almost-everywhere inequalities on almost every time section to the cylinder. -/
theorem ae_le_on_cylinder_of_ae_le_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w
      (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        v (x, t.val) ≤ w (x, t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        v (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure, hμ]
    exact hv
  have hwm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        w (y.1, y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure, hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections
    (PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1, y.2.val)) (fun y => w (y.1, y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/-- An actual-reaction path agrees on every horizon with the uniquely selected
clipped-penalty path.
-/

theorem exists_coherentSpatialGradient_of_ball_horizon_energy
    {n : ℕ} (p : PParabolic.Exponent) (R b c : ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (u j)
      (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (horizonEnergy : ∀ j T (_hct : c < T),
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall R) b T (u j) J) :
    ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j) G ∧
      ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable H
          (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) →
        (∀ E, IsOpen E → ∀ s t, s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) →
          closure (PParabolic.spaceTimeCylinder E s t) ⊆
            PParabolic.Analysis.Comparison.continuationCylinder R b →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t (u j) H) →
        G =ᵐ[volume.restrict
          (PParabolic.Analysis.Comparison.continuationCylinder R b)] H := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Analysis.Comparison.continuationCylinder R b
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hΩ : IsOpen Ω := by
    change IsOpen (D ×ˢ Ioi b)
    exact hD.prod isOpen_Ioi
  have hUm (j : ℕ) : AEStronglyMeasurable (u j) (volume.restrict Ω) :=
    (hcont j).aestronglyMeasurable hΩ.measurableSet
  have hlocal (j : ℕ) :
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω (u j) := by
    refine ⟨hUm j, ?_⟩
    intro E hE s t hst hc hsub
    have hclosed :
        closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hEcompact : IsCompact (closure E) := by
      have hh := hc.image continuous_fst
      rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hst.le)] at hh
      exact hh
    have hEbounded : Bornology.IsBounded E :=
      hEcompact.isBounded.subset subset_closure
    have hEsub : E ⊆ D := by
      intro x hx
      have hmid : s < (s + t) / 2 ∧ (s + t) / 2 < t := by
        constructor <;> nlinarith [hst]
      have hz : (x, (s + t) / 2) ∈ PParabolic.spaceTimeCylinder E s t := by
        simp [PParabolic.spaceTimeCylinder, hx, hmid]
      have hzΩ := hsub (subset_closure hz)
      change (x, (s + t) / 2) ∈ D ×ˢ Ioi b at hzΩ
      exact hzΩ.1
    by_cases hEempty : E = ∅
    · have hzero := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty
        p s t (u j) (fun _ => 0)
      have hzeroE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t
          (u j) (fun _ => 0) := by
        simpa [hEempty] using hzero
      have hzeroProfile :=
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
          hE hEbounded hzeroE
      obtain ⟨z, hzMem, hzSections⟩ := hzeroProfile
      refine ⟨z, hzMem, ?_⟩
      filter_upwards [hzSections] with τ hτ
      simpa [hEempty] using hτ.1
    · have hEnonempty : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hEempty
      let S : ℝ := max c t + 1
      have hcS : c < S := by
        dsimp [S]
        linarith [le_max_left c t]
      obtain ⟨J, hJ⟩ := horizonEnergy j S hcS
      have htime : Ioo s t ⊆ Ioo b S := by
        intro r hr
        obtain ⟨x, hx⟩ := hEnonempty
        have hz : (x, r) ∈ PParabolic.spaceTimeCylinder E s t := by
          simp [PParabolic.spaceTimeCylinder, hx, hr]
        have hzΩ := hsub (subset_closure hz)
        change (x, r) ∈ D ×ˢ Ioi b at hzΩ
        refine ⟨hzΩ.2, ?_⟩
        dsimp [S]
        linarith [le_max_right c t, hr.2]
      have hrestricted :=
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
          hJ hEsub htime
      obtain ⟨z, hzMem, hzSections⟩ :=
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
          hE hEbounded hrestricted
      refine ⟨z, hzMem, ?_⟩
      filter_upwards [hzSections] with τ hτ
      exact hτ.1
  intro j
  obtain ⟨G, hGm, hGE, _hpair, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hΩ (u j) (hlocal j)
  refine ⟨G, ?_, ?_⟩
  · refine ⟨hGm, ?_⟩
    intro E hE s t hst hc hsub
    exact (hGE E hE s t hst hc hsub).1
  · intro H hHm hH
    exact (huniq H hHm hH).1

private theorem weakIntegral_restrict_eq_ambient {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : tsupport φ ⊆ U) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict U) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
        ∂(volume : Measure (PParabolic.Space n × ℝ)) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    p u G φ (fun hyφ => hy (hφ hyφ))

private theorem weakIntegrals_congr_of_inner_ae {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {E : Set (PParabolic.Space n)} (hE : IsOpen E) {s t : ℝ}
    {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder E s t)
    (hGH : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ))) =
    ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ)) := by
  let C := PParabolic.spaceTimeCylinder E s t
  have hCmeas : MeasurableSet C := (hE.prod isOpen_Ioo).measurableSet
  have hGH' : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[
      (volume : Measure (PParabolic.Space n × ℝ)).restrict C]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ := by
    rw [← PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact hGH
  have hGHambient : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[
      (volume : Measure (PParabolic.Space n × ℝ))]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ := by
    filter_upwards [(ae_restrict_iff' hCmeas).mp hGH'] with y hy
    by_cases hyC : y ∈ C
    · exact hy hyC
    · have hφy : y ∉ tsupport φ := fun hyφ => hyC (hφ hyφ)
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u G φ hφy,
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p u H φ hφy]
  exact integral_congr_ae hGHambient

/-- Glue the finite-horizon gradients to one coherent gradient on the continuation
cylinder, preserving the chosen potential and its Riesz measure in every
compact-test identity.
-/

theorem exists_global_weak_supersolution_with_measure_of_horizons {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (_hbc : b < c)
    (U : PParabolic.Space n × ℝ → ℝ)
    (muOmega : Measure (PParabolic.euclideanBall R ×ˢ Ioi b))
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) U)
    (horizonData : ∀ T (_hct : c < T),
      ∃ HT : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) U HT ∧
        PParabolic.IsWeakSupersolutionWith p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) U HT ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val)
            (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val z
            ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) =
            ∫ z : PParabolic.euclideanBall R ×ˢ Ioi b, φ.val z.val ∂muOmega) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) U H ∧
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) U H ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.Analysis.Comparison.continuationCylinder R b),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val)
          (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z
          ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) =
          ∫ z : PParabolic.euclideanBall R ×ˢ Ioi b, φ.val z.val ∂muOmega := by
  classical
  let D := PParabolic.euclideanBall (n := n) R
  let Omega := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hOmegaOpen : IsOpen Omega :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  obtain ⟨H, hHm, hHE, hHint, _huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hOmegaOpen U hlocal
  have hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
      p Omega U H := by
    refine ⟨hHm, ?_⟩
    intro E hE s t hst hc hs
    exact (hHE E hE s t hst hc hs).1
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
      p Omega U H := by
    refine ⟨hlocal.1, hHm, ?_⟩
    intro E hE hc s t hst hsubset
    have hclosed :
        closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) := by
      rw [hclosed]
      exact hc.prod isCompact_Icc
    have hsubset' : closure (PParabolic.spaceTimeCylinder E s t) ⊆ Omega := by
      rw [hclosed]
      exact hsubset
    exact (hHE E hE s t hst hcompact hsubset').1
  have hOmegaInt (φ : PParabolic.Analysis.smoothTestSubmodule Omega) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val)
        (volume.restrict Omega) :=
    hHint φ φ.property.1 φ.property.2.1 φ.property.2.2
  have hTimeSupport (φ : PParabolic.Analysis.smoothTestSubmodule Omega) :
      ∃ T : ℝ, c < T ∧
        tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D b T := by
    let K := tsupport φ.val
    have hK : IsCompact K := φ.property.2.1
    have hTK : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    let B := Classical.choose hTK.bddAbove
    have hB : ∀ z ∈ Prod.snd '' K, z ≤ B := Classical.choose_spec hTK.bddAbove
    let T := max c B + 1
    have hct : c < T := by
      dsimp [T]
      linarith [le_max_left c B]
    have hT : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D b T := by
      intro y hy
      have hyB : y.2 ≤ B := hB y.2 ⟨y, hy, rfl⟩
      have hyOmega := φ.property.2.2 hy
      change y.1 ∈ D ∧ b < y.2 at hyOmega
      refine ⟨hyOmega.1, hyOmega.2, ?_⟩
      dsimp [T]
      linarith [le_max_right c B]
    exact ⟨T, hct, hT⟩
  have hcompare (φ : PParabolic.Analysis.smoothTestSubmodule Omega)
      (T : ℝ) (hct : c < T)
      (hTsupport : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D b T)
      (HT : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hTcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.spaceTimeCylinder D b T) U HT) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y
        ∂volume.restrict Omega) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    obtain ⟨E, hE, hEc, hED, s, t, hbs, hst, htT, hφC⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (lt_trans _hbc hct)
        φ.property.2.1 hTsupport
    have hclosed :
        closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder E s t)) := by
      rw [hclosed]
      exact hEc.prod isCompact_Icc
    have hCsubsetT : closure (PParabolic.spaceTimeCylinder E s t) ⊆
        PParabolic.spaceTimeCylinder D b T := by
      rw [hclosed]
      intro y hy
      exact ⟨hED hy.1, lt_of_lt_of_le hbs hy.2.1,
        lt_of_le_of_lt hy.2.2 htT⟩
    have hCsubsetOmega : closure (PParabolic.spaceTimeCylinder E s t) ⊆ Omega := by
      intro y hy
      have hyT := hCsubsetT hy
      change y.1 ∈ D ∧ b < y.2 ∧ y.2 < T at hyT
      change y.1 ∈ D ∧ b < y.2
      exact ⟨hyT.1, hyT.2.1⟩
    have hHenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t U H :=
      (hHE E hE s t hst hcompact hCsubsetOmega).1
    have hTenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t U HT :=
      hTcoherent.2 E hE s t hst hcompact hCsubsetT
    have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val := by
      have hEq := PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique
        p hE hE U H HT hHenergy hTenergy
      simpa only [inter_self, max_self, min_self] using hEq.2 φ.val
    have hglobalHT := weakIntegrals_congr_of_inner_ae p U H HT hE hφC hpair
    calc
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y
          ∂volume.restrict Omega) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y
          ∂(volume : Measure (PParabolic.Space n × ℝ)) :=
            weakIntegral_restrict_eq_ambient p U H φ.property.2.2
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val y
          ∂(volume : Measure (PParabolic.Space n × ℝ)) := hglobalHT
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
            (weakIntegral_restrict_eq_ambient p U HT hTsupport).symm
  have hsign : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Omega,
      (∀ y, 0 ≤ φ.val y) →
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y
        ∂volume.restrict Omega := by
    intro φ hφ
    obtain ⟨T, hct, hTsupport⟩ := hTimeSupport φ
    obtain ⟨HT, hTcoherent, hTweak, hTidentity⟩ := horizonData T hct
    let φT : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D b T) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hTsupport⟩
    have hcompare' := hcompare φ T hct hTsupport HT hTcoherent
    have hsignT : 0 ≤ ∫ y,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φT.val y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
      hTweak.2 φT (fun y => hφ y)
    rw [hcompare']
    exact hsignT
  have hweak : PParabolic.IsWeakSupersolutionWith p Omega U H :=
    ⟨hraw, hsign⟩
  refine ⟨H, hcoherent, hweak, ?_⟩
  intro φ
  refine ⟨hOmegaInt φ, ?_⟩
  obtain ⟨T, hct, hTsupport⟩ := hTimeSupport φ
  obtain ⟨HT, hTcoherent, _hTweak, hTidentity⟩ := horizonData T hct
  let φT : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hTsupport⟩
  calc
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val y
        ∂volume.restrict Omega) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φT.val y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
          hcompare φ T hct hTsupport HT hTcoherent
    _ = ∫ z : PParabolic.euclideanBall R ×ˢ Ioi b, φT.val z.val ∂muOmega :=
          (hTidentity φT).2

/-- (manuscript, `lem:growth`): All-ball full energy gives local energy on the
whole space, together with the original-bottom restriction needed on each doubled
ball.
-/
theorem hasLocalEnergy_of_forall_ball_energy {n : ℕ} (p : PParabolic.Exponent) (b T : ℝ)
    (_hbt : b < T) (U : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hball : ∀ R : ℝ, 0 < R →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T U G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b T U G ∧
      ∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < T →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          (PParabolic.euclideanBall (2 * R)) b s U G := by
  classical
  refine ⟨?_, ?_⟩
  · let μ : Measure (PParabolic.Space n × ℝ) :=
      (volume.prod volume).restrict (Set.univ ×ˢ Ioo b T)
    have hmeasure (D : Set (PParabolic.Space n)) :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n) D b T =
          μ.restrict (D ×ˢ Ioo b T) := by
      calc
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
            (volume.prod volume).restrict (D ×ˢ Ioo b T) := Measure.prod_restrict D (Ioo b T)
        _ = ((volume.prod volume).restrict (Set.univ ×ˢ Ioo b T)).restrict
            (D ×ˢ Ioo b T) := by
          rw [Measure.restrict_restrict_of_subset
            (Set.prod_mono (subset_univ D) (Subset.rfl))]
        _ = μ.restrict (D ×ˢ Ioo b T) := rfl
    have hcover : (⋃ k : ℕ,
        PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) ×ˢ Ioo b T) =
          PParabolic.spaceTimeCylinder Set.univ b T := by
      have hballs : (⋃ k : ℕ, PParabolic.euclideanBall (n := n) ((k : ℝ) + 1)) =
          (Set.univ : Set (PParabolic.Space n)) := by
        rw [Set.iUnion_eq_univ_iff]
        intro x
        obtain ⟨k, hk⟩ := exists_nat_gt (PParabolic.spatialLength x)
        refine ⟨k, ?_⟩
        change PParabolic.spatialLength x < (k : ℝ) + 1
        exact lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
      ext z
      rcases z with ⟨x, t⟩
      simp only [Set.mem_iUnion, Set.mem_prod, PParabolic.spaceTimeCylinder]
      constructor
      · rintro ⟨k, hx, ht⟩
        exact ⟨(Set.mem_univ x), ht⟩
      · rintro ⟨_, ht⟩
        have hx : x ∈ ⋃ k : ℕ, PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) := by
          rw [hballs]
          exact Set.mem_univ x
        rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
        exact ⟨k, hk, ht⟩
    have hlocal (k : ℕ) : AEStronglyMeasurable U
        (μ.restrict (PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) ×ˢ Ioo b T)) := by
      have hmem := (hball ((k : ℝ) + 1) (by positivity)).value_memLp.aestronglyMeasurable
      rw [← hmeasure (PParabolic.euclideanBall (n := n) ((k : ℝ) + 1))]
      exact hmem
    have hglobal : AEStronglyMeasurable U (μ.restrict
        (⋃ k : ℕ, PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) ×ˢ Ioo b T)) :=
      AEStronglyMeasurable.iUnion hlocal
    have hμSupport : μ.restrict (Set.univ ×ˢ Ioo b T) = μ := by
      dsimp [μ]
      exact Measure.restrict_restrict_of_subset (Set.Subset.rfl)
    have hμ : μ.restrict
        (⋃ k : ℕ, PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) ×ˢ Ioo b T) = μ := by
      calc
        _ = μ.restrict (PParabolic.spaceTimeCylinder Set.univ b T) := congrArg μ.restrict hcover
        _ = μ := by simpa [PParabolic.spaceTimeCylinder] using hμSupport
    have hUμ : AEStronglyMeasurable U μ := hμ ▸ hglobal
    have hwholeMeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n) Set.univ b T = μ :=
      (hmeasure Set.univ).trans hμSupport
    have hU : AEStronglyMeasurable U
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n) Set.univ b T) := by
      exact hwholeMeasure.symm ▸ hUμ
    have hGlocal (k : ℕ) : AEStronglyMeasurable G
        (μ.restrict (PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) ×ˢ Ioo b T)) := by
      have hmem := (hball ((k : ℝ) + 1) (by positivity)).gradient_memLp.aestronglyMeasurable
      rw [← hmeasure (PParabolic.euclideanBall (n := n) ((k : ℝ) + 1))]
      exact hmem
    have hGglobal : AEStronglyMeasurable G (μ.restrict
        (⋃ k : ℕ, PParabolic.euclideanBall (n := n) ((k : ℝ) + 1) ×ˢ Ioo b T)) :=
      AEStronglyMeasurable.iUnion hGlocal
    have hGμ : AEStronglyMeasurable G μ := hμ ▸ hGglobal
    have hG : AEStronglyMeasurable G
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n) Set.univ b T) := by
      exact hwholeMeasure.symm ▸ hGμ
    refine ⟨hU, hG, ?_⟩
    intro V hV hcV hcVU a c hba hac hcT
    have hspatialContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using
          (PParabolic.HilbertVec.ofVecL n).continuous.norm
    obtain ⟨R, hR, hVR⟩ := (hcV.image hspatialContinuous).isBounded.subset_ball_lt
      0 (0 : ℝ)
    have hclosureBall : closure V ⊆ PParabolic.euclideanBall (n := n) R := by
      intro x hx
      have hx' := hVR ⟨x, hx, rfl⟩
      have hxabs : |PParabolic.spatialLength x| < R := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx'
      have hxnonneg : 0 ≤ PParabolic.spatialLength x := by
        unfold PParabolic.spatialLength
        exact Real.sqrt_nonneg _
      change PParabolic.spatialLength x < R
      simpa [abs_of_nonneg hxnonneg] using hxabs
    have henergy := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      (h := hball R hR) (subset_closure.trans hclosureBall)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
    exact henergy
  · intro R hR s hbs hsT
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      (h := hball (2 * R) (by positivity)) (by intro x hx; exact hx)
      (fun _ ht => ⟨ht.1, ht.2.trans hsT⟩)

end PParabolic.Equation.Internal.LocalEnergy.Weak

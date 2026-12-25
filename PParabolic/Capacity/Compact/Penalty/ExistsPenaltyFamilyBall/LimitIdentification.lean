/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Necessity.ContinuousPenalization
public import PParabolic.Equation.Weak.RawEnergyAdapters
public import PParabolic.Regularity.Moser.Cutoff.Measures

/-! Local weak limit identification for the selected horizon suprema in the penalty-family proof. -/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

private theorem ae_eq_cylinder_of_subset {n : ℕ} {D : Set (PParabolic.Space n)}
    {s t : ℝ} {U : Set (PParabolic.Space n × ℝ)}
    {f g : PParabolic.Space n × ℝ → ℝ}
    (hsub : PParabolic.spaceTimeCylinder D s t ⊆ U)
    (hfg : f =ᵐ[volume.restrict U] g) :
    f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t] g := by
  rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
  exact hfg.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))

/-- Transfer each supplied finite-horizon supremum to the same limiting potential and Riesz measure, retaining
local Bochner--Sobolev membership without a global limit gradient. -/
theorem local_bochner_sobolev_and_horizon_weak_formulation_of_selected_suprema {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (_hbc : b < c)
    (U : PParabolic.Space n × ℝ → ℝ)
    (muOmega : Measure (PParabolic.euclideanBall R ×ˢ Ioi b))
    (hUcont : ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b))
    (horizonData : ∀ T (_hct : c < T),
      ∃ (w : ℕ → PParabolic.Space n × ℝ → ℝ)
        (HT : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (muT : Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)),
        PParabolic.IsWeakSupersolutionWith p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
          (fun z => sSup (Set.range (fun j => w j z))) HT ∧
        (∀ᵐ z ∂volume.restrict
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          sSup (Set.range (fun j => w j z)) = U z) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => sSup (Set.range (fun j => w j z))) HT φ.val z
              ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) =
            ∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
              φ.val z.val ∂muT) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
          (∫ z : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
              φ.val z.val ∂muT) =
            ∫ z : PParabolic.euclideanBall R ×ˢ Ioi b, φ.val z.val ∂muOmega)) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) U ∧
      ∀ T (_hct : c < T),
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
              ∫ z : PParabolic.euclideanBall R ×ˢ Ioi b, φ.val z.val ∂muOmega := by
  classical
  let D := PParabolic.euclideanBall (n := n) R
  let Omega := PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b
  have hOmegaOpen : IsOpen Omega :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hUsubset : Omega ⊆ closure D ×ˢ Ici b := by
    intro z hz
    change z.1 ∈ D ∧ b < z.2 at hz
    exact ⟨subset_closure hz.1, hz.2.le⟩
  have hUmeas : AEStronglyMeasurable U (volume.restrict Omega) :=
    (hUcont.mono hUsubset).aestronglyMeasurable hOmegaOpen.measurableSet
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Omega U := by
    refine ⟨hUmeas, ?_⟩
    intro E hE s t hst hc hsub
    let S : ℝ := max c t + 1
    have hcS : c < S := by
      dsimp [S]
      linarith [le_max_left c t]
    have htS : t < S := by
      dsimp [S]
      linarith [le_max_right c t]
    obtain ⟨w, HT, muS, hsup, hsupU, _hidentityS, _hmeasureS⟩ :=
      horizonData S hcS
    let V : PParabolic.Space n × ℝ → ℝ := fun z => sSup (Set.range (fun j => w j z))
    have hclosed :
        closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hclosureS :
        closure (PParabolic.spaceTimeCylinder E s t) ⊆
          PParabolic.spaceTimeCylinder D b S := by
      intro z hz
      have hzprod : z ∈ closure E ×ˢ Icc s t := by
        rw [← hclosed]
        exact hz
      have hzOmega := hsub hz
      change z.1 ∈ D ∧ b < z.2 at hzOmega
      exact ⟨hzOmega.1, hzOmega.2, lt_of_le_of_lt hzprod.2.2 htS⟩
    have hprodS : closure E ×ˢ Icc s t ⊆
        PParabolic.spaceTimeCylinder D b S := by
      rw [← hclosed]
      exact hclosureS
    have hEcompact : IsCompact (closure E) := by
      have hh := hc.image continuous_fst
      rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hst.le)] at hh
      exact hh
    have hEbounded : Bornology.IsBounded E :=
      hEcompact.isBounded.subset subset_closure
    have hEsub : PParabolic.spaceTimeCylinder E s t ⊆
        PParabolic.spaceTimeCylinder D b S := by
      intro z hz
      exact hclosureS (subset_closure hz)
    have hsupAE : V =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder E s t)] U := by
      exact hsupU.filter_mono
        (ae_mono (Measure.restrict_mono hEsub le_rfl))
    have hsupAECyl : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t] U := by
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
      exact hsupAE
    have henergyV := hsup.1.2.2 E hE hEcompact s t hst hprodS
    have henergyU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t U HT :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
        henergyV hsupAECyl EventuallyEq.rfl
    exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
      p hE hEbounded s t U henergyU.value_memLp.aestronglyMeasurable).mpr ⟨HT, henergyU⟩
  refine ⟨hlocal, ?_⟩
  intro T hct
  obtain ⟨w, HT, muT, hsup, hsupU, hidentity, hmeasure⟩ := horizonData T hct
  let Q := PParabolic.spaceTimeCylinder D b T
  let V : PParabolic.Space n × ℝ → ℝ := fun z => sSup (Set.range (fun j => w j z))
  have hQopen : IsOpen Q :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q U HT := by
    refine ⟨hsup.1.1.congr hsupU, hsup.1.2.1, ?_⟩
    intro E hE hc s t hst hprod
    have hEsub : PParabolic.spaceTimeCylinder E s t ⊆ Q := by
      intro z hz
      exact hprod ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hsupAECyl : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E s t] U :=
      ae_eq_cylinder_of_subset hEsub hsupU
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (hsup.1.2.2 E hE hc s t hst hprod) hsupAECyl EventuallyEq.rfl
  have hpair (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V HT φ.val =ᵐ[volume.restrict Q]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val := by
    filter_upwards [hsupU] with z hz
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, V, hz]
  have hweak : PParabolic.IsWeakSupersolutionWith p Q U HT := by
    refine ⟨hraw, ?_⟩
    intro φ hφnonneg
    calc
      0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V HT φ.val z
          ∂volume.restrict Q := hsup.2 φ hφnonneg
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val z
          ∂volume.restrict Q := integral_congr_ae (hpair φ)
  have hcoherent :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.coherent hraw
  refine ⟨HT, hcoherent, hweak, ?_⟩
  intro φ
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand
      hQopen hraw φ, ?_⟩
  calc
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HT φ.val z
        ∂volume.restrict Q) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V HT φ.val z
        ∂volume.restrict Q := integral_congr_ae (hpair φ).symm
    _ = ∫ z : Q, φ.val z.val ∂muT := hidentity φ
    _ = ∫ z : PParabolic.euclideanBall R ×ˢ Ioi b, φ.val z.val ∂muOmega := hmeasure φ

end PParabolic.Internal.TierA.ExistsPenaltyFamilyBall

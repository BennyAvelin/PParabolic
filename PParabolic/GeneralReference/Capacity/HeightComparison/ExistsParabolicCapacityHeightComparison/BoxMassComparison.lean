/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ContinuationMeasure
import PParabolic.GeneralReference.Continuation.BalayageOrder
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.CrossEnergyAbsorption
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricMassEnergy
import PParabolic.Capacity.Capacity.CompactContinuation
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
import PParabolic.Capacity.Infrastructure.Necessity.HeightMassConversionAlgebra

/-! Finite-box mass comparison for the parabolic capacity-height proof. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- One domain-independent
constant compares the canonical finite-box source masses at heights `λ` and
`1`. -/
theorem box_mass_comparison {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}
      (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
      (hlambda : 0 < lambda ∧ lambda ≤ 1)
      (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
      (_hInterior : ∀ j,
        (interior (Set.pi Set.univ
          (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
      (_hst : ∀ j, s j < T j)
      (_hK : d.compactSet = ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
          Icc (s j) (T j))),
      let dOne : GeneralReference.CapacityDatum n :=
        { d with height := 1, height_pos := by norm_num }
      let dLambda : GeneralReference.CapacityDatum n :=
        { d with height := lambda, height_pos := hlambda.1 }
      (GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda Set.univ).toReal ≤
        C * (lambda ^ (p.val - 1) + lambda ^ (1 / (p.val - 1))) *
          (GeneralReference.continuationMeasure hn p (Or.inr hp) dOne Set.univ).toReal := by
  classical
  obtain ⟨C_Y, hC_Y, hAbsorbed⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.source_height_absorbed_energy hn p hp
  refine ⟨8 * C_Y + 1, by nlinarith, ?_⟩
  intro N d lambda hlambda lo hi s T _hInterior _hst _hK
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let U := GeneralReference.continuation d.domain d.bottom
  let POne := GeneralReference.compactBalayageToReal p dOne
  let PLambda := GeneralReference.compactBalayageToReal p dLambda
  let μOne : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
  let μLambda : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda

  obtain ⟨hcontact, JOne, JLambda,
      hμOne, hregOne, hCohOne, hRieszOne,
      hμLambda, hregLambda, hCohLambda, hRieszLambda,
      hJOne, hJLambda, _hHolderOne, _hHolderLambda, _hTop,
      hEOneNonneg, hELambdaNonneg, _hS0, _hW, hEnergy⟩ :=
    hAbsorbed (N := N) d lambda hlambda lo hi s T _hInterior _hst _hK
  obtain ⟨HLambda, fLambda, uOne, HOne,
      hWeakLambda, _hEnergyLambdaIntegrable, _hfLambda, _hSlices,
      hContinuationOne, hWeakOne, hCohOneSym,
      hMassLambdaENN, hMassOneENN⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.symmetric_mass_energy hn p hp d lambda hlambda
      lo hi s T _hInterior _hst _hK
  dsimp only at hcontact hCohOne hCohLambda hRieszOne hRieszLambda hJOne hJLambda hEnergy hWeakLambda hContinuationOne hCohOneSym hMassLambdaENN hMassOneENN

  let EOne : ℝ := ∫ z in U, ‖JOne z‖ ^ p.val
  let ELambda : ℝ := ∫ z in U, ‖JLambda z‖ ^ p.val
  have hEOne : 0 ≤ EOne := by simpa [EOne, U] using hEOneNonneg
  have hELambda : 0 ≤ ELambda := by simpa [ELambda, U] using hELambdaNonneg
  have hEnergy' : ELambda ≤ C_Y *
      (lambda ^ p.val + lambda ^ (p.val / (p.val - 1))) * EOne := by
    simpa [ELambda, EOne, U] using hEnergy

  have hUopen : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi

  have hOneBalayage (z : U) :
      (uOne z.val : EReal) =
        GeneralReference.balayage p dOne.domain dOne.bottom
          (GeneralReference.compactObstacle dOne) z := by
    apply (GeneralReference.continuationPotential_characterization
      hn p (Or.inr hp) dOne (fun z => uOne z.val)).mpr
    funext z
    exact hContinuationOne z
  have hOneValue (z : U) : POne z.val = uOne z.val := by
    have hz := congrArg EReal.toReal (hOneBalayage z)
    simpa [POne, GeneralReference.compactBalayageToReal] using hz.symm

  have hCohOneJ :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U uOne JOne :=
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on p U hCohOne
      (fun z hz => hOneValue ⟨z, hz⟩)
  have hGradOne : HOne =ᵐ[volume.restrict U] JOne := by
    obtain ⟨_, _, _, _, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
        p hUopen uOne hWeakOne.1
    exact (huniq HOne hCohOneSym.1 hCohOneSym.2).1.symm.trans
      (huniq JOne hCohOneJ.1 hCohOneJ.2).1

  have hLambdaValue (z : U) :
      GeneralReference.compactBalayageToReal p dLambda z.val = PLambda z.val := by
    rfl
  have hCohLambda' :
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U
        (GeneralReference.compactBalayageToReal p dLambda) JLambda :=
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_on p U hCohLambda
      (fun z hz => (hLambdaValue ⟨z, hz⟩).symm)
  have hGradLambda : HLambda =ᵐ[volume.restrict U] JLambda := by
    exact PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
      p U hUopen (GeneralReference.compactBalayageToReal p dLambda) HLambda JLambda
      hWeakLambda hCohLambda'

  have hOneMassFinite : μOne Set.univ < ⊤ := by
    simpa [μOne, U] using
      (GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p (Or.inr hp) dOne).2.1
  have hLambdaMassFinite : μLambda Set.univ < ⊤ := by
    simpa [μLambda, U] using
      (GeneralReference.continuationMeasure_univ_eq_capacity_and_lt_top hn p (Or.inr hp) dLambda).2.1

  have hJOneEnergyIntegrable : Integrable (fun z => ‖JOne z‖ ^ p.val)
      (volume.restrict U) := by
    have h := (integrable_norm_rpow_iff hJOne.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mpr hJOne
    simpa only [p.q_toReal] using h
  have hJLambdaEnergyIntegrable : Integrable (fun z => ‖JLambda z‖ ^ p.val)
      (volume.restrict U) := by
    have h := (integrable_norm_rpow_iff hJLambda.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mpr hJLambda
    simpa only [p.q_toReal] using h
  have hJOneEnergyNonneg : 0 ≤ᵐ[volume.restrict U] fun z => ‖JOne z‖ ^ p.val :=
    ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hJLambdaEnergyNonneg : 0 ≤ᵐ[volume.restrict U] fun z => ‖JLambda z‖ ^ p.val :=
    ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hOneEnergyENN :
      (∫⁻ z in U, ENNReal.ofReal (‖HOne z‖ ^ p.val)) = ENNReal.ofReal EOne := by
    have hAE : (fun z => ENNReal.ofReal (‖HOne z‖ ^ p.val)) =ᵐ[
        volume.restrict U] fun z => ENNReal.ofReal (‖JOne z‖ ^ p.val) := by
      filter_upwards [hGradOne] with z hz
      rw [hz]
    rw [lintegral_congr_ae hAE,
      ← ofReal_integral_eq_lintegral_ofReal hJOneEnergyIntegrable hJOneEnergyNonneg]
  have hLambdaEnergyENN :
      (∫⁻ z in U, ENNReal.ofReal (‖HLambda z‖ ^ p.val)) = ENNReal.ofReal ELambda := by
    have hAE : (fun z => ENNReal.ofReal (‖HLambda z‖ ^ p.val)) =ᵐ[
        volume.restrict U] fun z => ENNReal.ofReal (‖JLambda z‖ ^ p.val) := by
      filter_upwards [hGradLambda] with z hz
      rw [hz]
    rw [lintegral_congr_ae hAE,
      ← ofReal_integral_eq_lintegral_ofReal hJLambdaEnergyIntegrable hJLambdaEnergyNonneg]

  have hEnergyOneBoundENN : ENNReal.ofReal EOne ≤ 2 * μOne Set.univ := by
    simpa [hOneEnergyENN, μOne, U, dOne] using hMassOneENN
  have hEnergyOneBound : EOne ≤ 2 * (μOne Set.univ).toReal := by
    have hfinite : 2 * μOne Set.univ < ⊤ := by
      exact ENNReal.mul_lt_top (by norm_num) hOneMassFinite
    have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfinite.ne).mpr
      hEnergyOneBoundENN
    simpa [ENNReal.toReal_ofReal hEOne, ENNReal.toReal_mul, hOneMassFinite.ne] using h

  have hMassLambdaBoundENN : ENNReal.ofReal (lambda / 4) * μLambda Set.univ ≤
      ENNReal.ofReal ELambda := by
    simpa [hLambdaEnergyENN, μLambda, U, dLambda] using hMassLambdaENN
  have hMassLambdaBound : (lambda / 4) * (μLambda Set.univ).toReal ≤ ELambda := by
    have hleftfinite : ENNReal.ofReal (lambda / 4) * μLambda Set.univ < ⊤ := by
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLambdaMassFinite
    have hrightfinite : ENNReal.ofReal ELambda < ⊤ := ENNReal.ofReal_lt_top
    have h := (ENNReal.toReal_le_toReal hleftfinite.ne hrightfinite.ne).mpr
      hMassLambdaBoundENN
    have hcoef : (ENNReal.ofReal (lambda / 4)).toReal = lambda / 4 :=
      ENNReal.toReal_ofReal (div_nonneg hlambda.1.le (by norm_num))
    simpa [ENNReal.toReal_mul, hcoef, ENNReal.toReal_ofReal hELambda,
      hLambdaMassFinite.ne] using h

  have hConverted :=
    PParabolic.Capacity.Internal.Necessity.height_mass_conversion_algebra
      p.val lambda C_Y EOne ELambda (2 * (μOne Set.univ).toReal)
      (μLambda Set.univ).toReal hp hlambda.1 hC_Y hEnergy' hEnergyOneBound
      hMassLambdaBound
  have hPowerNonneg : 0 ≤ lambda ^ (p.val - 1) +
      lambda ^ (1 / (p.val - 1)) := by
    exact add_nonneg (Real.rpow_nonneg hlambda.1.le _) (Real.rpow_nonneg hlambda.1.le _)
  have hMassOneNonneg : 0 ≤ (μOne Set.univ).toReal := ENNReal.toReal_nonneg
  dsimp only [dOne, dLambda]
  nlinarith [hConverted, hPowerNonneg, hMassOneNonneg]

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end

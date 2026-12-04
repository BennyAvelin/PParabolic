/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.GeneralReference.HasZeroReferenceValues

import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.OpenDomain.Locality

/-! Proof-specific old-energy pasting for the capacity added-time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem c10s_old_energy_hasEnergyOn_coherent {n : ℕ} (p : Exponent)
    (D : Set (Space n)) (b c : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b c u G) :
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (spaceTimeCylinder D b c) u G :=
  Equation.LocalEnergy.Weak.HasEnergyOn.hasCoherentSpatialGradient p D b c u G hE

/-- its zero-trace profile -/
theorem canonical_glue_old_energy {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (v : Space n × ℝ → ℝ)
    (hweak : IsWeakSupersolution p (GeneralReference.continuation D b) v)
    (hzero : GeneralReference.HasZeroReferenceValues p D b v) :
    ∃ G0 : Space n × ℝ → HilbertVec n,
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (GeneralReference.continuation D b) v G0 ∧
      ∀ c : ℝ, b < c →
        Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c v G0 ∧
        (∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D.carrier b c),
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val)
            (volume.restrict (spaceTimeCylinder D.carrier b c))) ∧
        (∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D.carrier b c),
          (∀ z, 0 ≤ φ.val z) →
          0 ≤ ∫ z in spaceTimeCylinder D.carrier b c,
            Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) := by
  classical
  rcases hweak with ⟨hlocal, G0, hG0, hsign⟩
  rcases hzero with ⟨_hmeas, ⟨w, hw, hwValue⟩, _hinitial⟩
  let Ω := GeneralReference.continuation D b
  have hD : IsOpen D.carrier := D.geometry.1
  have hbD : Bornology.IsBounded D.carrier := D.geometry.2.2.1
  refine ⟨G0, hG0, ?_⟩
  intro c hbc
  let Bc := spaceTimeCylinder D.carrier b c
  have hBcΩ : Bc ⊆ Ω := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c =
      volume.restrict Bc := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hmeasBc : AEStronglyMeasurable v (volume.restrict Bc) := by
    have hQΩ : Bc ⊆ Ω := hBcΩ
    exact hlocal.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  let z : ℝ → Sobolev p hD := fun t =>
    FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)
  have hwBc : MemLp w p.q (volume.restrict (Ioo b c)) := by
    exact hw.mono_measure (Measure.restrict_mono (by
      intro t ht
      exact ht.1) le_rfl)
  have hz : MemLp z p.q (volume.restrict (Ioo b c)) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp' hwBc
  have hwuBc : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ((z t).val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        fun x => v (x, t) := by
    filter_upwards [hwValue.filter_mono
      (ae_mono (Measure.restrict_mono (by
        intro t ht
        exact ht.1) le_rfl))] with t ht
    have hsame : ((z t).val.fst : Space n → ℝ) = (w t).val.fst := by
      rfl
    rw [hsame]
    exact ht
  have hE0 : Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c v G0 := by
    obtain ⟨Gc, hEc⟩ :=
      (Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hbD
        b c v (hμ.symm ▸ hmeasBc)).mp ⟨z, hz, hwuBc⟩
    let Q := spaceTimeCylinder D.carrier b c
    have hQopen : IsOpen Q := hD.prod isOpen_Ioo
    have hlocalQ : Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v := by
      refine ⟨hmeasBc, ?_⟩
      intro E hEopen s t hst hc hs
      exact hlocal.2 E hEopen s t hst hc (hs.trans hBcΩ)
    have hG0Q : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v G0 := by
      refine ⟨hG0.1.mono_measure (Measure.restrict_mono hBcΩ le_rfl), ?_⟩
      intro E hEopen s t hst hc hs
      exact hG0.2 E hEopen s t hst hc (hs.trans hBcΩ)
    have hGcQ := c10s_old_energy_hasEnergyOn_coherent p D.carrier b c v Gc hEc
    obtain ⟨Gstar, _hGstarm, _hGstarE, _hGstarPair, hGstarUnique⟩ :=
      Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
        p hQopen v hlocalQ
    have hGcae : Gc =ᵐ[volume.restrict Q] G0 := by
      exact (hGstarUnique Gc hGcQ.1 hGcQ.2).1.symm.trans
        (hGstarUnique G0 hG0Q.1 hG0Q.2).1
    have hGcae' : Gc =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c] G0 := by
      rw [show Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c =
        volume.restrict Q from by
          rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
          rfl]
      exact hGcae
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hEc
      EventuallyEq.rfl hGcae'
  have hInt (φ : Analysis.smoothTestSubmodule Bc) :
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val)
        (volume.restrict Bc) := by
    have hi := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      (h := hE0) hbD φ.property.1 φ.property.2.1
    rw [show Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c =
      volume.restrict Bc from hμ] at hi
    exact hi
  have hPos (φ : Analysis.smoothTestSubmodule Bc)
      (hφ : ∀ z, 0 ≤ φ.val z) :
      0 ≤ ∫ z in Bc, Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z := by
    let φΩ : Analysis.smoothTestSubmodule Ω :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hBcΩ⟩
    have hφΩ : ∀ z, 0 ≤ φΩ.val z := hφ
    have hsΩ : 0 ≤ ∫ z in Ω,
        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z := by
      simpa [φΩ] using hsign φΩ hφΩ
    have hΩint : (∫ z in Ω,
        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) =
        ∫ z, Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ω) (f :=
        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val) (by
          intro z hz
          exact Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p v G0 φ.val (fun hmem => hz (hBcΩ (φ.property.2.2 hmem))))
    have hBcint : (∫ z in Bc,
        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) =
        ∫ z, Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Bc) (f :=
        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val) (by
          intro z hz
          exact Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p v G0 φ.val (fun hmem => hz (φ.property.2.2 hmem)))
    calc
      0 ≤ ∫ z in Ω,
          Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z := hsΩ
      _ = ∫ z in Bc,
          Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z := hΩint.trans hBcint.symm
  exact ⟨hE0, hInt, hPos⟩

end PParabolic.Internal.TierC.CapacityAddedTimeSlice

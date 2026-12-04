/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Testing
public import PParabolic.Regularity.Caccioppoli.PhysicalIntegrability
public import PParabolic.Regularity.Caccioppoli.TimeWork
public import PParabolic.Regularity.Caccioppoli.Slices
public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.FullChain
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! The exact localized signed-square balance, from original full energy data. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork (p : PParabolic.Exponent) (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  (p.val * θ τ.val ^ (p.val-1) * deriv θ τ.val) *
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (fun x => χ x ^ p.val) (u.interior τ)

/-- Both missing source projections, the genuine spatial test and the original
V-star time identity are produced internally. The forcing is only locally zero. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_localized_energy_balance
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {χ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo b T) (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (Mu : ℝ)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t)
    (hbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |U y| ≤ Mu)
    (hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, χ y.1 * θ y.2.val ≠ 0 → f y = 0) :
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
      Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        |PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u τ| =
          (p.val / 2) * ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t +
          (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) +
          (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) =
          ∫ τ, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hUp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp hu hU hshare
  obtain ⟨a, ha⟩ := PParabolic.FunctionSpaces.Internal.Replacement.exists_full_joint_gradient hb z hu.1
  obtain ⟨hP, hS, hQ, hR⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.physical_densities_integrable hb hχ hcχ hχ0 hχ1 hθ hcθ hθ0 hθ1 hUp (Lp.memLp a) Mu hbound
  let G := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z
  have hG := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.fullEnergy_powerCutoffProfile (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) hp hu
  have hchain := PParabolic.FunctionSpaces.Internal.LocalEnergy.fullEnergy_weighted_time_power_upper hp hbt hu χ hχ hcχ hsχ hχ0 hχ1
    hθ hsθ
  have hphysical := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_physical_flux_expansion hp χ θ hu hshare ha hG.2.2 hP hR
  have hpde := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_localized_equation hp χ θ heq hsource hG.2.1
  have hsum : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d τ (G τ) * θ τ.val ^ p.val +
        (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    filter_upwards [hphysical, hpde] with τ hflux hPDE
    rw [hflux] at hPDE
    linarith only [hPDE]
  refine ⟨a, ha, hP, hS, hQ, hR, hchain.2.1,
    PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_abs_temporal_work χ θ hχ0 hθ0 hshare, ?_⟩
  intro t
  have hzero : (∫ τ, d τ (G τ) * θ τ.val ^ p.val +
      (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) = 0 := by
    exact integral_eq_zero_of_ae (hsum.filter_mono (ae_mono Measure.restrict_le_self))
  have hdS : Integrable (fun τ => d τ (G τ) * θ τ.val ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) := hchain.1.integrableOn
  have hpS : Integrable (fun τ => ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) := hP.integral_prod_right.integrableOn
  have hrS : Integrable (fun τ => ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) := hR.integral_prod_right.integrableOn
  have hsplit := integral_add (hdS.add hpS) hrS
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add hdS hpS] at hzero
  have ht := hchain.2.2 t
  change (∫ τ, d τ (G τ) * θ τ.val ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) =
    θ t.val ^ p.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (fun x => χ x ^ p.val) (u t) -
    (∫ τ, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) at ht
  rw [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.power_mul_weightedEnergy_eq_endpoint] at ht
  rw [PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated hb _ _ hP,
    PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated hb _ _ hR]
  change (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t + _ + _ = _
  linarith only [hzero, ht]

end Wiener.LocalEnergy.Caccioppoli

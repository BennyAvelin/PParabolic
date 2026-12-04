/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Balance
public import PParabolic.Regularity.Caccioppoli.Supremum
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! The source localized Caccioppoli estimate, including the endpoint supremum. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

/-- The constant is fixed before dimension, geometry, cutoffs, and solution and
forcing data. Given a full-energy witness and a forced equation solution with
the stated bounds, and assuming the forcing vanishes wherever the cutoff
product is nonzero, it gives a gradient representative and the endpoint energy
estimate. The value field may be any raw representative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_localized_caccioppoli_constant (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (D : Set (PParabolic.Space n))
      (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (b T : ℝ) (_hbt : b < T) (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ D →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (Mu Mf : ℝ),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d →
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d →
      AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |U y| ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, χ y.1 * θ y.2.val ≠ 0 → f y = 0) →
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t +
        (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        Cp * ((∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
          (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))) ∧
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t) +
        (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        Cp * ((∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
          (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
  obtain ⟨C, hC, hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_density_young_constant p
  refine ⟨4 * C + 2 * p.val, add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) hC) (mul_pos (by norm_num) p.pos), ?_⟩
  intro n hn D ho hb hp b T hbt χ θ hχ hcχ hsχ hχ01 hθ hcθ hsθ hθ01
    u z d U f Mu Mf hu heq hU hshare hbound _hf _hfbound hsource
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime hbt⟩
  have hχ0 := fun x => (hχ01 x).1
  have hχ1 := fun x => (hχ01 x).2
  have hθ0 := fun t => (hθ01 t).1
  have hθ1 := fun t => (hθ01 t).2
  obtain ⟨a, ha, hG, hS, hQ, hR, hW, habs, hbalance⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_localized_energy_balance hp hbt hχ hcχ hsχ hχ0 hχ1 hθ hcθ hsθ hθ0 hθ1
      Mu hu heq hU hshare hbound hsource
  let S : ℝ := ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let Q : ℝ := ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  have hS0 : 0 ≤ S := integral_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity_nonneg χ θ hθ0 U)
  have hQ0 : 0 ≤ Q := integral_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity_nonneg χ θ hχ0 hθ0 U)
  have hslice (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t +
        (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤
          2 * C * S + p.val * Q := by
    let ν := PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t
    have hν : ν ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le _ _
    have hGS := hG.mono_measure hν
    have hSS := hS.mono_measure hν
    have hRS := hR.mono_measure hν
    have hWslice : Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) :=
      hW.integrableOn
    have htime : (∫ τ, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤
        (p.val / 2) * Q := by
      calc
        _ ≤ ∫ τ, |PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u τ| ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t :=
          integral_mono_ae hWslice hWslice.abs (Eventually.of_forall fun τ => le_abs_self (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalWork p χ θ u τ))
        _ = (p.val / 2) *
            ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t := by
          rw [PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated hb _ _ hQ, ← integral_const_mul]
          exact integral_congr_ae (habs.filter_mono (ae_mono Measure.restrict_le_self))
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integral_cylinderSlice_le _ _ hQ (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity_nonneg χ θ hχ0 hθ0 U))
          (div_nonneg p.pos.le (by norm_num))
    have herror : -(∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y ∂ν) ≤
        (1 / 2 : ℝ) * (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) + C * S := by
      have hm : (∫ y, |PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y| ∂ν) ≤
          (1 / 2 : ℝ) * (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) +
            C * (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν) := by
        calc
          _ ≤ ∫ y, (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y +
              C * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν :=
            integral_mono_ae hRS.abs ((hGS.const_mul _).add (hSS.const_mul _))
              (Eventually.of_forall (hY n b T χ θ hχ0 hθ0 U a))
          _ = _ := by rw [integral_add (hGS.const_mul _) (hSS.const_mul _),
            integral_const_mul, integral_const_mul]
      calc
        _ ≤ |∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y ∂ν| := neg_le_abs _
        _ ≤ ∫ y, |PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y| ∂ν := abs_integral_le_integral_abs
        _ ≤ (1 / 2 : ℝ) * (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) +
            C * (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν) := hm
        _ ≤ _ := add_le_add_right
          (mul_le_mul_of_nonneg_left
            (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.integral_cylinderSlice_le _ _ hS (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity_nonneg χ θ hθ0 U)) hC) _
    have hbal := hbalance t
    change (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t +
      (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) +
      (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y ∂ν) = _ at hbal
    change PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t +
      (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) ≤ _
    linarith only [hbal, htime, herror]
  have hE (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t ≤ 2 * C * S + p.val * Q := by
    have h0 : 0 ≤ ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y
        ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t :=
      integral_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity_nonneg χ θ hχ0 hθ0
        (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n))
    linarith only [hslice t, h0]
  have hfull : (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      2 * C * S + p.val * Q := by
    have ht := hslice (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
    rw [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_full hbt] at ht
    have h0 := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy_nonneg (p := p) χ θ hχ0 hθ0 u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
    linarith only [ht, h0]
  have hboth (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t +
      (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        (4 * C + 2 * p.val) * (S + Q) :=
    PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpoint_and_full_energy_le hS0 hQ0 p.pos.le hC (hE t) hfull
  exact ⟨a, ha, hboth, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.iSup_add_le_of_forall _ _ _ hboth⟩

end Wiener.LocalEnergy.Caccioppoli

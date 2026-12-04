/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Forcing
public import PParabolic.Regularity.Caccioppoli.Physical
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Exact physical expansion of the genuine localized spatial test. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
  {hb : Bornology.IsBounded D} {hn : 2 ≤ n} {b T : ℝ}

/-- Assuming the full energy witness `hu`, representative identities `hU` and
`ha`, gradient identity `hgrad`, and integrability assumptions `hiP` and `hiR`,
the physical flux pairing equals the sum of the gradient and error densities
almost everywhere in time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_physical_flux_expansion
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t)
    (ha : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd)
    (hgrad : ∀ t, (G t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      (χ x ^ p.val) • (z t).val.snd x +
        ((z t).val.fst x * p.val * χ x ^ (p.val - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x)
    (hiP : Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hiR : Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      θ t.val ^ p.val *
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((G t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
          (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  filter_upwards [hU, ha, hu.2.2.1, hiP.prod_left_ae, hiR.prod_left_ae]
    with t hUt hat hzt hPt hRt
  rw [← integral_add hPt hRt, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hUt, hat, hzt, hgrad t] with x hUx hax hzx hGx
  have hval : (z t).val.fst x = U (x,t) := hzx.trans hUx.symm
  have hself : inner ℝ (PParabolic.Equation.pFlux p (a (x,t))) (a (x,t)) = ‖a (x,t)‖ ^ p.val := by
    rw [real_inner_comm]
    exact PParabolic.Equation.Internal.inner_self_pFlux p _
  rw [hGx, hval, ← hax, inner_add_right, inner_smul_right, inner_smul_right, hself]
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity]
  ring

end Wiener.LocalEnergy.Caccioppoli

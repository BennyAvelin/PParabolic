/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
public import PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
public import PParabolic.Regularity.Singular.Comparison.IntegralTransport
public import PParabolic.Equation.Weak.Trace.SpatialCoherence
public import PParabolic.Equation.Weak.ForcedEnergyEquation
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import Mathlib.MeasureTheory.Function.L2Space
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Comparison
end Wiener.LocalEnergy.Singular.Comparison


/-! Spatial restriction of the original energy equation. The dual derivative
acts on the literal zero extension of each inner Dirichlet test. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular.Comparison
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {U D : Set (PParabolic.Space n)}
  {hoU : IsOpen U} {hbU : Bornology.IsBounded U}
  {hoD : IsOpen D} {hbD : Bornology.IsBounded D} {b T : ℝ}

/-- Restriction of the actual V-star functional, through inner test zero extension. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual (hUD : U ⊆ D) :
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoU hbU :=
  (ContinuousLinearMap.compL ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU)
    (PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD) ℝ).flip (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD)

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual_apply (hUD : U ⊆ D)
    (d : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD d v = d (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) := rfl

/-- The L2 restriction and the actual test zero extension are adjoint. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hUD : U ⊆ D)
    (u : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    inner ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD u) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) =
      inner ℝ u ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp)) := by
  rw [L2.inner_def, L2.inner_def]
  have houter : (fun x => inner ℝ (u x)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp x)))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (fun x => inner ℝ (u x) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x))) := by
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae hUD hp v] with x hx
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_right]
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD houter]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD u] with x hx
  rw [hx]

/-- Physical p-flux pairings transport through inner test zero extension. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.flux_pairing_zeroExtension
    (hUD : U ⊆ D) (z : PParabolic.Sobolev p hoD) (v : PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x))
      ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =
    ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD z).val.snd x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  have houter : (fun x => inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x))
      ((PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v).gradientLp x))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      U.indicator (fun x => inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) (v.gradientLp x)) := by
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae hUD v] with x hx
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_right]
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD houter]
  apply integral_congr_ae
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hoD hoU hUD z] with x hx
  rw [hx]

/-- The original outer solution produces its full inner energy witness and
all-inner-test homogeneous equation. No restricted derivative is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrict_homogeneous_witness
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hUD : U ⊆ D)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hoD hbD hp (fun _ _ _ => 0) u z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoU hbU hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
  constructor
  · refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp'
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' h.1),
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD).comp_memLp' h.2.1, ?_, ?_⟩
    · filter_upwards [h.2.2.1] with t ht
      have hval := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t))
      apply hval.trans
      apply EventuallyEq.trans _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)).symm
      apply ae_mono (Measure.restrict_mono hUD le_rfl)
      rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      exact ((z t).toValueLp_ae hp).symm.trans (by rw [ht])
    · intro v φ hφ hc hs
      have he := h.2.2.2.1 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) φ hφ hc hs
      calc
        _ = (∫ t, inner ℝ (u.interior t)
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp)) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => congrArg (fun x : ℝ => x * deriv φ t.val)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hUD (u.interior t) v)
        _ = _ := he
  · filter_upwards [h.2.2.2.2] with t ht
    intro v
    have he := ht (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v)
    have hflux := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.flux_pairing_zeroExtension (hbD := hbD) hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) v
    rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] at hflux
    rw [hflux] at he
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual_apply, zero_mul, integral_zero] using he

end Wiener.LocalEnergy.Singular.Comparison

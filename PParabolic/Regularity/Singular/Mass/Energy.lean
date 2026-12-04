/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Testing
public import PParabolic.Regularity.Caccioppoli.PhysicalIntegrability
public import PParabolic.Regularity.Caccioppoli.Slices
public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.FullChain
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Spatial Caccioppoli on arbitrary closed energy intervals, including initial time. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution Caccioppoli

/-- The endpoint energy is retained at both ends. No temporal cutoff has to
vanish near the initial time, so zero annular initial energy can be used
without a time-cutoff error. This is an ordinary bounded homogeneous-energy
helper; it assumes neither an annular upper estimate nor a gradient estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_spatial_caccioppoli_constant (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (D : Set (PParabolic.Space n))
      (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (b T : ℝ) (_hbt : b < T) (χ : PParabolic.Space n → ℝ)
      (_hχ : ContDiff ℝ ∞ χ) (_hcχ : HasCompactSupport χ)
      (_hsχ : tsupport χ ⊆ D) (_hχ0 : ∀ x, 0 ≤ χ x) (_hχ1 : ∀ x, χ x ≤ 1)
      (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (Mu : ℝ),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d →
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d →
      AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |U y| ≤ Mu) →
      ∃ a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
        Integrable (fun y => ‖a y‖ ^ p.val * χ y.1 ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        Integrable (fun y => |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
          (∫ x, (u t x)^2 * χ x ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) +
            (∫ y, ‖a y‖ ^ p.val * χ y.1 ^ p.val ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) ≤
          (∫ x, (u s x)^2 * χ x ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) +
            Cp * ∫ y, |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val
              ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t := by
  obtain ⟨C,hC,hYoung⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_density_young_constant p
  refine ⟨2*C+1, by linarith only [hC], ?_⟩
  intro n hn D ho hb hp b T hbt χ hχ hcχ hsχ hχ0 hχ1 u z d U Mu
    hu heq hU hshare hbound
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨θ,hθ,hcθ,_hsθ,hθ01,hθ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (K := Icc b T) (U := (univ : Set ℝ)) isCompact_Icc isOpen_univ (subset_univ _)
  have hθval (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : θ τ.val = 1 :=
    hθ1.self_of_nhdsSet τ.val ⟨τ.property.1.le,τ.property.2.le⟩
  have hUp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp hu hU hshare
  obtain ⟨a,ha⟩ := PParabolic.FunctionSpaces.Internal.Replacement.exists_full_joint_gradient hb z hu.1
  obtain ⟨hP,hS,_hQ,hR⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.physical_densities_integrable hb hχ hcχ hχ0 hχ1
    hθ hcθ (fun τ => (hθ01 τ).1) (fun τ => (hθ01 τ).2)
    hUp (Lp.memLp a) Mu hbound
  have hPeq : PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a =
      fun y => ‖a y‖ ^ p.val * χ y.1 ^ p.val := by
    funext y
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity,hθval y.2,Real.one_rpow,mul_one]
  have hSeq : PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U =
      fun y => |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1‖ ^ p.val := by
    funext y
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity,hθval y.2,Real.one_rpow,mul_one]
  let G := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffProfile (hn := hn) (hb := hb) (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) z
  have hG := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.fullEnergy_powerCutoffProfile (χ := χ) (hχ := hχ)
    (hcχ := hcχ) (hsχ := hsχ) (hχ0 := hχ0) (hχ1 := hχ1) hp hu
  have hchain := PParabolic.FunctionSpaces.Internal.LocalEnergy.fullEnergy_weighted_time_identity hp hbt hu χ hχ hcχ hsχ hχ0 hχ1
  have hphysical := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_physical_flux_expansion hp χ θ hu hshare ha hG.2.2 hP hR
  have hsum : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d τ (G τ) + (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    filter_upwards [heq,hphysical] with τ hτ hphys
    have he := hτ (G τ)
    simp only [zero_mul,integral_zero] at he
    simp only [hθval τ,Real.one_rpow,one_mul] at hphys
    linarith only [he,hphys]
  refine ⟨a,ha,hPeq ▸ hP,hSeq ▸ hS,?_⟩
  intro s t hst
  let ν := PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t
  have hν : ν ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le s t
  have htime : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := Measure.restrict_le_self
  have hPS := hP.mono_measure hν
  have hSS := hS.mono_measure hν
  have hRS := hR.mono_measure hν
  have hdS : Integrable (fun τ => d τ (G τ)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    hchain.1.mono_measure htime
  have hpS := hP.integral_prod_right.mono_measure htime
  have hrS := hR.integral_prod_right.mono_measure htime
  have hzero : (∫ τ, d τ (G τ) +
      (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = 0 :=
    integral_eq_zero_of_ae (hsum.filter_mono (ae_mono htime))
  have hsplit := integral_add (hdS.add hpS) hrS
  simp only [Pi.add_apply] at hsplit
  rw [hsplit,integral_add hdS hpS,
    ← PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated hb s t hP,
    ← PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated hb s t hR] at hzero
  have henergy := hchain.2 s t hst
  have herror : -(∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y ∂ν) ≤
      (1/2 : ℝ)*(∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) +
        C*(∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν) := by
    calc
      _ ≤ ∫ y, |PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.errorDensity p χ θ U a y| ∂ν :=
        (neg_le_abs _).trans abs_integral_le_integral_abs
      _ ≤ ∫ y, (1/2 : ℝ)*PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y +
          C*PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν :=
        integral_mono_ae hRS.abs ((hPS.const_mul _).add (hSS.const_mul _))
          (Eventually.of_forall (hYoung n b T χ θ hχ0 (fun τ => (hθ01 τ).1) U a))
      _ = _ := by rw [integral_add (hPS.const_mul _) (hSS.const_mul _),
        integral_const_mul,integral_const_mul]
  have hS0 : 0 ≤ ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν :=
    integral_nonneg (fun y => mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hθ01 _).1 _))
  have hWt : 2*PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (u t) =
      ∫ x, (u t x)^2*χ x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    dsimp only [PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff]
    have he : (fun x => χ x ^ p.val * (u t x)^2) =
        (fun x => (u t x)^2 * χ x ^ p.val) := funext (fun x => mul_comm _ _)
    rw [he]
    ring
  have hWs : 2*PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (u s) =
      ∫ x, (u s x)^2*χ x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    dsimp only [PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff]
    have he : (fun x => χ x ^ p.val * (u s x)^2) =
        (fun x => (u s x)^2 * χ x ^ p.val) := funext (fun x => mul_comm _ _)
    rw [he]
    ring
  rw [← hPeq,← hSeq]
  rw [← hWt,← hWs]
  change 2*PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (u t) +
    (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂ν) ≤
    2*PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) (u s) +
      (2*C+1)*(∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂ν)
  linarith only [hzero,henergy,herror,hS0]

end Wiener.LocalEnergy.Singular

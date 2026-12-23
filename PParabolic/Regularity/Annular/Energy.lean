/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Cutoffs
public import PParabolic.Regularity.Annular.Bounds
public import PParabolic.Regularity.Annular.EnergyLocalization
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Annular
end Wiener.LocalEnergy.Annular


/-! The annular gradient energy corollary from original full energy/equation data.
The preceding annular supremum is an explicit local input, not proved here. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Annular
open Evolution Caccioppoli

/-- The constant is fixed before the ambient domain, time interval, solution,
forcing, global bounds, and local height. No cutoff or gradient is an input. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.exists_annular_gradient_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (_hD : PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n ⊆ D) (b T : ℝ)
      (_hbtime : b < -67 / 16) (_hTtime : -25 / 16 < T)
      (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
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
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime → f y = 0) →
    ∀ (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime → |U y| ≤ M) →
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
      IntegrableOn (fun y => ‖a y‖ ^ p.val)
        {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T | y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime}
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∫ y in {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T |
          y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime},
        ‖a y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ C * (M ^ p.val + M ^ 2) := by
  obtain ⟨χ, θ, Kx, Kt, hKx, hKt, hχ, hcχ, hsχ, hχ01, hχplateau, hgrad,
    hθ, hcθ, hsθ, hθ01, hθplateau, hderiv⟩ := PParabolic.Regularity.Internal.LocalEnergy.Annular.exists_annular_cutoffs n
  obtain ⟨Cp, hCp, hestimate⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_localized_caccioppoli_constant p
  let B : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * (Kx ^ p.val + Kt) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (mul_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume_nonneg n)
      (add_nonneg (Real.rpow_nonneg hKx _) hKt)) zero_lt_one
  refine ⟨Cp * B, mul_pos hCp hB, ?_⟩
  intro D ho hb hD b T hbtime hTtime u z d U f Mu Mf hu heq hU hshare
    hbound hf hfbound hsource M hM hlocal
  have hbt : b < T := by linarith only [hbtime, hTtime]
  have hsχD : tsupport χ ⊆ D := hsχ.trans hD
  have hsθtime : tsupport θ ⊆ Ioo b T := by
    intro t ht
    have h := hsθ ht
    exact ⟨hbtime.trans h.1, h.2.trans (by linarith only [hTtime])⟩
  have hcutsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      χ y.1 * θ y.2.val ≠ 0 → f y = 0 := by
    filter_upwards [hsource] with y hy hne
    have hx : χ y.1 ≠ 0 := (mul_ne_zero_iff.mp hne).1
    have ht : θ y.2.val ≠ 0 := (mul_ne_zero_iff.mp hne).2
    exact hy (hsχ (subset_tsupport χ hx)) (hsθ (subset_tsupport θ ht))
  obtain ⟨a, ha, henergy, _hsup⟩ :=
    hestimate n hn D ho hb hp b T hbt χ θ hχ hcχ hsχD hχ01
      hθ hcθ hsθtime hθ01 u z d U f Mu Mf
      hu heq hU hshare hbound hf hfbound hcutsource
  have hUp : MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp hu hU hshare
  have hG := (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.physical_densities_integrable hb hχ hcχ
    (fun x => (hχ01 x).1) (fun x => (hχ01 x).2) hθ hcθ
    (fun t => (hθ01 t).1) (fun t => (hθ01 t).2)
    hUp (Lp.memLp a) Mu hbound).1
  obtain ⟨hi, hinner⟩ := PParabolic.Regularity.Internal.LocalEnergy.Annular.inner_gradient_integral_le p
    (fun x => (hχ01 x).1) (fun t => (hθ01 t).1) hχplateau hθplateau a hG
  have hlocal' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      y ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterCylinder n b T → |U y| ≤ M := by
    filter_upwards [hlocal] with y hy hcy
    exact hy hcy.1 hcy.2
  obtain ⟨_hiS, _hiQ, hS, hQ⟩ := PParabolic.Regularity.Internal.LocalEnergy.Annular.cutoff_rhs_bound p hχ hsχ
    (fun x => (hχ01 x).1) (fun x => (hχ01 x).2) hθ hsθ
    (fun t => (hθ01 t).1) (fun t => (hθ01 t).2)
    hKx hKt hM hgrad hderiv hU hlocal'
  have hMp : 0 ≤ M ^ p.val := Real.rpow_nonneg hM _
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hcross :
      M ^ p.val * Kx ^ p.val + M ^ 2 * Kt ≤
        (Kx ^ p.val + Kt) * (M ^ p.val + M ^ 2) := by
    nlinarith only [mul_nonneg hMp hKt,
      mul_nonneg hM2 (Real.rpow_nonneg hKx p.val)]
  have hRHS :
      (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
        (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        B * (M ^ p.val + M ^ 2) := by
    calc
      _ ≤ PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * (M ^ p.val * Kx ^ p.val) +
          PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * (M ^ 2 * Kt) := add_le_add hS hQ
      _ = PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * (M ^ p.val * Kx ^ p.val + M ^ 2 * Kt) :=
        (mul_add _ _ _).symm
      _ ≤ PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume n * ((Kx ^ p.val + Kt) * (M ^ p.val + M ^ 2)) :=
        mul_le_mul_of_nonneg_left hcross (PParabolic.Regularity.Internal.LocalEnergy.Annular.geometricVolume_nonneg n)
      _ ≤ B * (M ^ p.val + M ^ 2) := by
        dsimp only [B]
        nlinarith only [hMp, hM2]
  have hweighted : (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      Cp * ((∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
        (∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
    have he := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
    have hE := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy_nonneg (p := p) χ θ
      (fun x => (hχ01 x).1) (fun t => (hθ01 t).1) u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
    linarith only [he, hE]
  refine ⟨a, ha, hi, ?_⟩
  calc
    _ ≤ _ := hinner.trans hweighted
    _ ≤ Cp * (B * (M ^ p.val + M ^ 2)) :=
      mul_le_mul_of_nonneg_left hRHS hCp.le
    _ = (Cp * B) * (M ^ p.val + M ^ 2) := (mul_assoc _ _ _).symm

end Wiener.LocalEnergy.Annular

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Evolution.PositivePartTestAdapter
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl

/-! Ordered scalar sources give a compact smooth difference inequality for weak evolution equations. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

/-- Ordered scalar weak sources imply the literal compact-smooth difference
inequality used by the nonzero-boundary comparison route. -/
theorem _root_.PParabolic.Equation.Evolution.compact_smooth_difference_inequality_of_scalar_source_le
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ}
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (du dv : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (fu fv : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.Space n → ℝ)
    (hsourceU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => fu t x * η.scalarLp x)
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        du t η + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((u t).val.snd x)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, fu t x * η.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hsourceV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => fv t x * η.scalarLp x)
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        dv t η + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((v t).val.snd x)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, fv t x * η.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, fu t x ≤ fv t x) :
    PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality
      u v du dv (fun _ => 0) := by
  have hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ η.scalarLp x) →
        (du t - dv t) η +
          PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
            (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd -
              PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) η ≤ 0 := by
    filter_upwards [hsourceU, hsourceV, horder] with t hU hV hord
    intro η hη
    have hfluxU : Integrable (fun x => inner ℝ
        (PParabolic.Equation.pFlux p ((u t).val.snd x)) (η.gradientLp x))
        (PParabolic.FunctionSpaces.spatialMeasure D) :=
      PParabolic.Equation.Internal.integrable_pFlux_inner p
        (Lp.memLp (u t).val.snd) (Lp.memLp η.gradientLp)
    have hfluxV : Integrable (fun x => inner ℝ
        (PParabolic.Equation.pFlux p ((v t).val.snd x)) (η.gradientLp x))
        (PParabolic.FunctionSpaces.spatialMeasure D) :=
      PParabolic.Equation.Internal.integrable_pFlux_inner p
        (Lp.memLp (v t).val.snd) (Lp.memLp η.gradientLp)
    have hfluxPair :
        PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
            (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd -
              PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) η =
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
      have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          inner ℝ
              ((PParabolic.Equation.Internal.pFluxLp p (u t).val.snd -
                PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) x)
              (η.gradientLp x) =
            (inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x))
                (η.gradientLp x) - inner ℝ
              (PParabolic.Equation.pFlux p ((v t).val.snd x))
                (η.gradientLp x)) := by
        filter_upwards [Lp.coeFn_sub
            (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd)
            (PParabolic.Equation.Internal.pFluxLp p (v t).val.snd),
          PParabolic.Equation.Internal.coeFn_pFluxLp p (u t).val.snd,
          PParabolic.Equation.Internal.coeFn_pFluxLp p (v t).val.snd] with
            x hsub hu' hv'
        rw [hsub, Pi.sub_apply, hu', hv', inner_sub_left]
      calc
        _ = ∫ x, inner ℝ
            ((PParabolic.Equation.Internal.pFluxLp p (u t).val.snd -
              PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) x)
            (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by rfl
        _ = ∫ x, (inner ℝ
            (PParabolic.Equation.pFlux p ((u t).val.snd x))
              (η.gradientLp x) - inner ℝ
            (PParabolic.Equation.pFlux p ((v t).val.snd x))
              (η.gradientLp x)) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
              integral_congr_ae hpoint
        _ = _ := integral_sub hfluxU hfluxV
    have hsourceDiff :
        (du t - dv t) η +
          PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
            (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd -
              PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) η =
        ∫ x, (fu t x - fv t x) * η.scalarLp x
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [hfluxPair, sub_apply]
      have huEq := (hU η).2
      have hvEq := (hV η).2
      have hprodInt :
          (∫ x, (fu t x - fv t x) * η.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          (∫ x, fu t x * η.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          ∫ x, fv t x * η.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [← integral_sub (hU η).1 (hV η).1]
        apply integral_congr_ae
        filter_upwards with x
        ring
      rw [hprodInt]
      linarith
    have hnonpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (fu t x - fv t x) * η.scalarLp x ≤ 0 := by
      filter_upwards [hord, hη] with x hxord hxη
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxord) hxη
    rw [hsourceDiff]
    exact integral_nonpos_of_ae hnonpos
  exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.compactSmoothDifferenceInequality_of_dual_sign
      u v du dv hu hv hdu hdv hsign


end

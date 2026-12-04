/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Intrinsic amplitudes and coefficient identities for the local upper and
singular smoothing estimates. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Scaling

/-- Intrinsic height in the degenerate local upper estimate. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude (p R T : ℝ) : ℝ := (R^p/T)^(1/(p-2))

/-- Intrinsic height in singular local smoothing. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude (p R T : ℝ) : ℝ := (T/R^p)^(1/(2-p))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude_pos {p R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    0 < PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p R T :=
  Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hR _) hT) _

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude_pos {p R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    0 < PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T :=
  Real.rpow_pos_of_pos (div_pos hT (Real.rpow_pos_of_pos hR _)) _

private theorem degenerateAmplitude_pow {p R T : ℝ} (hp : 2 < p)
    (hR : 0 < R) (hT : 0 < T) :
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p R T)^(p-2) = R^p/T := by
  have hb := div_pos (Real.rpow_pos_of_pos hR p) hT
  dsimp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude]
  rw [← Real.rpow_mul hb.le, one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one]

private theorem singularAmplitude_pow {p R T : ℝ} (hp : p < 2)
    (hR : 0 < R) (hT : 0 < T) :
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T)^(p-2) = R^p/T := by
  have hb := div_pos hT (Real.rpow_pos_of_pos hR p)
  have hexp : 1/(2-p)*(p-2) = (-1 : ℝ) := by
    field_simp [(sub_pos.mpr hp).ne']
    ring
  dsimp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude]
  rw [← Real.rpow_mul hb.le, hexp, Real.rpow_neg_one, inv_div]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerate_scaling_balance {p R T : ℝ} (hp : 2 < p)
    (hR : 0 < R) (hT : 0 < T) :
    T*(PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p R T)^(p-2)/R^p = 1 := by
  rw [Wiener.LocalEnergy.Scaling.degenerateAmplitude_pow hp hR hT]
  field_simp [hT.ne', (Real.rpow_pos_of_pos hR p).ne']

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_scaling_balance {p R T : ℝ} (hp : p < 2)
    (hR : 0 < R) (hT : 0 < T) :
    T*(PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T)^(p-2)/R^p = 1 := by
  rw [Wiener.LocalEnergy.Scaling.singularAmplitude_pow hp hR hT]
  field_simp [hT.ne', (Real.rpow_pos_of_pos hR p).ne']

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerate_upper_coefficient {p R T : ℝ} (hp : 2 < p)
    (hR : 0 < R) (hT : 0 < T) :
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p R T)^(2-p) = T/R^p := by
  rw [show 2-p = -(p-2) by ring,
    Real.rpow_neg (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude_pos hR hT).le,
    Wiener.LocalEnergy.Scaling.degenerateAmplitude_pow hp hR hT, inv_div]

/-- The exact cancellation giving the singular time power and no radius power. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_mass_coefficient (n : ℕ) {p R T : ℝ} (hp : p < 2)
    (hlambda : 0 < p-(n:ℝ)*(2-p)) (hR : 0 < R) (hT : 0 < T) :
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T)^(1-p/(p-(n:ℝ)*(2-p))) *
      R^(-(n:ℝ)*p/(p-(n:ℝ)*(2-p))) =
        T^(-(n:ℝ)/(p-(n:ℝ)*(2-p))) := by
  have he : 1/(2-p)*(1-p/(p-(n:ℝ)*(2-p))) =
      -(n:ℝ)/(p-(n:ℝ)*(2-p)) := by
    apply mul_left_cancel₀ (sub_pos.mpr hp).ne'
    calc
      (2-p)*(1/(2-p)*(1-p/(p-(n:ℝ)*(2-p)))) =
          1-p/(p-(n:ℝ)*(2-p)) := by
        rw [← mul_assoc, mul_one_div_cancel (sub_pos.mpr hp).ne', one_mul]
      _ = ((p-(n:ℝ)*(2-p))-p)/(p-(n:ℝ)*(2-p)) := by
        rw [sub_div, div_self hlambda.ne']
      _ = (2-p)*(-(n:ℝ)/(p-(n:ℝ)*(2-p))) := by
        rw [← mul_div_assoc]
        congr 1
        ring
  have hcancel : p*(-(n:ℝ)/(p-(n:ℝ)*(2-p))) =
      -(n:ℝ)*p/(p-(n:ℝ)*(2-p)) := by ring
  dsimp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude]
  rw [← Real.rpow_mul (div_pos hT (Real.rpow_pos_of_pos hR p)).le,
    he, Real.div_rpow hT.le (Real.rpow_pos_of_pos hR p).le,
    ← Real.rpow_mul hR.le, hcancel]
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'

end Wiener.LocalEnergy.Scaling

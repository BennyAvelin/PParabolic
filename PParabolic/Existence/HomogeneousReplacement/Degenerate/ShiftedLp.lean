/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.ShiftedCoercivity
public import PParabolic.Existence.Rothe.Variational.EulerDual
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Existence.Rothe.Variational.EnergyCalculus
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! The literal integrated shifted energy and continuous dual flux on an arbitrary
Lp carrier. In applications the carrier is the normalized space-time cell. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Replacement

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

/-- The continuous linear pairing with the actual p-flux of an Lp field. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.fluxPairing (p : PParabolic.Exponent) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ) :=
  LinearMap.mkContinuous
    { toFun b := ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x) ∂μ
      map_add' b c := by
        rw [show (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) ((b + c) x) ∂μ) =
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x) + inner ℝ (PParabolic.Equation.pFlux p (a x)) (c x) ∂μ from
            integral_congr_ae ((Lp.coeFn_add b c).mono fun x hx => by
              dsimp only
              rw [hx, Pi.add_apply, inner_add_right])]
        exact integral_add (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp a) (Lp.memLp b))
          (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp a) (Lp.memLp c))
      map_smul' s b := by
        rw [show (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) ((s • b) x) ∂μ) =
          ∫ x, s * inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x) ∂μ from
            integral_congr_ae ((Lp.coeFn_smul s b).mono fun x hx => by
              dsimp only
              rw [hx, Pi.smul_apply, inner_smul_right])]
        exact integral_const_mul s _ }
    (‖a‖ ^ (p.val - 1))
    (fun b => by
      change ‖∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x) ∂μ‖ ≤ _
      simpa only [Real.norm_eq_abs] using PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p a b)

@[simp] theorem _root_.PParabolic.Existence.Internal.Replacement.fluxPairing_apply (p : PParabolic.Exponent) (a b : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Existence.Internal.Replacement.fluxPairing p a b = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (b x) ∂μ := rfl

/-- Literal normalized Bregman energy of two actual Lp fields. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.lpShiftedEnergy (p : PParabolic.Exponent)
    (a b : Lp (PParabolic.HilbertVec n) p.q μ) : ℝ :=
  ∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (b x) ∂μ

/-- Integral norm-power identity on arbitrary measured carriers. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp (p : PParabolic.Exponent) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    (∫ x, ‖a x‖ ^ p.val ∂μ) = ‖a‖ ^ p.val := by
  have h := PParabolic.Analysis.Internal.euclidean_lp_distance_rpow_eq_integral p (Lp.memLp a)
    (Lp.memLp (0 : Lp (PParabolic.HilbertVec n) p.q μ))
  simp only [Lp.toLp_coeFn, dist_zero_right] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q μ] with x hx
  simp only [hx, Pi.zero_apply, sub_zero]

/-- Norm formula supplies continuity while retaining the literal integral meaning. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_eq (p : PParabolic.Exponent) (a b : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a b = ‖a + b‖ ^ p.val / p.val - ‖a‖ ^ p.val / p.val -
      PParabolic.Existence.Internal.Replacement.fluxPairing p a b := by
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedEnergy, PParabolic.Equation.Internal.Replacement.integral_shiftedEnergy_eq p (Lp.memLp a) (Lp.memLp b)]
  have hsum : (∫ x, ‖a x + b x‖ ^ p.val / p.val ∂μ) = ‖a + b‖ ^ p.val / p.val := by
    rw [← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p (a + b), ← integral_div]
    exact integral_congr_ae ((Lp.coeFn_add a b).mono fun x hx => by dsimp only; rw [hx]; rfl)
  rw [hsum, integral_div, PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp, PParabolic.Existence.Internal.Replacement.fluxPairing_apply]

theorem _root_.PParabolic.Existence.Internal.Replacement.continuous_lpShiftedEnergy (p : PParabolic.Exponent) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    Continuous (PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a) := by
  change Continuous (fun b => PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a b)
  simp_rw [PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_eq]
  exact (((Real.continuous_rpow_const p.pos.le).comp
    (continuous_const.add continuous_id).norm).div_const p.val |>.sub
      continuous_const).sub (PParabolic.Existence.Internal.Replacement.fluxPairing p a).continuous

/-- Uniform coercivity for actual Lp classes, independent of the shift norm. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_coercive (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a b : Lp (PParabolic.HilbertVec n) p.q μ) :
    (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * ‖b‖ ^ p.val ≤ PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a b := by
  rw [← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p b, ← integral_const_mul]
  exact integral_mono
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp b)).const_mul _)
    (PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p (Lp.memLp a) (Lp.memLp b))
    (fun x => PParabolic.Equation.Internal.Replacement.shiftedEnergy_coercive p hp _ _)

/-- The actual shifted dual, with both nonlinear fluxes formed before averaging. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.lpShiftedFlux (p : PParabolic.Exponent)
    (a b : Lp (PParabolic.HilbertVec n) p.q μ) : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ) :=
  PParabolic.Existence.Internal.Replacement.fluxPairing p (a + b) - PParabolic.Existence.Internal.Replacement.fluxPairing p a

theorem _root_.PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply (p : PParabolic.Exponent) (a b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b c = ∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (b x)) (c x) ∂μ := by
  change (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((a + b) x)) (c x) ∂μ) -
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (c x) ∂μ) = _
  rw [← integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (a + b)) (Lp.memLp c))
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp a) (Lp.memLp c))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add a b] with x hx
  rw [hx, Pi.add_apply, PParabolic.Equation.Internal.Replacement.shiftedFlux, inner_sub_left]

/-- First variation along the actual Lp affine line. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.hasDerivAt_lpShiftedEnergy (p : PParabolic.Exponent)
    (a b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    HasDerivAt (fun s : ℝ => PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (b + s • c))
      (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b c) 0 := by
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply]
  have hd := PParabolic.Equation.Internal.Replacement.hasDerivAt_integral_shiftedEnergy p (Lp.memLp a) (Lp.memLp b) (Lp.memLp c)
  convert! hd using 1
  funext s
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add b (s • c), Lp.coeFn_smul s c] with x hx hy
  rw [hx, Pi.add_apply, hy, Pi.smul_apply]

/-- Strong midpoint convexity of the integrated energy, with no shift norm
in its positive coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_midpoint_coercive (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    ((PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * (1 / 2 : ℝ) ^ p.val) * ‖b - c‖ ^ p.val ≤
      (PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a b + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a c) / 2 -
        PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a ((1 / 2 : ℝ) • (b + c)) := by
  have hm : PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a ((1 / 2 : ℝ) • (b + c)) =
      ∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) ((1 / 2 : ℝ) • (b x + c x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (b + c), Lp.coeFn_add b c] with x hx hy
    rw [hx, Pi.smul_apply, hy, Pi.add_apply]
  rw [hm, PParabolic.Existence.Internal.Replacement.lpShiftedEnergy, PParabolic.Existence.Internal.Replacement.lpShiftedEnergy,
    PParabolic.Equation.Internal.Replacement.integral_shiftedEnergy_midpoint p (Lp.memLp a) (Lp.memLp b) (Lp.memLp c)]
  have hdiff : (∫ x, ‖b x - c x‖ ^ p.val ∂μ) = ‖b - c‖ ^ p.val := by
    rw [← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p (b - c)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub b c] with x hx
    rw [hx, Pi.sub_apply]
  rw [← hdiff, ← integral_const_mul]
  apply integral_mono
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ((Lp.memLp b).sub (Lp.memLp c))).const_mul _)
    (PParabolic.Analysis.Internal.integrable_euclidean_midpoint_defect p ((Lp.memLp a).add (Lp.memLp b))
      ((Lp.memLp a).add (Lp.memLp c)))
  intro x
  simpa only [add_sub_add_left_eq_sub, Pi.add_apply, Pi.sub_apply] using!
    PParabolic.Equation.Internal.Replacement.euclideanMidpointDefect_coercive p hp (a x + b x) (a x + c x)

/-- Coercivity of the genuine continuous dual on its own argument. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.lpShiftedFlux_coercive (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a b : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖b‖ ^ p.val ≤ PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b b := by
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply, ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p b, ← integral_const_mul]
  exact integral_mono
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp b)).const_mul _)
    (PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p (Lp.memLp a) (Lp.memLp b) (Lp.memLp b))
    (fun x => PParabolic.Equation.Internal.Replacement.shiftedFlux_coercive p hp _ _)

/-- Uniform monotonicity of the integrated continuous dual. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.lpShiftedFlux_uniform_monotonicity (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖b - c‖ ^ p.val ≤
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b (b - c) - PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a c (b - c) := by
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply, PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply,
    ← integral_sub
      (PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p (Lp.memLp a) (Lp.memLp b) (Lp.memLp (b - c)))
      (PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p (Lp.memLp a) (Lp.memLp c) (Lp.memLp (b - c))),
    ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p (b - c), ← integral_const_mul]
  apply integral_mono_ae
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp (b - c))).const_mul _)
    ((PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p (Lp.memLp a) (Lp.memLp b) (Lp.memLp (b - c))).sub
      (PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p (Lp.memLp a) (Lp.memLp c) (Lp.memLp (b - c))))
  filter_upwards [Lp.coeFn_sub b c] with x hx
  simp only [Pi.sub_apply] at hx ⊢
  rw [hx, ← inner_sub_left]
  exact PParabolic.Equation.Internal.Replacement.shiftedFlux_uniform_monotonicity p hp _ _ _

/-- The shifted dual is bounded on the full Lp test class. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.abs_lpShiftedFlux_apply_le (p : PParabolic.Exponent)
    (a b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    |PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b c| ≤ (‖a + b‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1)) * ‖c‖ := by
  change |PParabolic.Existence.Internal.Replacement.fluxPairing p (a + b) c - PParabolic.Existence.Internal.Replacement.fluxPairing p a c| ≤ _
  calc
    _ ≤ |PParabolic.Existence.Internal.Replacement.fluxPairing p (a + b) c| + |PParabolic.Existence.Internal.Replacement.fluxPairing p a c| := abs_sub _ _
    _ ≤ ‖a + b‖ ^ (p.val - 1) * ‖c‖ + ‖a‖ ^ (p.val - 1) * ‖c‖ :=
      add_le_add (PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p (a + b) c) (PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p a c)
    _ = _ := by ring

private theorem norm_lpShiftedFlux_le (p : PParabolic.Exponent) (a b : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b‖ ≤ ‖a + b‖ ^ (p.val - 1) + ‖a‖ ^ (p.val - 1) := by
  apply (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p a b).opNorm_le_bound
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  intro c
  simpa only [Real.norm_eq_abs] using PParabolic.Existence.Internal.Replacement.abs_lpShiftedFlux_apply_le p a b c

end Wiener.Replacement

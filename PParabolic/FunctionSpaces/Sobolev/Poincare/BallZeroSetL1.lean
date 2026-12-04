/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
namespace Wiener
end Wiener

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener
/-- The same C witnesses both source inequalities; no canonical choice of C. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_ball_mean_and_zero_set_poincare_l1 (n : ℕ) (_hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
        ∀ f : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R),
          (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x - PParabolic.FunctionSpaces.Internal.ballAverage x₀ R f.toFun|) ≤
            C * R * ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖PParabolic.HilbertVec.ofVec (f.grad x)‖) ∧
      (∀ (x₀ : PParabolic.Space n) (R : ℝ), 0 < R →
        ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
        ∀ (f : PParabolic.FunctionSpaces.Internal.W11Function (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)) (Z : Set (PParabolic.Space n)),
          MeasurableSet Z → Z ⊆ PParabolic.FunctionSpaces.Internal.poincareBall x₀ R →
          (volume Z).toReal ≥ ν * (volume (PParabolic.FunctionSpaces.Internal.poincareBall x₀ R)).toReal →
          (∀ᵐ x ∂volume.restrict Z, f x = 0) →
          (∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, |f x|) ≤
            (2 * C / ν) * R *
              ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall x₀ R, ‖PParabolic.HilbertVec.ofVec (f.grad x)‖) := by
  obtain ⟨C, hC, hMean⟩ := PParabolic.FunctionSpaces.Internal.exists_ball_mean_poincare_l1 n _hn
  refine ⟨C, hC, hMean, ?_⟩
  intro x₀ R hR ν hν hνone u Z hZm hZsub hZvol hzero
  let B := PParabolic.FunctionSpaces.Internal.poincareBall x₀ R
  let m := PParabolic.FunctionSpaces.Internal.ballAverage x₀ R u.toFun
  let O := ∫ x in B, |u x-m|
  let J := ∫ x in B, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖
  let b := (volume B).toReal
  let z := (volume Z).toReal
  have hui : IntegrableOn u.toFun B := memLp_one_iff_integrable.mp u.memLp
  have hOi : IntegrableOn (fun x => |u x-m|) B := PParabolic.FunctionSpaces.Internal.integrable_abs_sub_ballAverage x₀ R u
  have hconst : IntegrableOn (fun _ : PParabolic.Space n => |m|) B :=
    integrableOn_const (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R).ne
  have hZfinite : volume Z ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hZsub) (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x₀ R)).ne
  have hzeroInt : (∫ x in Z, |u x-m|) = z*|m| := by
    calc
      (∫ x in Z, |u x-m|) = ∫ _x in Z, |m| := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        simp only [hx, zero_sub, abs_neg]
      _ = z*|m| := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, z]
  have hrestrict : (∫ x in Z, |u x-m|) ≤ O :=
    setIntegral_mono_set hOi (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (Filter.Eventually.of_forall fun x hx => hZsub hx)
  have hmass : ν*b*|m| ≤ O := by
    have hv := mul_le_mul_of_nonneg_right hZvol (abs_nonneg m)
    rw [hzeroInt] at hrestrict
    change ν*b*|m| ≤ z*|m| at hv
    exact hv.trans hrestrict
  have hp (x : PParabolic.Space n) : |u x| ≤ |u x-m|+|m| := by
    simpa only [sub_add_cancel] using abs_add_le (u x-m) m
  have htri := integral_mono hui.abs (hOi.add hconst) hp
  change (∫ x in B, |u x|) ≤ ∫ x in B, |u x-m|+|m| at htri
  rw [integral_add (f := fun x => |u x-m|) (g := fun _ => |m|) hOi hconst,
    integral_const] at htri
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at htri
  have htri' : (∫ x in B, |u x|) ≤ O+b*|m| := htri
  have hmul := mul_le_mul_of_nonneg_left htri' hν.le
  have hO : 0 ≤ O := integral_nonneg (fun x => abs_nonneg _)
  have hνO : ν*O ≤ O := mul_le_of_le_one_left hO hνone
  have hm := hMean x₀ R hR u
  have hm2 := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2 from by norm_num)
  have heq : (2*C/ν)*R*J = (2*(C*R*J))/ν := by ring
  change (∫ x in B, |u x|) ≤ (2*C/ν)*R*J
  rw [heq]
  apply (le_div_iff₀ hν).mpr
  change 2*O ≤ 2*(C*R*J) at hm2
  linarith only [hmul, hmass, hνO, hm2]
end Wiener

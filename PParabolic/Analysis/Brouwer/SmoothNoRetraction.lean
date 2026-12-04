/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

public import PParabolic.Analysis.Brouwer.SphereJacobian
public import PParabolic.Analysis.Brouwer.VolumePolynomial
public import PParabolic.Analysis.Brouwer.SmallHomotopy
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

private theorem integral_det_eq_volume_of_image_unit_ball (n : ℕ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hd : DifferentiableOn ℝ F (ball 0 1))
    (hi : InjOn F (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (himage : F '' ball 0 1 = ball 0 1)
    (hpos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < (fderiv ℝ F x).det) :
    IntegrableOn (fun x => (fderiv ℝ F x).det) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (fderiv ℝ F x).det) =
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have hD : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      HasFDerivWithinAt F (fderiv ℝ F x) (ball 0 1) x := by
    intro x hx
    exact ((hd x hx).differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have heq : EqOn (fun x => |(fderiv ℝ F x).det| • (1 : ℝ))
      (fun x => (fderiv ℝ F x).det) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    simp only [smul_eq_mul, mul_one, abs_of_pos (hpos x hx)]
  have hI : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) (F '' ball 0 1) := by
    rw [himage]
    exact integrableOn_const measure_ball_lt_top.ne
  have hJ := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_ball.measurableSet hD hi (fun _ => (1 : ℝ))).mp hI
  refine ⟨(integrableOn_congr_fun heq isOpen_ball.measurableSet).mp hJ, ?_⟩
  have hc := integral_image_eq_integral_abs_det_fderiv_smul volume
    isOpen_ball.measurableSet hD hi (fun _ => (1 : ℝ))
  rw [himage, setIntegral_const] at hc
  calc
    _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, |(fderiv ℝ F x).det| • (1 : ℝ) :=
      setIntegral_congr_fun isOpen_ball.measurableSet (fun x hx => (heq hx).symm)
    _ = _ := by simpa only [smul_eq_mul, mul_one, Measure.real] using hc.symm

private theorem polynomial_eq_const_of_eval_on_interval (P : Polynomial ℝ) (c δ : ℝ)
    (hδ : 0 < δ) (hP : ∀ t : ℝ, |t| < δ → P.eval t = c) : P = Polynomial.C c := by
  apply P.eq_of_infinite_eval_eq (Polynomial.C c)
  apply (Set.Ioo_infinite (show -δ < δ by linarith only [hδ])).mono
  intro t ht
  simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
  exact hP t (abs_lt.mpr ht)

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.not_smooth_retraction (n : ℕ) (hn : 0 < n)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    (hr : ContDiffOn ℝ ∞ r U)
    (hs : Set.MapsTo r (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (sphere 0 1))
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) : False := by
  have hr1 : ContDiffOn ℝ 1 r U := hr.of_le (by norm_num)
  obtain ⟨P, hP⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_volume_polynomial n r U hU hBU hr1
  obtain ⟨δ, hδ, hsmall⟩ := PParabolic.Analysis.Internal.Analysis.Brouwer.exists_small_homotopy n r U hU hBU hr1 hfix
  let c := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hconst : P = Polynomial.C c := by
    apply Wiener.Analysis.Brouwer.polynomial_eq_const_of_eval_on_interval P c δ hδ
    intro t ht
    obtain ⟨hi, himage, hpos⟩ := hsmall t ht
    rw [hP t]
    exact (Wiener.Analysis.Brouwer.integral_det_eq_volume_of_image_unit_ball n _
      (((contDiffOn_id.const_smul (1 - t)).add (hr1.const_smul t)).differentiableOn
        one_ne_zero |>.mono (ball_subset_closedBall.trans hBU))
      (hi.mono ball_subset_closedBall) himage hpos).2
  have hzero : P.eval 1 = 0 := by
    rw [hP 1]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    have hd : DifferentiableOn ℝ r (ball 0 1) :=
      (hr1.differentiableOn one_ne_zero).mono (ball_subset_closedBall.trans hBU)
    have hz := PParabolic.Analysis.Internal.Analysis.Brouwer.det_fderiv_eq_zero_of_sphere_range n hn r hd
      (hs.mono_left ball_subset_closedBall)
    calc
      _ = ∫ _x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (0 : ℝ) :=
        setIntegral_congr_fun isOpen_ball.measurableSet hz
      _ = 0 := integral_zero _ _
  rw [hconst, Polynomial.eval_C] at hzero
  have hpositive : 0 < c := ENNReal.toReal_pos
    (ne_of_gt (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one))
    measure_ball_lt_top.ne
  exact (ne_of_gt hpositive) hzero

end Wiener.Analysis.Brouwer

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Singular.Bounded
public import PParabolic.Regularity.Upper.Singular.Mass
import PParabolic.Equation.Weak.Affine.AddConstant
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Singular
end Wiener.LocalEnergy.Upper.Singular


/-! The original-data bounded unit-cylinder initial-mass smoothing theorem. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Singular

/-- There is a constant such that every nonnegative bounded weak solution with
integrable initial data and the stated initial convergence satisfies the
unit-cylinder initial-mass smoothing estimate. The constant is chosen before
the solution and its height. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_initial_mass_smoothing_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 u g →
      0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, |u y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 0 ≤ u y) →
      Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0) →
      essSup u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1/2)) (1/2) 1) ≤
        C*((∫ x in PParabolic.euclideanBall 1, u0 x)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1) := by
  obtain ⟨Cm,hCm,hmass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_raw_unit_mass_constant n hn p hpLow hpHigh
  obtain ⟨Cb,hCb,hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_bounded_mass_smoothing_constant n hn p hpLow hpHigh
  let mu : Measure (PParabolic.Space n × ℝ) := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1
  let V : ℝ := mu.real univ
  let K : ℝ := Cm+V+1
  let q : ℝ := p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hK : 0 < K := by dsimp [K]; linarith only [hCm,hV]
  have hq : 0 < q := div_pos p.pos (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)
  refine ⟨Cb*K^q*2^q, mul_pos (mul_pos hCb (Real.rpow_pos_of_pos hK _))
    (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro u g M u0 h hM hb hnn hi ht
  have ha : 0 ≤ ∫ x in PParabolic.euclideanBall 1, u0 x := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.initial_mass_nonneg h hb hnn hi ht
  let a : ℝ := ∫ x in PParabolic.euclideanBall 1, u0 x
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y+1
  have hw : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 w g := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := h) 1)
  have hwrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1,
      1 ≤ w y ∧ w y ≤ M+1 := by
    filter_upwards [hb,hnn] with y hy hn0
    exact ⟨by dsimp [w]; linarith only [hn0],
      by dsimp [w]; linarith only [hy,le_abs_self (u y)]⟩
  have hsub : mu ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      (show PParabolic.euclideanBall (n := n) (3/4) ⊆ PParabolic.euclideanBall 1 from fun x hx =>
        lt_trans (show PParabolic.spatialLength x < (3/4:ℝ) from hx) (by norm_num))
      (Subset.refl (Ioo (0:ℝ) 1))
  let := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.ball_cylinder_finite n (3/4) 0 1
  have hui : Integrable u mu :=
    (MemLp.of_bound (h.value_aestronglyMeasurable.mono_measure hsub) M
      (ae_mono hsub hb) : MemLp u 1 mu).integrable le_rfl
  have hraw := hmass u g M u0 h hM hb hnn hi ht
  have hwmass : (∫ y, w y ∂mu) ≤ K*(1+a) := by
    rw [show (∫ y, w y ∂mu) = (∫ y, u y ∂mu)+V by
      dsimp only [w,V]
      rw [integral_add hui (integrable_const 1), integral_const, smul_eq_mul, mul_one]]
    change (∫ y, u y ∂mu) ≤ Cm*(1+a) at hraw
    have hva := mul_nonneg hV ha
    dsimp only [K]
    nlinarith only [hraw,hva,ha]
  have hposL : 0 ≤ K*(1+a) := mul_nonneg hK.le (by linarith only [ha])
  have hess := hbound w g (M+1) (K*(1+a)) hw hwrange hposL hwmass
  have hpow : (K*(1+a))^q ≤ K^q*2^q*(a^q+1) := by
    rw [Real.mul_rpow hK.le (by linarith only [ha] : 0 ≤ 1+a)]
    calc
      K^q*(1+a)^q ≤ K^q*(2^q*(a^q+1)) :=
        mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.one_add_rpow_le ha hq.le) (Real.rpow_nonneg hK.le _)
      _ = _ := by ring
  have htotal : essSup w (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (1/2)) ≤
      (Cb*K^q*2^q)*(a^q+1) :=
    hess.trans (by
      have hh := mul_le_mul_of_nonneg_left hpow hCb.le
      simpa only [mul_assoc] using hh)
  have hrange : ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (1/2), 1 ≤ w y ∧ w y ≤ M+1 := ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_le_source (n := n) (by norm_num : (1/2:ℝ) ≤ 1)) hwrange
  have hae := (PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_bounds_of_bounded
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_ne_zero (n := n) (by norm_num : (0:ℝ) < 1/2))
    (hrange.mono (fun _ hy => hy.1)) (hrange.mono (fun _ hy => hy.2))).2.2
  have hnnsmall : ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (1/2), 0 ≤ u y := ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_le_source (n := n) (by norm_num : (1/2:ℝ) ≤ 1)) hnn
  let : NeZero (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) (1/2)) :=
    ⟨PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.singularMeasure_ne_zero (by norm_num)⟩
  have hout : essSup u (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (1/2)) ≤ (Cb*K^q*2^q)*(a^q+1) := by
    apply essSup_le_of_ae_le _ _ (isCoboundedUnder_le_of_eventually_le _ hnnsmall)
    filter_upwards [hae] with y hy
    have huw : u y ≤ w y := by dsimp [w]; linarith
    exact huw.trans (hy.trans htotal)
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure, show (1:ℝ)-1/2=1/2 by norm_num] using hout

end Wiener.LocalEnergy.Upper.Singular

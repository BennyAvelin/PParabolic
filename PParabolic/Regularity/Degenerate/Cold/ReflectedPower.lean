/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reflected_power_extension (epsilon : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0) :
    ∃ (J N : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (N x) x) ∧ ContDiff ℝ 1 N ∧ Monotone N ∧
      ConvexOn ℝ univ J ∧ 0 ≤ A ∧ (∀ x, abs (deriv N x) ≤ A) ∧
      (∀ x, 0 < N x) ∧ ∀ x : ℝ, x ≤ 0 →
        J x = -((1-x)^(1+epsilon)/(1+epsilon)) ∧
        N x = (1-x)^epsilon ∧ deriv N x = -epsilon*(1-x)^(epsilon-1) := by
  let K : ℝ → ℝ := fun x => -epsilon*(1-min x 0)^(epsilon-1)
  have hbase (x : ℝ) : 0 < 1-min x 0 := by
    have hm := min_le_right x (0:ℝ)
    linarith
  have hK : Continuous K := continuous_const.mul
    ((continuous_const.sub (continuous_id.min continuous_const)).rpow_const
      (fun x => Or.inl (hbase x).ne'))
  have heps : 0 < -epsilon := by linarith
  have hK0 (x : ℝ) : 0 ≤ K x := by
    dsimp only [K]
    exact mul_nonneg heps.le (Real.rpow_nonneg (hbase x).le _)
  let N : ℝ → ℝ := fun x => 1+∫ t in (0:ℝ)..x, K t
  have hN (x : ℝ) : HasDerivAt N (K x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 0 x)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt).const_add _
  have hNd : deriv N = K := funext (fun x => (hN x).deriv)
  have hNc : ContDiff ℝ 1 N := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hN x).differentiableAt,hNd.symm ▸ hK⟩
  have hNm : Monotone N := monotone_of_hasDerivAt_nonneg hN hK0
  have hNeq (x : ℝ) (hx : x ≤ 0) : N x = (1-x)^epsilon := by
    have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun y : ℝ => (1-y)^epsilon) (K t) t := by
      rw [uIcc_of_ge hx] at ht
      have hb : 0 < 1-t := by linarith only [ht.2]
      have hd := ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).rpow_const
        (p := epsilon) (Or.inl hb.ne')
      simp only [Pi.sub_apply,id_eq] at hd
      dsimp only [K]
      rw [min_eq_left ht.2]
      convert! hd using 1
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hK.intervalIntegrable 0 x)
    dsimp only [N]
    rw [hi,sub_zero]
    norm_num
  let J : ℝ → ℝ := fun x => -(1/(1+epsilon))+∫ t in (0:ℝ)..x, N t
  have hJ (x : ℝ) : HasDerivAt J (N x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hNc.continuous.intervalIntegrable 0 x)
      hNc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hNc.continuous.continuousAt).const_add _
  have hJd : deriv J = N := funext (fun x => (hJ x).deriv)
  have hJc : ConvexOn ℝ univ J :=
    (hJd.symm ▸ hNm).convexOn_univ_of_deriv
      (fun x => (hJ x).differentiableAt)
  have hJeq (x : ℝ) (hx : x ≤ 0) :
      J x = -((1-x)^(1+epsilon)/(1+epsilon)) := by
    have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun y : ℝ => -((1-y)^(1+epsilon)/(1+epsilon))) (N t) t := by
      rw [uIcc_of_ge hx] at ht
      rw [hNeq t ht.2]
      have hb : 0 < 1-t := by linarith only [ht.2]
      have hd := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).rpow_const
        (p := 1+epsilon) (Or.inl hb.ne')).div_const (1+epsilon)
      simp only [Pi.sub_apply,id_eq] at hd
      convert! hd.neg using 1
      · rw [show 1+epsilon-1=epsilon by ring]
        field_simp [show 1+epsilon ≠ 0 from ne_of_gt (by linarith)]
        ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hNc.continuous.intervalIntegrable 0 x)
    dsimp only [J]
    rw [hi,sub_zero]
    rw [Real.one_rpow]
    ring
  have hA : 0 ≤ -epsilon := by linarith
  refine ⟨J,N,-epsilon,hJ,hNc,hNm,hJc,hA,?_,?_,?_⟩
  · intro x
    calc
      abs (deriv N x) = K x := by rw [hNd]; exact abs_of_nonneg (hK0 x)
      _ ≤ -epsilon := by
        dsimp only [K]
        have hone : 1 ≤ 1-min x 0 := by
          have hm := min_le_right x (0:ℝ)
          linarith
        calc
          -epsilon*(1-min x 0)^(epsilon-1) ≤ -epsilon*1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hone (by linarith)) heps.le
          _ = -epsilon := by ring
  · intro x
    rcases le_total x 0 with hx | hx
    · rw [hNeq x hx]
      exact Real.rpow_pos_of_pos (by linarith) _
    · have hzero : N 0 = 1 := by
        dsimp only [N]
        rw [intervalIntegral.integral_same,add_zero]
      exact (hzero.symm ▸ one_pos).trans_le (hNm hx)
  · intro x hx
    refine ⟨hJeq x hx,hNeq x hx,?_⟩
    rw [hNd]
    dsimp only [K]
    rw [min_eq_left hx]

end Wiener.LocalEnergy.Degenerate

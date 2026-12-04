/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerProductFields
import PParabolic.Obstacle.Shifted.EulerUniformFlux
import PParabolic.Obstacle.Shifted.EulerSourceNorms
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformFluxProductGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformFluxProductGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

private theorem eulerRpowSum (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

private theorem eulerGrowthConjugateBound (p : PParabolic.Exponent) (M x : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) :
    (M * (1 + x ^ (p.val - 1))) ^ p.conjugate ≤
      (M ^ p.conjugate * (2 : ℝ) ^ p.conjugate) * (1 + x ^ p.val) := by
  have hs : 0 ≤ x ^ (p.val - 1) := Real.rpow_nonneg hx _
  have hc : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have hsum := eulerRpowSum p.conjugate 1 (x ^ (p.val - 1)) hc (by norm_num) hs
  have hpower : (x ^ (p.val - 1)) ^ p.conjugate = x ^ p.val := by
    rw [← Real.rpow_mul hx]
    congr 1
    change (p.val - 1) * (p.val / (p.val - 1)) = p.val
    exact mul_div_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
  rw [Real.one_rpow, hpower] at hsum
  rw [Real.mul_rpow hM (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hM _)).trans_eq (by ring)


/-- Uniform product-flux integral bound with the constant fixed before the data. -/
private theorem eulerUniformSourceFluxProduct {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta : ℝ) (hA : 0 ≤ A) (hDelta : 0 ≤ Delta) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta → (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      J * ∫ t, (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨K, hK, hflux⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceFluxGrowth p center radius A Delta hA hDelta
  let J := K ^ p.conjugate * (2 : ℝ) ^ p.conjugate
  have hJ : 0 ≤ J := mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨J, hJ, ?_⟩
  intro d hc hr hdel ha N hN u
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)
  have hF : MemLp F p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxProduct_memLp d N hN u
  have hFi : Integrable (fun y => ‖F y‖ ^ p.conjugate) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      hF.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p.dual) p.dual.q_lt_top.ne
  have houter : Integrable (fun t => ∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hFi
    refine hFi.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hbar : Integrable (fun t => ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simpa only [PParabolic.Exponent.q_toReal] using (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarTime_memLp d N hN u).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hrhs : Integrable (fun t => J * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val))
      (PParabolic.FunctionSpaces.timeMeasure d.T) := ((integrable_const 1).add hbar).const_mul J
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      ‖d.aExtension (x,t)‖ ≤ A :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae ha)
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        J * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) := by
    filter_upwards [hsections, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t hat ht
    let v := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t
    have hb := hflux d hc hr hdel t ht hat v
    have hp := Real.rpow_le_rpow (norm_nonneg _) hb (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    have hp' := hp.trans (eulerGrowthConjugateBound p K ‖v‖ hK (norm_nonneg v))
    have hsection := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t ht v
    have heq : (∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ^ p.conjugate := by
      have hn := PParabolic.Analysis.Internal.lp_norm_rpow_integral p.dual (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v)
      rw [PParabolic.Exponent.dual_val] at hn
      rw [hn]
      apply integral_congr_ae
      filter_upwards [hsection] with x hx
      change ‖F (x,t)‖ ^ p.conjugate = ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v x‖ ^ p.conjugate
      rw [hx]
    rw [heq]
    exact hp'
  have hm := integral_mono_ae houter hrhs hpoint
  rw [integral_const_mul] at hm
  change (∫ y, ‖F y‖ ^ p.conjugate ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) ≤ _
  rw [integral_prod_symm _ hFi]
  exact hm

/-- The product-flux bound in the source finite-step energy form. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceFluxEnergyBound {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta : ℝ) (hA : 0 ≤ A) (hDelta : 0 ≤ Delta) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta → (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) := by
  have hp := Wiener.Resolutivity.Obstacle.eulerUniformSourceFluxProduct p center radius A Delta hA hDelta
  obtain ⟨J, hJ, hflux⟩ := hp
  refine ⟨J, hJ, ?_⟩
  intro d hc hr hdel ha N hN u
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hb : Integrable (fun t => ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simpa only [PParabolic.Exponent.q_toReal] using (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarTime_memLp d N hN u).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hconst : (∫ _t : ℝ, (1 : ℝ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) = d.T := by
    simp [PParabolic.FunctionSpaces.timeMeasure, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal d.T_pos.le]
  have heq : (∫ t, (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
    rw [integral_add (integrable_const 1) hb, hconst, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarEnergyIdentity]
  rw [← heq]
  exact hflux d hc hr hdel ha N hN u

end Wiener.Resolutivity.Obstacle
end

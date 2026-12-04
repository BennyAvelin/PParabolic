/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.Recurrence
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

/-! The threshold and backward lower bound on the literal source cylinder. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Degenerate

private theorem lower_bound_of_fraction_tendsto {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) {r μ M a : ℝ} (hr : 0 < r) (hM : 0 < M) (ha : a < 1)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hY : Tendsto (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a) atTop (𝓝 0)) :
    ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), μ+a*M ≤ u y := by
  let E := {y | y ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p ∧ u y < μ+a*M}
  let Y := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a
  let T := (2:ℝ)^n*r^((n:ℝ)+p.val)
  have hsub (j : ℕ) : E ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j := by
    have hrad0 : (3/4:ℝ) < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
      have h := pow_pos (by norm_num : (0:ℝ)<1/2) (j+2)
      linarith only [h]
    have hrad : 3*r/4 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
      have h := mul_lt_mul_of_pos_left hrad0 hr
      linarith only [h]
    have hpow : Real.rpow (3*r/4) p.val < Real.rpow (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p.val :=
      Real.rpow_lt_rpow (by positivity) hrad p.pos
    have hlev : μ+a*M ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel μ M a j := by
      dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLevel]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) hM.le) (by positivity))
    intro y hy
    exact ⟨⟨fun i => (hy.1.1 i).trans hrad,
      (sub_lt_sub_left hpow t₀).trans hy.1.2.1,hy.1.2.2⟩,hy.2.trans_le hlev⟩
  have hAtop (j : ℕ) : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j) ≠ ⊤ := by
    have hR : 0 < r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
      mul_pos hr (lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1)
    apply ne_top_of_le_ne_top _ (measure_mono (show
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j from fun _ hy => hy.1))
    change volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j) p) ≠ ⊤
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ hR.le]
    exact ENNReal.ofReal_ne_top
  have hEtop : volume E ≠ ⊤ := ne_top_of_le_ne_top (hAtop 0) (measure_mono (hsub 0))
  have hYpos (j : ℕ) : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hAY (j : ℕ) :
      (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal ≤ Y j*T := by
    have hV := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr j
    change _ ≤ (_/(volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal)*T
    calc
      _ = ((volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a j)).toReal /
          (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal) *
            (volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p j)).toReal :=
        (div_mul_cancel₀ _ hV.1.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hV.2.2 (hYpos j)
  have hbound (j : ℕ) : (volume E).toReal ≤ Y j*T :=
    (ENNReal.toReal_mono (hAtop j) (measure_mono (hsub j))).trans (hAY j)
  have hlim : Tendsto (fun j => Y j*T) atTop (𝓝 0) := by
    simpa only [zero_mul] using hY.mul_const T
  have hzero : (volume E).toReal = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound) ENNReal.toReal_nonneg
  have hEzero : volume E = 0 := by
    have h := ENNReal.ofReal_toReal hEtop
    rw [hzero,ENNReal.ofReal_zero] at h
    exact h.symm
  have hmeas : MeasurableSet (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube_open_compact x₀ (by positivity : 0 < 3*r/4)).1.measurableSet.prod measurableSet_Ioo
  rw [ae_iff,Measure.restrict_apply' hmeas]
  have heq : {y | ¬ μ+a*M ≤ u y} ∩ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p = E := by
    ext y
    simp only [E,mem_inter_iff,mem_ofPred_eq,not_le]
    exact and_comm
  rw [heq]
  exact hEzero

/-- A positive, strictly subunit threshold fixed before the original domain,
center, radius, lower level, and supersolution yields the backward bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_backward (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ : ℝ), 0 < r →
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardLowSet x₀ t₀ r p u μ M a 0) ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), μ+a*M ≤ u y := by
  obtain ⟨B,hB,hdata⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_measureToPoint_nonlinear_recurrence n hn p
  obtain ⟨Csrc,hCsrc,hrec⟩ := hdata a M ha ha1 hM
  let C := Csrc+1
  let N := (n:ℝ)+2
  let ν := C^(-N)*B^(-N^2)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hC : 1 < C := by dsimp only [C]; linarith only [hCsrc]
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hν : 0 < ν := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hC) _)
    (Real.rpow_pos_of_pos hB0 _)
  have hν1 : ν < 1 := by
    have h1 := Real.rpow_lt_one_of_one_lt_of_neg hC (neg_neg_of_pos hN)
    have h2 := Real.rpow_lt_one_of_one_lt_of_neg hB (neg_neg_of_pos (sq_pos_of_pos hN))
    calc
      ν < 1*B^(-N^2) := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hB0 _)
      _ < 1 := by simpa only [one_mul] using h2
  refine ⟨ν,hν,hν1,?_⟩
  intro U hU x₀ t₀ r μ hr hQ u G hu hfloor hsmall
  let Y := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardFraction x₀ t₀ r p u μ M a
  have hY (j : ℕ) : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hrec' (j : ℕ) : Y (j+1) ≤ C*B^j*(Y j)^(1+1/N) := by
    have h := hrec U hU x₀ t₀ r μ hr hQ u G hu hfloor j
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hB0.le j))
      (Real.rpow_nonneg (hY j) _))
  have hV0 := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr 0).1
  have hVtop : volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardNestedCylinder x₀ t₀ r p 0) ≠ ⊤ := by
    change volume (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ t₀ (r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius 0) p) ≠ ⊤
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder_volume p x₀ t₀ (mul_nonneg hr.le
      (le_trans (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds 0).1))]
    exact ENNReal.ofReal_ne_top
  have hsmallY : Y 0 ≤ ν := by
    apply (div_le_iff₀ hV0).2
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVtop) hsmall
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hν.le] using h
  have hlim := (PParabolic.Regularity.Internal.nonlinear_iteration_threshold N C B hN (zero_lt_one.trans hC) hB
    Y hY hrec' hsmallY).2
  exact Wiener.LocalEnergy.Degenerate.lower_bound_of_fraction_tendsto p x₀ t₀ hr hM ha1 u hlim

end Wiener.LocalEnergy.Degenerate

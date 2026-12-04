/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The affine time derivative identity retains both endpoint terms required by
the evolution boundary formula. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Boundary integration by parts for the actual finite Euler affine paths.
Unlike compact interior tests, these tests retain the arbitrary initial H datum. -/

public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Wiener.Evolution
variable {b T : ℝ} {K : ℕ}

private theorem boundary_sum_node_differences (a : Fin (K + 1) → ℝ) :
    (∑ k : Fin K, (a k.succ - a k.castSucc)) = a (Fin.last K) - a 0 := by
  have h₁ := Fin.sum_univ_succ a
  have h₂ := Fin.sum_univ_castSucc a
  rw [Finset.sum_sub_distrib]
  linarith only [h₁, h₂]

private theorem boundary_integrable_step_mul_continuous (hbt : b < T) (hK : 0 < K)
    (d : Fin K → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK d).mul_bdd
    (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- The full boundary integration-by-parts identity for arbitrary real affine knots. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv_boundary (hbt : b < T) (hK : 0 < K)
    (u : Fin (K + 1) → ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      u (Fin.last K) * φ T - u 0 * φ b -
      (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * (u k.succ - u k.castSucc)) t * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let d : Fin K → ℝ := fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ * (u k.succ - u k.castSucc)
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdiffφ (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
    (hφ.differentiable (by simp) x).hasDerivAt
  have hleft : Integrable
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).mul (hdφ.comp continuous_subtype_val))
  have hright := Wiener.Evolution.boundary_integrable_step_mul_continuous hbt hK d φ hφ.continuous
  have hcell (k : Fin K) :
      (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
      u k.succ * φ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val -
        u k.castSucc * φ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val -
      (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) := by
    let a := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val
    let c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val
    let L : ℝ → ℝ := fun x => u k.castSucc +
      ((x - a) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) * (u k.succ - u k.castSucc)
    have hL (x : ℝ) : HasDerivAt L (d k) x := by
      simpa only [L, d, one_div, id_eq] using!
        ((((hasDerivAt_id x).sub_const a).div_const (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)).mul_const
          (u k.succ - u k.castSucc)).const_add (u k.castSucc)
    have hc : a ≤ c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k).le
    have hLa : L a = u k.castSucc := by simp only [L, sub_self, zero_div, zero_mul, add_zero]
    have hLc : L c = u k.succ := by
      change u k.castSucc + ((PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val -
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K *
        (u k.succ - u k.castSucc) = u k.succ
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub, div_self (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne']
      ring
    have hleftcell :
        (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
        ∫ x in a..c, L x * deriv φ x := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _ hc]
      apply setIntegral_congr_fun (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
      intro t ht
      dsimp only
      rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_left_add hbt hK u k (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ht.1.le ht.2]
      rfl
    have hrightcell :
        (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d t * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) =
        ∫ x in a..c, d k * φ x := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp _ _ hc]
      apply setIntegral_congr_fun (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)
      intro t ht
      dsimp only
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hK d k t ht]
    rw [hleftcell, hrightcell]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hL x) (fun x _ => hdiffφ x)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => d k) volume a c)
      (hdφ.intervalIntegrable a c)
    rw [hLa, hLc] at hparts
    exact hparts
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hleft,
    PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hright]
  simp_rw [hcell]
  rw [Finset.sum_sub_distrib, Wiener.Evolution.boundary_sum_node_differences
    (fun j => u j * φ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK j).val)]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val]


/-- The original canonical dual derivative retains both H boundary terms.
In particular the initial knot belongs only to H, with no V restriction. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_affinePath_mul_deriv_boundary
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hbt : b < T) (hK : 0 < K) (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u) t)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ (u (Fin.last K)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * φ T -
      inner ℝ (u 0) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * φ b -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK u t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  simp_rw [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Internal.Evolution.inner_affinePath, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative_apply]
  exact PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv_boundary hbt hK
    (fun k => inner ℝ (u k) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)) φ hφ

end Wiener.Evolution

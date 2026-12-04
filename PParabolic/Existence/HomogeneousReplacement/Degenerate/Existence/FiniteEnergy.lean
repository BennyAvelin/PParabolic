/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Existence.AveragePairing
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Construction
end Wiener.Replacement.Construction


/-! Exact finite derivative work and the unaveraged shifted-flux energy. -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Replacement.Construction
open Evolution Evolution.StrongTimeAveraging Compactness

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem average_step_profile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (w : Fin K → E) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w := by
  funext t
  change (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ •
    (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ)) = _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile_cell, smul_smul,
    inv_mul_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne', one_smul]
  rfl

private theorem average_jointGradient (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p hb hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w) = PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  apply Lp.ext
  have hg := (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w).coeFn_toLp
  have h := (PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w)).trans
    (PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr hbt hK hg)
  refine h.trans ?_
  have he : PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hK (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w) =
      PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w := by
    funext xt
    exact congrFun (average_step_profile hbt hK (fun k => (w k).gradientLp xt.1)) xt.2
  rw [he]
  exact hg.symm

/-- Exact derivative work, including the nonnegative jump contribution. -/
private theorem integral_affine_derivative_step
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w (Fin.last K)‖ ^ 2 +
        (1/2 : ℝ) * ∑ k : Fin K,
          ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc‖ ^ 2 := by
  classical
  have he : (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T
        (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) k (w k)) := rfl
  rw [he, PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile]
  simp only [smul_eq_mul, PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply, ← PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_succ hp w,
    ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).ne', one_mul]
  have hk (k : Fin K) :
      inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc)
        (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ) =
      (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ‖ ^ 2 -
        (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc‖ ^ 2 +
        (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hs := norm_sub_sq_real (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc)
    rw [real_inner_comm] at hs
    linarith only [hs]
  simp_rw [hk]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs := Fin.sum_univ_succ (fun k => ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k‖ ^ 2)
  have hl := Fin.sum_univ_castSucc (fun k => ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k‖ ^ 2)
  rw [PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_zero, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), zero_add] at hs
  linarith only [hs, hl]

/-- Finite all-V density equations imply the literal finite product energy
inequality for this same zero-initial chain. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Construction.finite_product_energy_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      S v (x, t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) t v +
        (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK F (x, t))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w (Fin.last K)‖ ^ 2 +
      (∫ xt, inner ℝ (F xt) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      ∫ xt, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK r xt * S (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w) xt
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨G, hG, hGstep⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_gradient_map
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  let d := PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp (hn := hn) (ho := ho) (hb := hb)
    hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w)
  have hd : (fun t => d t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb hp hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) p.dual.q).coeFn_toLp
  have heq' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK F (x, t))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hd, heq] with t ht he
    rw [ht]
    exact he
  obtain ⟨_, _, _, hi⟩ := PParabolic.Existence.Internal.Replacement.Compactness.integrated_linear_equation hp d
    (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK F) (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK r)
    G hG S hS heq' (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w)
  have hder : (∫ t, d t (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w (Fin.last K)‖ ^ 2 +
        (1/2 : ℝ) * ∑ k : Fin K,
          ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc‖ ^ 2 := by
    rw [← Wiener.Replacement.Construction.integral_affine_derivative_step hp hbt hK w]
    apply integral_congr_ae
    filter_upwards [hd, (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w p.q).coeFn_toLp] with t ht hv
    change PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w t = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t at hv
    rw [ht, hv]
  rw [hder, hGstep] at hi
  have hpair := PParabolic.Existence.Internal.Replacement.FluxAverage.pairing_averageLp p hbt hK F (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w)
  change PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK F) (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w) =
    PParabolic.Analysis.Internal.fluxLpPairing p F (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p hb hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt hK w)) at hpair
  rw [Wiener.Replacement.Construction.average_jointGradient, PParabolic.Analysis.Internal.fluxLpPairing_apply, PParabolic.Analysis.Internal.fluxLpPairing_apply] at hpair
  rw [hpair] at hi
  have hj : 0 ≤ ∑ k : Fin K,
      ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w k.castSucc‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hi, hj]

end Wiener.Replacement.Construction

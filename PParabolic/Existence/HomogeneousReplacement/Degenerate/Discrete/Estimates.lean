/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Forcing
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.FiniteBounds
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.GivenFiniteChain
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftCellEnergy
public import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Original-data finite-chain estimates, in the actual common H and V carriers. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Replacement

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
  {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  {b T M : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
  {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
  (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
  (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)

/-- The private old-module coefficient bridge is reproved here without changing
that stable module. Both sides retain the actual nonlinear shift. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenCellEuler_coefficients
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q : PParabolic.FunctionSpaces.ValueLp D) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z) :
    ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (t.val - s.val)⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q)
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) +
      PParabolic.Existence.Internal.Replacement.lpShiftedFlux p ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a)
        (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) z)
        (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) v) =
      -inner ℝ (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) := by
  intro v
  have hflux : PParabolic.Existence.Internal.Replacement.lpShiftedFlux p ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a)
      (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) z)
      (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) v) =
      ∫ xt, inner ℝ (PParabolic.Equation.pFlux p (a xt + z.gradientLp xt.1) - PParabolic.Equation.pFlux p (a xt))
        (v.gradientLp xt.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) := by
    change PParabolic.Existence.Internal.Replacement.cellFlux _ hn p ho hb _ z v = _
    rw [PParabolic.Existence.Internal.Replacement.cellFlux_apply]
    apply integral_congr_ae
    filter_upwards [(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).coeFn_toLp] with xt hxt
    rw [hxt]
  have hload : inner ℝ (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) =
        ∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [PParabolic.Existence.Internal.Replacement.cellForcingLp_ae hb hf hbound s t hst] with x hx
    rw [hx, Real.inner_apply, mul_comm]
  rw [hflux, hload]
  exact hz v

include ha in
/-- Actual finite-array budgets. Auxiliary scalar constants are supplied by
p-only elementary inequalities; the original-data theorem below chooses them. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenFiniteEuler_budgets (C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hY : ∀ M r : ℝ, 0 ≤ M → 0 ≤ r →
      M * r ≤ (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * r ^ p.val + C * M ^ p.conjugate)
    (hP : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      ((x + y) ^ (p.val - 1) + x ^ (p.val - 1) + z) ^ p.conjugate ≤
        E * (x ^ p.val + y ^ p.val + z ^ p.conjugate))
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val),
      PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
        (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu0 : u 0 = 0)
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
    (heq : ∀ k, PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k) (a := a) (f := f) (u k.castSucc) (w k)) :
    (∀ j, ‖u j‖ ^ 2 ≤ 2 * C * ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2) ≤
      2 * C * ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K, ‖w k‖ ^ p.val) ≤
      (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) *
        ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) b T u k‖ ^
        p.conjugate) ≤ E *
      ((∫ xt, ‖a xt‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
        (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) *
          (∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  classical
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb)
    (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  let s := fun k : Fin K => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
  let t := fun k : Fin K => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
  let st := fun k : Fin K => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k
  let G := fun k : Fin K => PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure (s k) (t k) (st k))
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let A := fun k : Fin K => (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha (s k) (t k) (st k)).toLp a
  let L := fun k : Fin K => PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound (s k) (t k) (st k)
  have hcoef (k : Fin K) : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹ * inner ℝ (Q (w k) - u k.castSucc) (Q v) +
        PParabolic.Existence.Internal.Replacement.lpShiftedFlux p (A k) (G k (w k)) (G k v) = -inner ℝ (L k) (Q v) := by
    simpa only [s, t, h, Q, A, G, L, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] using
      PParabolic.Existence.Internal.Replacement.givenCellEuler_coefficients hn p hp ho hb ha hf hbound (s k) (t k) (st k)
        (u k.castSucc) (w k) (heq k)
  have hstep (k : Fin K) := PParabolic.Existence.Internal.Replacement.averagedEuler_energy_of_young p hp C hY
    (G k) Q hh (u k.castSucc) (L k) (A k) (w k) (hcoef k)
  have hstep' (k : Fin K) :
      (1 / 2 : ℝ) * ‖u k.succ‖ ^ 2 + (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2 +
        (h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * ‖w k‖ ^ p.val ≤
      (1 / 2 : ℝ) * ‖u k.castSucc‖ ^ 2 + C * h * ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate := by
    simpa only [huw, Q, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using hstep k
  have hprefix := PParabolic.Existence.Internal.Replacement.finite_energy_prefix (fun j => (1 / 2 : ℝ) * ‖u j‖ ^ 2)
    (fun k => (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2)
    (fun k => (h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * ‖w k‖ ^ p.val)
    (fun k => C * h * ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate) hstep'
  have hload : h * (∑ k : Fin K, ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate) ≤
      ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    PParabolic.Existence.Internal.Replacement.sum_givenForcing_load_rpow_le hn p hp ho hb hf hbound F hF hbt hK
  have hloads (j : Fin (K + 1)) :
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, C * h * ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate) ≤
        C * ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    calc
      _ ≤ ∑ k : Fin K, C * h * ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by positivity)
      _ = C * (h * ∑ k : Fin K, ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate) := by
        rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hload hC
  have hc := PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p
  have hpre (j : Fin (K + 1)) := (hprefix j).trans
    (add_le_add le_rfl (hloads j))
  simp only [hu0, norm_zero, zero_pow (by omega : 2 ≠ 0), mul_zero, zero_add] at hpre
  have hmax (j : Fin (K + 1)) : ‖u j‖ ^ 2 ≤
      2 * C * ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hj : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => by positivity
    have hv : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, (h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * ‖w k‖ ^ p.val :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith only [hpre j, hj, hv]
  have hall := hpre (Fin.last K)
  rw [PParabolic.Existence.Internal.Replacement.precedingCells_last] at hall
  simp only [← Finset.mul_sum] at hall
  have hjump0 : 0 ≤ ∑ k : Fin K, ‖u k.succ - u k.castSucc‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hv0 : 0 ≤ ∑ k : Fin K, ‖w k‖ ^ p.val :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
  have hu0' : 0 ≤ ‖u (Fin.last K)‖ ^ 2 := sq_nonneg _
  have hv : h * (∑ k : Fin K, ‖w k‖ ^ p.val) ≤
      (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) *
        ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hall, hjump0, hu0']
  refine ⟨hmax, ?_, hv, ?_⟩
  · have hn := mul_nonneg (by positivity : 0 ≤ h * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) hv0
    linarith only [hall, hn, hu0']
  · have hd (k : Fin K) := PParabolic.Existence.Internal.Replacement.stepTimeDerivative_power_of_constant p E hP
      (G k) Q h (u k.castSucc) (L k) (A k) (w k) (hcoef k)
    have hslope (k : Fin K) :
        PParabolic.Existence.Internal.Replacement.stepTimeDerivative Q h (u k.castSucc) (w k) =
          PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) b T u k := by
      ext v
      rw [PParabolic.Existence.Internal.Replacement.stepTimeDerivative_apply, PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply, huw]
      rfl
    simp_rw [hslope] at hd
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hd k)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hs := mul_le_mul_of_nonneg_left hsum hh.le
    have hshift := PParabolic.Existence.Internal.Replacement.sum_cellShift_rpow_eq hb hbt hK p ha
    change h * (∑ k : Fin K, ‖A k‖ ^ p.val) = _ at hshift
    calc
      _ ≤ E * (h * (∑ k : Fin K, ‖A k‖ ^ p.val) +
          h * (∑ k : Fin K, ‖w k‖ ^ p.val) +
          h * (∑ k : Fin K, ‖PParabolic.Existence.Internal.Replacement.stepLoad Q (L k)‖ ^ p.conjugate)) := by
        nlinarith only [hs]
      _ ≤ _ := by
        rw [hshift]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl hv) hload) hE

end Wiener.Replacement
end

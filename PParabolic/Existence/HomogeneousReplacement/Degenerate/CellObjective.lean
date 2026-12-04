/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellEuler
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement

-- BEGIN DECLARATION normalized_cell_linear_limits
theorem _root_.PParabolic.Existence.Internal.Replacement.normalized_cell_linear_limits
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp2 : 2 < p.val)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hgrad : Tendsto z atTop (𝓝 Z)) (q f : PParabolic.FunctionSpaces.ValueLp D) :
    let hp := PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2
    
    (∀ j, |∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y))
      ((z j).gradientLp y.1 - Z.gradientLp y.1)
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)| ≤
      (∫ y, ‖a y‖^p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))^
        (1/p.conjugate) * ‖z j-Z‖) ∧
    Tendsto (fun j => ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) hp)-q‖^2) atTop (𝓝 (‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) hp)-q‖^2)) ∧
    Tendsto (fun j => inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) hp))) atTop
      (𝓝 (inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := Z) hp)))) ∧
    Continuous (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
      (t.val-s.val) q f a) ∧
    Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
      (t.val-s.val) q f a (z j)) atTop
      (𝓝 (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
        (t.val-s.val) q f a Z)) := by
  dsimp only
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let Q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2)
  have hc := PParabolic.Existence.Internal.Replacement.continuous_averagedStepFunctional p G Q (t.val-s.val) q f a
  refine ⟨?_, ?_, ?_, hc, hc.tendsto Z |>.comp hgrad⟩
  · intro j
    have he := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p a (G (z j-Z))
    have hi : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y))
        ((z j).gradientLp y.1-Z.gradientLp y.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν) =
        ∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y)) (G (z j-Z) y) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν := by
      apply integral_congr_ae
      filter_upwards [PParabolic.Existence.Internal.Replacement.cellGradient_ae ν (z j-Z), measurePreserving_fst.quasiMeasurePreserving.ae (Lp.coeFn_sub (z j).gradientLp Z.gradientLp)] with y hy hz
      rw [hy]
      change inner ℝ _ _ = inner ℝ _ (((z j).gradientLp-Z.gradientLp) y.1)
      rw [hz]
      rfl
    rw [G.norm_map] at he
    rw [hi, PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp]
    have hexp : p.val * (1/p.conjugate) = p.val-1 := by
      unfold PParabolic.Exponent.conjugate
      field_simp
    rw [← Real.rpow_mul (norm_nonneg a), hexp]
    exact he
  · exact (((Q.continuous.tendsto Z).comp hgrad).sub tendsto_const_nhds).norm.pow 2
  · exact (continuous_const.inner Q.continuous).tendsto Z |>.comp hgrad
-- END DECLARATION normalized_cell_linear_limits



/-- The coefficient is fixed by p before dimension, shift and vectors. -/
-- BEGIN DECLARATION shifted_energy_segment_and_coefficient
theorem _root_.PParabolic.Existence.Internal.Replacement.shifted_energy_segment_and_coefficient (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    0 < PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val ∧
    ∀ (n : ℕ) (a xi : PParabolic.HilbertVec n),
      (‖a+xi‖^p.val/p.val-‖a‖^p.val/p.val-inner ℝ (PParabolic.Equation.pFlux p a) xi) =
        (∫ s : ℝ in (0 : ℝ)..1, inner ℝ (PParabolic.Equation.pFlux p (a+s • xi)-PParabolic.Equation.pFlux p a) xi) ∧
      (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p/p.val)*‖xi‖^p.val ≤
        (‖a+xi‖^p.val/p.val-‖a‖^p.val/p.val-inner ℝ (PParabolic.Equation.pFlux p a) xi) := by
  refine ⟨div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos, ?_⟩
  intro n a xi
  exact ⟨PParabolic.Equation.Internal.Replacement.shiftedEnergy_eq_integral p a xi, PParabolic.Equation.Internal.Replacement.shiftedEnergy_coercive p hp2 a xi⟩
-- END DECLARATION shifted_energy_segment_and_coefficient

-- BEGIN DECLARATION cellStepFunctional_bounded_below_and_coercive
theorem _root_.PParabolic.Existence.Internal.Replacement.cellStepFunctional_bounded_below_and_coercive
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ)
    (hf2 : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hfp : MemLp f (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D)) :
    (∃ B : ℝ, ∀ a : Lp (PParabolic.HilbertVec n) p.q
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)),
      ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        B ≤ PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
          (t.val-s.val) q (hf2.toLp f) a z) ∧
    (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)),
      ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, R ≤ ‖z‖ →
        M ≤ PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
          (t.val-s.val) q (hf2.toLp f) a z) := by
  have _ := hfp
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let Q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2)
  let A := PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val
  let K := (t.val-s.val)*‖hf2.toLp f‖^2/2 + ‖hf2.toLp f‖*‖q‖
  have hA : 0 < A := div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos
  have hl (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν))
      (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      A*‖z‖^p.val-K ≤ PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp2
        (t.val-s.val) q (hf2.toLp f) a z :=
    PParabolic.Existence.Internal.Replacement.averagedStepFunctional_lower_bound p hp2 G Q (sub_pos.mpr hst) q (hf2.toLp f) a z
  constructor
  · refine ⟨-K, ?_⟩
    intro a z
    exact (by linarith only [mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg z) p.val)] :
      -K ≤ A*‖z‖^p.val-K).trans (hl a z)
  · intro M
    have ht : Tendsto (fun r : ℝ => A*r^p.val) atTop atTop :=
      (tendsto_rpow_atTop p.pos).const_mul_atTop hA
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (M+K))
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro a z hz
    have hh := hR ‖z‖ ((le_max_left R 1).trans hz)
    linarith only [hh, hl a z]
-- END DECLARATION cellStepFunctional_bounded_below_and_coercive
-- BEGIN DECLARATION cellStepFunctional_retained_quadratic
theorem _root_.PParabolic.Existence.Internal.Replacement.cellStepFunctional_retained_quadratic
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ)
    (hf2 : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hfp : MemLp f (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.spatialMeasure D))
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2))-q‖^2/(2*(t.val-s.val)) +
      (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p/p.val)*‖z‖^p.val -
        ‖hfp.toLp f‖ * ‖z.toClass.val.fst‖ ≤
    PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp2
      (t.val-s.val) q (hf2.toLp f) a z := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  have he := PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_coercive p hp2 a (G z)
  rw [G.norm_map] at he
  let : Fact (1 ≤ ENNReal.ofReal p.conjugate) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal p.one_lt_conjugate.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal p.conjugate) p.q := p.holder_conjugate.symm
  let F := hfp.toLp f
  let v := z.toClass.val.fst
  let B := ContinuousLinearMap.mul ℝ ℝ
  let w := B.holder 1 F v
  have hbnd : ‖w‖ ≤ ‖F‖*‖v‖ := by
    have hh := B.norm_holder_apply_apply_le (r := 1) F v
    exact hh.trans (by
      have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (norm_nonneg F)) (norm_nonneg v)])
  have hw : (∫ x, w x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      inner ℝ (hf2.toLp f) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [B.coeFn_holder (r := 1) F v, hfp.coeFn_toLp,
      hf2.coeFn_toLp, z.toValueLp_ae (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2)] with x hx hF hf hz
    rw [hx, ContinuousLinearMap.mul_apply', hF, hf, hz, Real.inner_apply]
    rfl
  have hi : -‖F‖*‖v‖ ≤ inner ℝ (hf2.toLp f)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2))) := by
    have hh := (L1.norm_integral_le w).trans hbnd
    rw [L1.integral_eq_integral, hw, Real.norm_eq_abs] at hh
    linarith only [neg_le_of_abs_le hh]
  change _ ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2))-q‖^2 /
    (2*(t.val-s.val)) + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G z) +
      inner ℝ (hf2.toLp f) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp2)))
  linarith only [he, hi]
-- END DECLARATION cellStepFunctional_retained_quadratic
end Wiener.Replacement

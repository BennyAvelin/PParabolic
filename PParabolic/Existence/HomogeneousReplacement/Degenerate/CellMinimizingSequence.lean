/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellObjective
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement

theorem _root_.PParabolic.Existence.Internal.Replacement.exists_cell_minimizing_sequence_uniform_bounds
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : Lp (PParabolic.HilbertVec n) p.q
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)),
      ∃ z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ j, PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val-s.val) q f a (z j) ≤
          PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val-s.val) q f a 0 + 1) ∧
        Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val-s.val) q f a (z j)) atTop
          (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
            hn p ho hb hp (t.val-s.val) q f a)))) ∧
        (∀ j, ‖(z j).gradientLp‖ ≤ B ∧
          ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z j)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))-q‖ ≤ B) ∧
        ∃ K : ℝ, ∀ j,
          Integrable (fun y => ‖a y + (z j).gradientLp y.1‖^p.val)
            ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) ∧
          (∫ y, ‖a y + (z j).gradientLp y.1‖^p.val
            ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) ≤ K := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let Q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  let A := PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val
  let K := (t.val-s.val)*‖f‖^2/2 + ‖f‖*‖q‖
  let J0 := ‖q‖^2/(2*(t.val-s.val))
  have hA : 0 < A := div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos
  have ht : Tendsto (fun r : ℝ => A*r^p.val) atTop atTop :=
    (tendsto_rpow_atTop p.pos).const_mul_atTop hA
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (J0+K+1))
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R + (‖Q‖*R+‖q‖) + 1, by positivity, ?_⟩
  intro a
  obtain ⟨z, hz⟩ := PParabolic.Existence.Internal.Replacement.exists_averagedStep_minimizer p hp G Q (sub_pos.mpr hst) q f a
  have hzero : PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a 0 = J0 := by
    simp only [PParabolic.Existence.Internal.Replacement.averagedStepFunctional, map_zero, PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_eq, add_zero,
      sub_self, inner_zero_right, zero_sub, norm_neg, add_zero, J0]

  have hz0 : PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a z ≤ J0 := by
    rw [← hzero]
    exact hz 0
  have hnorm : ‖z‖ < R := by
    by_contra h
    have hh := hr ‖z‖ ((le_max_left r 1).trans (le_of_not_gt h))
    have hl := PParabolic.Existence.Internal.Replacement.averagedStepFunctional_lower_bound p hp G Q (sub_pos.mpr hst) q f a z
    change A*‖z‖^p.val-K ≤ _ at hl
    linarith
  have hmin : PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a z =
      sInf (Set.range (PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a)) := by
    apply le_antisymm
    · exact le_csInf (Set.range_nonempty _) (fun _ ⟨w, hw⟩ => hw ▸ hz w)
    · exact csInf_le ⟨_, fun _ ⟨w, hw⟩ => hw ▸ hz w⟩ (Set.mem_range_self _)
  refine ⟨fun _ => z, ?_, ?_, ?_, ?_⟩
  · intro j
    change PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a z ≤
      PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a 0 + 1
    linarith only [hz 0]
  · change Tendsto (fun _ : ℕ => PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q (t.val-s.val) q f a z) _ _
    rw [hmin]
    exact tendsto_const_nhds
  · intro j
    have hQ : ‖Q z-q‖ ≤ ‖Q‖*R+‖q‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((Q.le_opNorm z).trans (mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg Q))) (le_refl ‖q‖))
    have hg : ‖z.gradientLp‖ = ‖z‖ := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.norm_map z
    change ‖z.gradientLp‖ ≤ _ ∧ ‖Q z-q‖ ≤ _
    rw [hg]
    constructor <;> nlinarith only [hnorm, hQ, norm_nonneg Q, norm_nonneg q, hR]
  · have hi : Integrable (fun y => ‖a y+z.gradientLp y.1‖^p.val)
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod ν) := by
      apply (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ((Lp.memLp a).add (Lp.memLp (G z)))).congr
      filter_upwards [PParabolic.Existence.Internal.Replacement.cellGradient_ae ν z] with y hy
      change ‖a y+(G z) y‖^p.val = _
      rw [hy]
    exact ⟨_, fun _ => ⟨hi, le_rfl⟩⟩

theorem _root_.PParabolic.Existence.Internal.Replacement.shifted_power_difference_bound (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a u v : PParabolic.HilbertVec n),
      |‖a+u‖^p.val - ‖a+v‖^p.val| ≤
        C*(‖a‖^(p.val-1)+‖u‖^(p.val-1)+‖v‖^(p.val-1))*‖u-v‖ := by
  refine ⟨p.val*3^(p.val-1), mul_pos p.pos (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro n a u v
  let M := max ‖a‖ (max ‖u‖ ‖v‖)
  have hM : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have ha : ‖a‖ ≤ M := le_max_left _ _
  have hu : ‖u‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hv : ‖v‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have he : 0 ≤ p.val-1 := sub_nonneg.mpr p.one_lt.le
  have hsum : M^(p.val-1) ≤ ‖a‖^(p.val-1)+‖u‖^(p.val-1)+‖v‖^(p.val-1) := by
    rcases max_choice ‖a‖ (max ‖u‖ ‖v‖) with h | h
    · dsimp [M]; rw [h]; nlinarith only [Real.rpow_nonneg (norm_nonneg u) (p.val-1), Real.rpow_nonneg (norm_nonneg v) (p.val-1)]
    · rcases max_choice ‖u‖ ‖v‖ with h' | h'
      · dsimp [M]; rw [h, h']; nlinarith only [Real.rpow_nonneg (norm_nonneg a) (p.val-1), Real.rpow_nonneg (norm_nonneg u) (p.val-1), Real.rpow_nonneg (norm_nonneg v) (p.val-1)]
      · dsimp [M]; rw [h, h']; nlinarith only [Real.rpow_nonneg (norm_nonneg a) (p.val-1), Real.rpow_nonneg (norm_nonneg u) (p.val-1), Real.rpow_nonneg (norm_nonneg v) (p.val-1)]
  have hau : a+u ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) (3*M) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith)
  have hav : a+v ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) (3*M) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith)
  have hmv := (convex_closedBall (0 : PParabolic.HilbertVec n) (3*M)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun w : PParabolic.HilbertVec n => ‖w‖^p.val)
    (fun w _ => (hasFDerivAt_norm_rpow w p.one_lt).differentiableAt)
    (C := p.val*(3*M)^(p.val-1))
    (fun w hw => by
      rw [norm_fderiv_norm_id_rpow w p.one_lt]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg w)
        (mem_closedBall_zero_iff.mp hw) he) p.pos.le) hav hau
  rw [Real.norm_eq_abs, add_sub_add_left_eq_sub] at hmv
  apply hmv.trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hM]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg (u-v))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum
    (mul_nonneg p.pos.le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) _))

theorem _root_.PParabolic.Existence.Internal.Replacement.normalized_cell_power_energy_limit
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (Z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : Tendsto z atTop (𝓝 Z))
    (hmin : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
        hn p ho hb hp (t.val-s.val) q f a (z j)) atTop
      (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
        hn p ho hb hp (t.val-s.val) q f a))))) :
    Tendsto (fun j => ∫ y, ‖a y+(z j).gradientLp y.1‖^p.val
      ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) atTop
      (𝓝 (∫ y, ‖a y+Z.gradientLp y.1‖^p.val
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))) ∧
    PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
      (t.val-s.val) q f a Z = sInf (Set.range
        (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val-s.val) q f a)) := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  have heq (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      (∫ y, ‖a y+w.gradientLp y.1‖^p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν) =
        ‖a+G w‖^p.val := by
    rw [← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p (a+G w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add a (G w), PParabolic.Existence.Internal.Replacement.cellGradient_ae ν w] with y hy hw
    rw [hy, Pi.add_apply, hw]
  constructor
  · change Tendsto (fun j => ∫ y, ‖a y+(z j).gradientLp y.1‖^p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν)
      atTop (𝓝 (∫ y, ‖a y+Z.gradientLp y.1‖^p.val ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod ν))
    simp_rw [heq]
    exact ((Real.continuous_rpow_const p.pos.le).comp
      (continuous_const.add G.continuous).norm).tendsto Z |>.comp hz
  · have h := (PParabolic.Existence.Internal.Replacement.normalized_cell_linear_limits n hn p D ho hb hp b T s t hst a z Z hz q f).2.2.2.2
    exact tendsto_nhds_unique h hmin

end Wiener.Replacement

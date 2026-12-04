/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellMinimizingSequence
public import PParabolic.Analysis.EuclideanMidpointCauchy
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement

private theorem cauchySeq_of_minimizing_pair_bound {E : Type*} [NormedAddCommGroup E]
    (p : PParabolic.Exponent) (z : ℕ → E) (J : E → ℝ) (α δ : ℝ) (hδ : 0 < δ)
    (hlim : Tendsto (fun ij : ℕ × ℕ => (J (z ij.1)+J (z ij.2))/2-α)
      (atTop ×ˢ atTop) (𝓝 0))
    (hdist : ∀ i j, δ*‖z i-z j‖^p.val ≤ (J (z i)+J (z j))/2-α) :
    CauchySeq z := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hsmall := hlim.eventually_lt_const (mul_pos hδ (Real.rpow_pos_of_pos hε p.val))
  have hpair : ∀ᶠ ij : ℕ × ℕ in atTop, dist (z ij.1) (z ij.2) < ε := by
    rw [← Filter.prod_atTop_atTop_eq]
    filter_upwards [hsmall] with ij hij
    rw [dist_eq_norm]
    apply (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le p.pos).mp
    exact (mul_lt_mul_iff_right₀ hδ).mp ((hdist ij.1 ij.2).trans_lt hij)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop_prod_self.mp hpair
  exact ⟨N,fun i hi j hj => hN i j hi hj⟩

private theorem cell_objective_midpoint_identity_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
    let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
    let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
    let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
    ‖Q u-Q v‖^2/(8*(t.val-s.val)) +
        (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a y+u.gradientLp y.1)
          (a y+v.gradientLp y.1) ∂μ) =
        (J u+J v)/2-J ((1/2 : ℝ) • (u+v)) := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
  let Q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
  have hfield (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w.gradientLp y.1) p.q μ :=
    (Lp.memLp (G w)).ae_eq (PParabolic.Existence.Internal.Replacement.cellGradient_ae ν w)
  have hE (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G w) =
      ∫ y, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y) (w.gradientLp y.1) ∂μ := by
    apply integral_congr_ae
    filter_upwards [PParabolic.Existence.Internal.Replacement.cellGradient_ae ν w] with y hy
    rw [hy]
  have he := PParabolic.Equation.Internal.Replacement.integral_shiftedEnergy_midpoint p (Lp.memLp a) (hfield u) (hfield v)
  have hm : (∫ y, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y)
      ((1/2 : ℝ) • (u.gradientLp y.1+v.gradientLp y.1)) ∂μ) =
      PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G ((1/2 : ℝ) • (u+v))) := by
    rw [hE]
    apply integral_congr_ae
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      (Lp.coeFn_smul (1/2 : ℝ) (u.gradientLp+v.gradientLp)),
      measurePreserving_fst.quasiMeasurePreserving.ae
      (Lp.coeFn_add u.gradientLp v.gradientLp)] with y hy hz
    change _ = PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a y) (((1/2 : ℝ) • (u.gradientLp+v.gradientLp)) y.1)
    rw [hy,Pi.smul_apply,hz,Pi.add_apply]
  rw [hm,← hE,← hE] at he
  have hquad : (‖Q u-q‖^2+‖Q v-q‖^2)/2 -
      ‖(1/2 : ℝ) • (Q u+Q v)-q‖^2 = ‖Q u-Q v‖^2/4 := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2),
      mul_pow,norm_add_sq_real,inner_smul_left,inner_add_left]
    simp only [starRingEnd_apply,star_trivial]
    ring
  change _ = ((‖Q u-q‖^2/(2*(t.val-s.val)) + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G u) + inner ℝ f (Q u)) +
    (‖Q v-q‖^2/(2*(t.val-s.val)) + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G v) + inner ℝ f (Q v)))/2 -
    (‖Q ((1/2 : ℝ) • (u+v))-q‖^2/(2*(t.val-s.val)) + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p a (G ((1/2 : ℝ) • (u+v))) +
      inner ℝ f (Q ((1/2 : ℝ) • (u+v))))
  simp only [map_smul,map_add,inner_smul_right,inner_add_right] at he ⊢
  linear_combination (norm := (field_simp; ring)) -he - hquad / (2*(t.val-s.val))

private theorem cauchySeq_cell_minimizing_sequence_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hmin : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
      hn p ho hb hp (t.val-s.val) q f a (z j)) atTop
      (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
        hn p ho hb hp (t.val-s.val) q f a))))) :
    CauchySeq z := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
  let Q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
  let α := sInf (Set.range J)
  have hh : 0 < t.val-s.val := sub_pos.mpr hst
  have hbJ : BddBelow (Set.range J) := by
    refine ⟨-((t.val-s.val)*‖f‖^2/2+‖f‖*‖q‖), ?_⟩
    rintro _ ⟨w,rfl⟩
    have h := PParabolic.Existence.Internal.Replacement.averagedStepFunctional_lower_bound p hp G Q hh q f a w
    have hnz := mul_nonneg (div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos).le
      (Real.rpow_nonneg (norm_nonneg w) p.val)
    change _ ≤ J w at h
    linarith only [h,hnz]
  have hα (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : α ≤ J w :=
    csInf_le hbJ (Set.mem_range_self w)
  have hlim : Tendsto (fun jl : ℕ × ℕ => (J (z jl.1)+J (z jl.2))/2-α)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hm : Tendsto (fun j => J (z j)) atTop (𝓝 α) := hmin
    simpa only [Function.comp_def, add_self_div_two, sub_self] using
      (((hm.comp tendsto_fst).add (hm.comp tendsto_snd)).div_const 2).sub
        (tendsto_const_nhds (x := α))
  let δ := (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p/p.val)*(1/2 : ℝ)^p.val
  have hδ : 0 < δ := mul_pos (div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hdist (i j : ℕ) : δ*‖z i-z j‖^p.val ≤ (J (z i)+J (z j))/2-α := by
    have h := PParabolic.Existence.Internal.Replacement.averagedStepFunctional_midpoint_coercive p hp G Q hh q f a (z i) (z j)
    change δ*‖z i-z j‖^p.val ≤ (J (z i)+J (z j))/2-J _ at h
    exact h.trans (sub_le_sub_left (hα _) _)
  exact cauchySeq_of_minimizing_pair_bound p z J α δ hδ hlim hdist

private theorem cell_energy_bound_of_cauchySeq
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (a : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hcG : CauchySeq (fun j => a+PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) (z j))) :
    let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
    ∃ K : ℝ, ∀ j, Integrable (fun y => ‖a y+(z j).gradientLp y.1‖^p.val) μ ∧
      (∫ y, ‖a y+(z j).gradientLp y.1‖^p.val ∂μ) ≤ K := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  have hfield (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w.gradientLp y.1) p.q μ :=
    (Lp.memLp (G w)).ae_eq (PParabolic.Existence.Internal.Replacement.cellGradient_ae ν w)
  have henergy (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      (∫ y, ‖a y+w.gradientLp y.1‖^p.val ∂μ) = ‖a+G w‖^p.val := by
    rw [← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add a (G w),PParabolic.Existence.Internal.Replacement.cellGradient_ae ν w] with y hy hz
    rw [hy,Pi.add_apply,hz]
  obtain ⟨B,hB⟩ := hcG.isBounded_range.exists_norm_le
  refine ⟨(max B 0)^p.val,fun j => ⟨PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p
    ((Lp.memLp a).add (hfield (z j))), ?_⟩⟩
  rw [henergy]
  exact Real.rpow_le_rpow (norm_nonneg _) ((hB _ (Set.mem_range_self j)).trans (le_max_left _ _)) p.pos.le

theorem _root_.PParabolic.Existence.Internal.Replacement.cell_minimizing_sequence_midpoint_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
    (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)))
    (z : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hmin : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
      hn p ho hb hp (t.val-s.val) q f a (z j)) atTop
      (𝓝 (sInf (Set.range (PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)
        hn p ho hb hp (t.val-s.val) q f a))))) :
    let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
    let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
    let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
    let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
    let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
    let α := sInf (Set.range J)
    (∃ K : ℝ, ∀ j, Integrable (fun y => ‖a y+(z j).gradientLp y.1‖^p.val) μ ∧
      (∫ y, ‖a y+(z j).gradientLp y.1‖^p.val ∂μ) ≤ K) ∧
    (∀ j l : ℕ,
      ‖Q (z j)-Q (z l)‖^2/(8*(t.val-s.val)) +
        (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p
          (a y+(z j).gradientLp y.1) (a y+(z l).gradientLp y.1) ∂μ) =
        (J (z j)+J (z l))/2-J ((1/2 : ℝ) • (z j+z l))) ∧
    (∀ j l : ℕ,
      0 ≤ ‖Q (z j)-Q (z l)‖^2/(8*(t.val-s.val)) ∧
      0 ≤ (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p
        (a y+(z j).gradientLp y.1) (a y+(z l).gradientLp y.1) ∂μ) ∧
      (J (z j)+J (z l))/2-J ((1/2 : ℝ) • (z j+z l)) ≤
        (J (z j)+J (z l))/2-α) ∧
    Tendsto (fun jl : ℕ × ℕ => (J (z jl.1)+J (z jl.2))/2-α)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun jl : ℕ × ℕ =>
      ‖Q (z jl.1)-Q (z jl.2)‖^2/(8*(t.val-s.val)) +
        (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p
          (a y+(z jl.1).gradientLp y.1) (a y+(z jl.2).gradientLp y.1) ∂μ))
      (atTop ×ˢ atTop) (𝓝 0) ∧
    CauchySeq (fun j => Q (z j)) ∧
    CauchySeq (fun j => a+G (z j)) ∧
    CauchySeq (fun j => (z j).gradientLp) ∧
    (∀ j l : ℕ, (a+G (z j))-(a+G (z l)) = G (z j-z l)) ∧
    (∀ j l : ℕ, ‖(a+G (z j))-(a+G (z l))‖ =
      ‖(z j).gradientLp-(z l).gradientLp‖) ∧
    (∀ j l : ℕ,
      (∫ y, ‖(a y+(z j).gradientLp y.1)-(a y+(z l).gradientLp y.1)‖^p.val ∂μ) =
        ∫ x, ‖(z j).gradientLp x-(z l).gradientLp x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let ν := PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst
  let μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod ν
  let Q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (hn := hn) (p := p) (ho := ho) (hb := hb) ν
  let J := PParabolic.Existence.Internal.Replacement.cellStepFunctional ν hn p ho hb hp (t.val-s.val) q f a
  let α := sInf (Set.range J)
  have hh : 0 < t.val-s.val := sub_pos.mpr hst
  have hbJ : BddBelow (Set.range J) := by
    refine ⟨-((t.val-s.val)*‖f‖^2/2+‖f‖*‖q‖), ?_⟩
    rintro _ ⟨w,rfl⟩
    have h := PParabolic.Existence.Internal.Replacement.averagedStepFunctional_lower_bound p hp G Q hh q f a w
    have hnz := mul_nonneg (div_pos (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p) p.pos).le
      (Real.rpow_nonneg (norm_nonneg w) p.val)
    change _ ≤ J w at h
    linarith only [h,hnz]
  have hα (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : α ≤ J w :=
    csInf_le hbJ (Set.mem_range_self w)
  have hlim : Tendsto (fun jl : ℕ × ℕ => (J (z jl.1)+J (z jl.2))/2-α)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hm : Tendsto (fun j => J (z j)) atTop (𝓝 α) := hmin
    simpa only [Function.comp_def, add_self_div_two, sub_self] using
      (((hm.comp tendsto_fst).add (hm.comp tendsto_snd)).div_const 2).sub
        (tendsto_const_nhds (x := α))
  have hcz := Wiener.Replacement.cauchySeq_cell_minimizing_sequence_source n hn p hp D ho hb b T s t hst q f a z hmin
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hcz
  have hcQ := ((Q.continuous.tendsto Z).comp hZ).cauchySeq
  have hcG := ((((continuous_const (y := a)).add G.continuous).tendsto Z).comp hZ).cauchySeq
  have hcg := ((PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.continuous.tendsto Z).comp hZ).cauchySeq
  have hbound := Wiener.Replacement.cell_energy_bound_of_cauchySeq n hn p D ho hb b T s t hst a z hcG
  have hidentity := Wiener.Replacement.cell_objective_midpoint_identity_source n hn p hp D ho hb b T s t hst q f a
  have hidentity' (i j : ℕ) :
      ‖Q (z i)-Q (z j)‖^2/(8*(t.val-s.val)) +
        (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a y+(z i).gradientLp y.1)
          (a y+(z j).gradientLp y.1) ∂μ) =
        (J (z i)+J (z j))/2-J ((1/2 : ℝ) • (z i+z j)) := hidentity (z i) (z j)
  have hnonneg (i j : ℕ) :
      0 ≤ ‖Q (z i)-Q (z j)‖^2/(8*(t.val-s.val)) ∧
      0 ≤ (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a y+(z i).gradientLp y.1)
        (a y+(z j).gradientLp y.1) ∂μ) ∧
      (J (z i)+J (z j))/2-J ((1/2 : ℝ) • (z i+z j)) ≤ (J (z i)+J (z j))/2-α := by
    refine ⟨div_nonneg (sq_nonneg _) (by positivity), integral_nonneg (fun y => ?_),
      sub_le_sub_left (hα _) _⟩
    exact PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p _ _
  have hsum : Tendsto (fun jl : ℕ × ℕ =>
      ‖Q (z jl.1)-Q (z jl.2)‖^2/(8*(t.val-s.val)) +
      (∫ y, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a y+(z jl.1).gradientLp y.1)
        (a y+(z jl.2).gradientLp y.1) ∂μ)) (atTop ×ˢ atTop) (𝓝 0) := by
    apply squeeze_zero (fun ij : ℕ × ℕ => add_nonneg (hnonneg ij.1 ij.2).1 (hnonneg ij.1 ij.2).2.1)
      (fun ij : ℕ × ℕ => ?_) hlim
    rw [hidentity']
    exact (hnonneg _ _).2.2
  refine ⟨hbound,hidentity',hnonneg,hlim,hsum,hcQ,hcG,hcg,?_,?_,?_⟩
  · intro i j
    rw [add_sub_add_left_eq_sub,← G.map_sub]
  · intro i j
    rw [add_sub_add_left_eq_sub,← G.map_sub,G.norm_map,← PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.norm_map (z i-z j)]
    rfl
  · intro i j
    simp only [add_sub_add_left_eq_sub]
    have h := integral_fun_fst (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := ν)
      (fun x => ‖(z i).gradientLp x-(z j).gradientLp x‖^p.val)
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h


end Wiener.Replacement

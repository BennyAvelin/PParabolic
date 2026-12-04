/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FluxStructure
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellEuler
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
open Wiener.Evolution
namespace Wiener.Replacement

private theorem flux_holder_triple (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ENNReal.HolderTriple (ENNReal.ofReal (p.val / (p.val-2))) p.q p.dual.q := by
  constructor
  change (ENNReal.ofReal (p.val / (p.val-2)))⁻¹ + (ENNReal.ofReal p.val)⁻¹ =
    (ENNReal.ofReal p.conjugate)⁻¹
  rw [← ENNReal.ofReal_inv_of_pos (div_pos p.pos (sub_pos.mpr hp)),
    ← ENNReal.ofReal_inv_of_pos p.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr (div_pos p.pos (sub_pos.mpr hp)).le)
      (inv_nonneg.mpr p.pos.le),
    ← ENNReal.ofReal_inv_of_pos (show 0 < p.conjugate from p.dual.pos)]
  congr 1
  change (p.val / (p.val-2))⁻¹ + p.val⁻¹ = (p.val / (p.val-1))⁻¹
  field_simp
  ring

private theorem eLpNorm_flux_difference_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (b c : α → PParabolic.HilbertVec n) (hb : MemLp b p.q μ) (hc : MemLp c p.q μ) :
    eLpNorm (fun x => PParabolic.Equation.pFlux p (b x) - PParabolic.Equation.pFlux p (c x)) p.dual.q μ ≤
      ENNReal.ofReal (p.val-1) *
        (eLpNorm b p.q μ + eLpNorm c p.q μ) ^ (p.val-2) *
          eLpNorm (fun x => b x-c x) p.q μ := by
  let r := p.val-2
  have hr : 0 < r := sub_pos.mpr hp
  let q := ENNReal.ofReal (p.val/r)
  let _ := flux_holder_triple p hp
  let f := fun x => (‖b x‖+‖c x‖)^r
  let g := fun x => ‖b x-c x‖
  have hsm : AEStronglyMeasurable (fun x => ‖b x‖+‖c x‖) μ := hb.1.norm.add hc.1.norm
  have hf : AEStronglyMeasurable f μ := (Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable hsm
  have hg : AEStronglyMeasurable g μ := (hb.1.sub hc.1).norm
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (p := q) (q := p.q) (r := p.dual.q) hf hg (fun a b : ℝ => a*b) 1
    (ae_of_all μ fun x => by simp only [NNReal.coe_one, one_mul, norm_mul]; exact le_rfl)
  have hq : q * ENNReal.ofReal r = p.q := by
    rw [← ENNReal.ofReal_mul (div_nonneg p.pos.le hr.le), div_mul_cancel₀ _ hr.ne']
    rfl
  have hfq : eLpNorm f q μ ≤ (eLpNorm b p.q μ + eLpNorm c p.q μ)^r := by
    have he : f = fun x => ‖‖b x‖+‖c x‖‖^r := by
      funext x
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [he, eLpNorm_norm_rpow _ hr, hq]
    apply ENNReal.rpow_le_rpow _ hr.le
    change eLpNorm ((fun x => ‖b x‖) + (fun x => ‖c x‖)) p.q μ ≤ _
    calc
      _ ≤ eLpNorm (fun x => ‖b x‖) p.q μ + eLpNorm (fun x => ‖c x‖) p.q μ :=
        eLpNorm_add_le hb.1.norm hc.1.norm p.q_one_lt.le
      _ = _ := by rw [eLpNorm_norm, eLpNorm_norm]
  calc
    _ ≤ eLpNorm (fun x => (p.val-1)*(f x*g x)) p.dual.q μ := by
      apply eLpNorm_mono_ae
      exact ae_of_all μ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr p.one_lt).le
          (mul_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _) (norm_nonneg _)))]
        exact (PParabolic.Existence.Internal.Replacement.pFlux_difference_growth p hp.le (b x) (c x)).trans_eq (mul_assoc _ _ _)
    _ = ENNReal.ofReal (p.val-1) * eLpNorm (fun x => f x*g x) p.dual.q μ := by
      rw [show (fun x => (p.val-1)*(f x*g x)) = (p.val-1) • (fun x => f x*g x) from rfl, eLpNorm_const_smul]
      congr 1
      rw [← ofReal_norm, Real.norm_of_nonneg (sub_pos.mpr p.one_lt).le]
    _ ≤ ENNReal.ofReal (p.val-1) * (eLpNorm f q μ * eLpNorm g p.q μ) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [ENNReal.coe_one, one_mul] using hh) (show (0 : ℝ≥0∞) ≤ _ from bot_le)
    _ ≤ _ := by
      rw [← mul_assoc]
      have hgq : eLpNorm g p.q μ = eLpNorm (fun x => b x-c x) p.q μ := eLpNorm_norm _
      rw [hgq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfq (show (0 : ℝ≥0∞) ≤ _ from bot_le)) (show (0 : ℝ≥0∞) ≤ _ from bot_le)

private theorem norm_pFluxLp_difference_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p b-PParabolic.Equation.Internal.pFluxLp p c‖ ≤
      (p.val-1)*(‖b‖+‖c‖)^(p.val-2)*‖b-c‖ := by
  have h := eLpNorm_flux_difference_le p hp (b : α → PParabolic.HilbertVec n) c (Lp.memLp b) (Lp.memLp c)
  have hleft : eLpNorm (fun x => PParabolic.Equation.pFlux p (b x)-PParabolic.Equation.pFlux p (c x)) p.dual.q μ =
      ‖PParabolic.Equation.Internal.pFluxLp p b-PParabolic.Equation.Internal.pFluxLp p c‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p b, PParabolic.Equation.Internal.coeFn_pFluxLp p c,
      Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p b) (PParabolic.Equation.Internal.pFluxLp p c)] with x hb hc hs
    rw [hs]
    simp only [Pi.sub_apply, hb, hc]
  have hsub : eLpNorm (fun x => b x-c x) p.q μ = ‖b-c‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_sub b c).symm
  rw [hleft, hsub, ← Lp.enorm_def, ← Lp.enorm_def] at h
  have hfin : ENNReal.ofReal (p.val-1) * (‖b‖ₑ+‖c‖ₑ)^(p.val-2)*‖b-c‖ₑ ≠ (⊤ : ℝ≥0∞) := by finiteness
  have ht := ENNReal.toReal_mono hfin h
  simp only [← ofReal_norm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (sub_pos.mpr p.one_lt).le] at ht
  exact ht


theorem _root_.PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val) :
    Continuous (PParabolic.Equation.Internal.pFluxLp (μ := μ) (n := n) p) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr : 0 ≤ p.val-2 := (sub_pos.mpr hp).le
  have hbound : Tendsto (fun b : Lp (PParabolic.HilbertVec n) p.q μ =>
      (p.val-1)*(‖b‖+‖c‖)^(p.val-2)*‖b-c‖) (𝓝 c) (𝓝 0) := by
    have harg : Tendsto (fun b : Lp (PParabolic.HilbertVec n) p.q μ => ‖b‖+‖c‖) (𝓝 c) (𝓝 (‖c‖+‖c‖)) :=
      (continuous_norm.tendsto c).add tendsto_const_nhds
    have hh := (harg.rpow_const (Or.inr hr)).const_mul (p.val-1)
    simpa only [id_eq, sub_self, norm_zero, mul_zero] using hh.mul (((tendsto_id : Tendsto (fun b : Lp (PParabolic.HilbertVec n) p.q μ => b) (𝓝 c) (𝓝 c)).sub (tendsto_const_nhds (x := c))).norm)
  exact squeeze_zero (fun b => norm_nonneg _) (fun b => Wiener.Replacement.norm_pFluxLp_difference_le p hp b c) hbound

theorem _root_.PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val) :
    HasFDerivAt (PParabolic.Equation.pFlux (n := n) p) (0 : PParabolic.HilbertVec n →L[ℝ] PParabolic.HilbertVec n) 0 := by
  have hr : 0 < p.val-2 := sub_pos.mpr hp
  apply HasFDerivAt.of_isLittleO
  simp only [PParabolic.Equation.Internal.pFlux_zero, zero_apply, sub_zero]
  rw [← Asymptotics.isLittleO_norm_left, ← Asymptotics.isLittleO_norm_right]
  have hsmall : (fun x : PParabolic.HilbertVec n => ‖x‖^(p.val-2)) =o[𝓝 0] (fun _ => (1:ℝ)) := by
    apply (Asymptotics.isLittleO_const_iff one_ne_zero).mpr
    simpa only [norm_zero, Real.zero_rpow hr.ne'] using
      ((continuous_norm.rpow_const (fun _ => Or.inr hr.le)).tendsto (0 : PParabolic.HilbertVec n))
  have hprod := (Asymptotics.isBigO_refl (fun x : PParabolic.HilbertVec n => ‖x‖) (𝓝 0)).mul_isLittleO hsmall
  have heq : (fun x : PParabolic.HilbertVec n => ‖PParabolic.Equation.pFlux p x‖) = (fun x => ‖x‖*‖x‖^(p.val-2)) := by
    funext x
    rw [PParabolic.Equation.Internal.norm_pFlux, mul_comm, ← Real.rpow_add_one' (norm_nonneg x) (by linarith only [hr])]
    congr 1
    ring
  rw [← heq] at hprod
  simpa only [mul_one] using hprod


theorem _root_.PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source {n : ℕ} (p : PParabolic.Exponent)
    (ξ : PParabolic.HilbertVec n) (hξ : ξ ≠ 0) (h : PParabolic.HilbertVec n) :
    fderiv ℝ (PParabolic.Equation.pFlux p) ξ h = ‖ξ‖^(p.val-2) • h +
      ((p.val-2)*‖ξ‖^(p.val-4)*inner ℝ ξ h) • ξ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hd := ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.rpow_const
    (p := (p.val-2)/2) (Or.inl (pow_ne_zero 2 hn.ne'))).smul (hasFDerivAt_id ξ)
  have heq : (fun x : PParabolic.HilbertVec n => (‖x‖^2 : ℝ)^((p.val-2)/2) • x) = PParabolic.Equation.pFlux p := by
    funext x
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 2
    ring
  change HasFDerivAt (fun x : PParabolic.HilbertVec n => (‖x‖^2 : ℝ)^((p.val-2)/2) • x) _ ξ at hd
  rw [heq] at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hpow : (‖ξ‖^2 : ℝ)^((p.val-2)/2) = ‖ξ‖^(p.val-2) := by
    rw [← Real.rpow_natCast_mul hn.le]
    congr 1
    ring
  have hpow' : (‖ξ‖^2 : ℝ)^((p.val-2)/2-1) = ‖ξ‖^(p.val-4) := by
    rw [← Real.rpow_natCast_mul hn.le]
    congr 1
    ring
  rw [hpow, hpow']
  congr 1
  congr 1
  ring

private theorem norm_fderiv_pFlux_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (ξ : PParabolic.HilbertVec n) :
    ‖fderiv ℝ (PParabolic.Equation.pFlux p) ξ‖ ≤ (p.val-1)*‖ξ‖^(p.val-2) := by
  by_cases hξ : ξ = 0
  · rw [hξ, (PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).fderiv, norm_zero,
      norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sub_pos.mpr p.one_lt).le (Real.rpow_nonneg (norm_nonneg ξ) _))
  intro h
  rw [PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source p ξ hξ h]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hr : 0 ≤ p.val-2 := (sub_pos.mpr hp).le
  have hpw : ‖ξ‖^(p.val-4)*‖ξ‖*‖ξ‖ = ‖ξ‖^(p.val-2) := by
    calc
      _ = ‖ξ‖^(p.val-4)*‖ξ‖^(2:ℝ) := by rw [Real.rpow_two]; ring
      _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
  calc
    _ ≤ ‖‖ξ‖^(p.val-2) • h‖ + ‖((p.val-2)*‖ξ‖^(p.val-4)*inner ℝ ξ h) • ξ‖ := norm_add_le _ _
    _ = ‖ξ‖^(p.val-2)*‖h‖ + ((p.val-2)*‖ξ‖^(p.val-4)*|inner ℝ ξ h|)*‖ξ‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hr, abs_of_nonneg (Real.rpow_nonneg hn.le _)]
    _ ≤ ‖ξ‖^(p.val-2)*‖h‖ + ((p.val-2)*‖ξ‖^(p.val-4)*(‖ξ‖*‖h‖))*‖ξ‖ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ h) (mul_nonneg hr (Real.rpow_nonneg hn.le (p.val-4)))) hn.le)
    _ = (‖ξ‖^(p.val-2)+(p.val-2)*(‖ξ‖^(p.val-4)*‖ξ‖*‖ξ‖))*‖h‖ := by ring
    _ = _ := by rw [hpw]; ring

theorem _root_.PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ContDiff ℝ 1 (PParabolic.Equation.pFlux (n := n) p) := by
  have hoff (ξ : PParabolic.HilbertVec n) (hξ : ξ ≠ 0) : ContDiffAt ℝ 2 (PParabolic.Equation.pFlux p) ξ := by
    exact ((contDiffAt_id.norm ℝ hξ).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hξ)).smul contDiffAt_id
  apply contDiff_one_iff_fderiv.mpr
  constructor
  · intro ξ
    by_cases hξ : ξ = 0
    · simpa only [hξ] using (PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).differentiableAt
    · exact (hoff ξ hξ).differentiableAt (by norm_num)
  · apply continuous_iff_continuousAt.mpr
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      change Tendsto (fderiv ℝ (PParabolic.Equation.pFlux p)) (𝓝 0) (𝓝 (fderiv ℝ (PParabolic.Equation.pFlux p) 0))
      rw [(PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).fderiv]
      apply squeeze_zero_norm' (Eventually.of_forall (Wiener.Replacement.norm_fderiv_pFlux_source p hp))
      simpa only [norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero] using
        (((continuous_norm.rpow_const (fun _ => Or.inr (sub_pos.mpr hp).le)).const_mul (p.val-1)).tendsto
          (0 : PParabolic.HilbertVec n))
    · exact (hoff ξ hξ).continuousAt_fderiv (by norm_num)

private theorem norm_pFluxLp_source {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p a‖ = ‖a‖^(p.val-1) := by
  rw [Lp.norm_def]
  have heq := eLpNorm_congr_ae (p := p.dual.q) (PParabolic.Equation.Internal.coeFn_pFluxLp p a)
  rw [heq]
  change (eLpNorm (fun x => PParabolic.Equation.pFlux p (a x)) (ENNReal.ofReal p.conjugate) μ).toReal = _
  rw [PParabolic.Existence.Internal.eLpNorm_pFlux, ← ENNReal.toReal_rpow, ← Lp.norm_def]


private theorem power_sum_plus_left_bound_source {A B q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 1 ≤ q) :
    (A+B)^q+A^q ≤ ((2:ℝ)^(q-1)+1)*(A^q+B^q) := by
  have hb : (A+B)^q ≤ (2:ℝ)^(q-1)*(A^q+B^q) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨A,hA⟩ : NNReal) (⟨B,hB⟩ : NNReal) hq
  calc
    _ ≤ (2:ℝ)^(q-1)*(A^q+B^q)+A^q := add_le_add hb le_rfl
    _ ≤ (2:ℝ)^(q-1)*(A^q+B^q)+(A^q+B^q) :=
      add_le_add le_rfl (le_add_of_nonneg_right (Real.rpow_nonneg hB _))
    _ = _ := by ring

theorem _root_.PParabolic.Existence.Internal.Replacement.norm_shifted_pFluxLp_source {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val) (a w : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Equation.Internal.pFluxLp p (a+w)-PParabolic.Equation.Internal.pFluxLp p a‖ ≤
      ((2:ℝ)^(p.val-2)+1)*(‖a‖^(p.val-1)+‖w‖^(p.val-1)) := by
  have hs : 1 ≤ p.val-1 := by linarith only [hp]
  have hr : 0 ≤ p.val-1 := zero_le_one.trans hs
  have hadd := Wiener.Replacement.power_sum_plus_left_bound_source (norm_nonneg a) (norm_nonneg w) hs
  have hpow : (p.val-1)-1 = p.val-2 := by ring
  rw [hpow] at hadd
  calc
    _ ≤ ‖PParabolic.Equation.Internal.pFluxLp p (a+w)‖+‖PParabolic.Equation.Internal.pFluxLp p a‖ := norm_sub_le _ _
    _ = ‖a+w‖^(p.val-1)+‖a‖^(p.val-1) := by
      rw [Wiener.Replacement.norm_pFluxLp_source p (a+w), Wiener.Replacement.norm_pFluxLp_source p a]
    _ ≤ (‖a‖+‖w‖)^(p.val-1)+‖a‖^(p.val-1) :=
      add_le_add (Real.rpow_le_rpow (norm_nonneg (a+w)) (norm_add_le a w) hr) le_rfl
    _ ≤ _ := hadd

private theorem memLp_shifted_pFluxLp_source {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a : α → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (ha : MemLp a p.q μ)
    (w : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    MemLp (fun t => PParabolic.Equation.Internal.pFluxLp p (a t+w)-PParabolic.Equation.Internal.pFluxLp p (a t)) p.dual.q μ := by
  have hs : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hpow := ha.norm_rpow_div (ENNReal.ofReal (p.val-1))
  rw [ENNReal.toReal_ofReal hs.le] at hpow
  have he : p.q / ENNReal.ofReal (p.val-1) = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hs).symm
  rw [he] at hpow
  have hsm : AEStronglyMeasurable (fun t => PParabolic.Equation.Internal.pFluxLp p (a t+w)-PParabolic.Equation.Internal.pFluxLp p (a t)) μ :=
    ((PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp).comp_aestronglyMeasurable (ha.1.add aestronglyMeasurable_const)).sub
      ((PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp).comp_aestronglyMeasurable ha.1)
  have hm := (hpow.add (memLp_const (‖w‖^(p.val-1)))).const_smul ((2:ℝ)^(p.val-2)+1)
  apply hm.of_le hsm
  exact ae_of_all μ fun t => by
    change ‖PParabolic.Equation.Internal.pFluxLp p (a t+w)-PParabolic.Equation.Internal.pFluxLp p (a t)‖ ≤
      ‖((2:ℝ)^(p.val-2)+1)*(‖a t‖^(p.val-1)+‖w‖^(p.val-1))‖
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (add_nonneg (Real.rpow_nonneg (by norm_num) _) zero_le_one)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))) ]
    exact PParabolic.Existence.Internal.Replacement.norm_shifted_pFluxLp_source p hp (a t) w

private theorem shifted_fluxDensityToDual_apply_source {n : ℕ} {hn : 2 ≤ n}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (w φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
      (PParabolic.Equation.Internal.pFluxLp p (a+w.gradientLp)-PParabolic.Equation.Internal.pFluxLp p a) φ =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x+w.gradientLp x)-PParabolic.Equation.pFlux p (a x)) (φ.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a+w.gradientLp)) (PParabolic.Equation.Internal.pFluxLp p a),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (a+w.gradientLp), PParabolic.Equation.Internal.coeFn_pFluxLp p a,
    Lp.coeFn_add a w.gradientLp] with x hs hsum ha hadd
  simp only [Pi.sub_apply] at hs
  simp only [Pi.add_apply] at hadd
  rw [hs, hsum, ha, hadd]

theorem _root_.PParabolic.Existence.Internal.Replacement.source_shifted_dual_profile_contract (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D),
      ContDiff ℝ 1 (PParabolic.Equation.pFlux (n := n) p) ∧
      fderiv ℝ (PParabolic.Equation.pFlux (n := n) p) 0 = 0 ∧
      (∀ ξ : PParabolic.HilbertVec n, ξ ≠ 0 → ∀ h : PParabolic.HilbertVec n,
        fderiv ℝ (PParabolic.Equation.pFlux p) ξ h = ‖ξ‖^(p.val-2) • h +
          ((p.val-2) * ‖ξ‖^(p.val-4) * inner ℝ ξ h) • ξ) ∧
      (∀ ξ : PParabolic.HilbertVec n, ‖fderiv ℝ (PParabolic.Equation.pFlux p) ξ‖ ≤ (p.val-1)*‖ξ‖^(p.val-2)) ∧
      (∀ b c : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D),
        ‖PParabolic.Equation.Internal.pFluxLp p b-PParabolic.Equation.Internal.pFluxLp p c‖ ≤ C*(‖b‖+‖c‖)^(p.val-2)*‖b-c‖) ∧
      Continuous (PParabolic.Equation.Internal.pFluxLp (μ := PParabolic.FunctionSpaces.spatialMeasure D) (n := n) p) ∧
      ‖PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)‖ ≤ 1 ∧
      ∀ (b T : ℝ) (_hbt : b < T)
        (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
        MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) → ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        let F := fun t => PParabolic.Equation.Internal.pFluxLp p (a t + w.gradientLp) - PParabolic.Equation.Internal.pFluxLp p (a t)
        let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
        AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (fun t => K (F t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ t, ‖F t‖ ≤ C*(‖a t‖^(p.val-1)+‖w‖^(p.val-1))) ∧
        ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val < t.val →
          Integrable (fun r => K (F r)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
          (∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            ((t.val-s.val)⁻¹ • ∫ r, K (F r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) φ =
              (t.val-s.val)⁻¹ * ∫ r, ∫ x,
                inner ℝ (PParabolic.Equation.pFlux p (a r x+w.gradientLp x)-PParabolic.Equation.pFlux p (a r x))
                  (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
          ‖(t.val-s.val)⁻¹ • ∫ r, K (F r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t‖ ≤
            C * (t.val-s.val)⁻¹ * ∫ r, (‖a r‖^(p.val-1)+‖w‖^(p.val-1))
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let C := (p.val-1)+((2:ℝ)^(p.val-2)+1)
  have hCp : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hCg : 0 < (2:ℝ)^(p.val-2)+1 := add_pos (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one
  have hC : 0 < C := add_pos hCp hCg
  have hC1 : p.val-1 ≤ C := le_add_of_nonneg_right hCg.le
  have hC2 : (2:ℝ)^(p.val-2)+1 ≤ C := le_add_of_nonneg_left hCp.le
  refine ⟨C, hC, ?_⟩
  intro n hn D ho hb
  refine ⟨PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp, (PParabolic.Existence.Internal.Replacement.hasFDerivAt_pFlux_zero_source p hp).fderiv,
    PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source p, Wiener.Replacement.norm_fderiv_pFlux_source p hp, ?_,
    PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source p hp, PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_le, ?_⟩
  · intro a b
    exact (Wiener.Replacement.norm_pFluxLp_difference_le p hp a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1
        (Real.rpow_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) _)) (norm_nonneg (a-b)))
  · intro b T _hbt a ha w
    let F := fun t => PParabolic.Equation.Internal.pFluxLp p (a t+w.gradientLp)-PParabolic.Equation.Internal.pFluxLp p (a t)
    let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
    have hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Wiener.Replacement.memLp_shifted_pFluxLp_source p hp a ha w.gradientLp
    have hKF : MemLp (fun t => K (F t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := K.comp_memLp' hF
    have hgrowth (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖F t‖ ≤ C*(‖a t‖^(p.val-1)+‖w‖^(p.val-1)) := by
      have hg := PParabolic.Existence.Internal.Replacement.norm_shifted_pFluxLp_source p hp (a t) w.gradientLp
      rw [← PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient w] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right hC2
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)))
    refine ⟨hF.1, hF, hKF, hgrowth, ?_⟩
    intro s t hst
    have hKi : Integrable (fun r => K (F r)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
      (hKF.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    have hpow := ha.norm_rpow_div (ENNReal.ofReal (p.val-1))
    rw [ENNReal.toReal_ofReal hCp.le] at hpow
    have he : p.q / ENNReal.ofReal (p.val-1) = p.dual.q :=
      (ENNReal.ofReal_div_of_pos hCp).symm
    rw [he] at hpow
    have hmajor : Integrable (fun r => ‖a r‖^(p.val-1)+‖w‖^(p.val-1)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
      ((hpow.add (memLp_const _)).integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    refine ⟨hKi, ?_, ?_⟩
    · intro φ
      rw [smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hKi φ]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun r => Wiener.Replacement.shifted_fluxDensityToDual_apply_source p (a r) w φ
    · have hnorm : (∫ r, ‖K (F r)‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
          C*∫ r, (‖a r‖^(p.val-1)+‖w‖^(p.val-1)) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
        rw [← integral_const_mul]
        apply integral_mono_ae hKi.norm (hmajor.const_mul C)
        exact ae_of_all _ fun r =>
          (PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_apply_le (F r)).trans (hgrowth r)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hst).le)]
      calc
        _ ≤ (t.val-s.val)⁻¹ * ∫ r, ‖K (F r)‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr (sub_pos.mpr hst).le)
        _ ≤ (t.val-s.val)⁻¹ * (C*∫ r, (‖a r‖^(p.val-1)+‖w‖^(p.val-1)) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (sub_pos.mpr hst).le)
        _ = _ := by ring

end Wiener.Replacement

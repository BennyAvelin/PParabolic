/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Regularity.Power.Scalar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Analysis.ConjugateExponent
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Integrability consequences of finite weighted energy bounds. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Power

/-- Assuming `v` is a.e. strongly measurable (`hv`) and at least one a.e.
(`hv1`), every real power of `v` is a.e. strongly measurable. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {v : α → ℝ} (hv : AEStronglyMeasurable v μ)
    (hv1 : ∀ᵐ y ∂μ, 1 ≤ v y) (r : ℝ) :
    AEStronglyMeasurable (fun y => v y ^ r) μ := by
  have hpos (s : ℝ) : 0 < max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : Continuous (fun s : ℝ => (max 1 s) ^ r) :=
    (continuous_const.max continuous_id).rpow_const (fun s => Or.inl (hpos s).ne')
  refine (hc.comp_aestronglyMeasurable hv).congr ?_
  filter_upwards [hv1] with y hy
  exact congrArg (fun s : ℝ => s ^ r) (max_eq_right hy)

/-- Assuming `hv1` and `hvM`, for every real exponent `r` the norm of `v ^ r`
is bounded by the stated maximum, including for negative exponents. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le {v M r : ℝ} (hv1 : 1 ≤ v) (hvM : v ≤ M) :
    ‖v ^ r‖ ≤ max 1 (M ^ r) := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hv1) _)]
  by_cases hr : 0 ≤ r
  · exact (Real.rpow_le_rpow (zero_le_one.trans hv1) hvM hr).trans (le_max_right _ _)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hv1 (le_of_not_ge hr)).trans
      (le_max_left _ _)

/-- Assuming the gradient has finite `L^q` norm (`hg`), and the state and
cutoff satisfy the listed measurability and bounds, the weighted gradient term
is integrable. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_gradient {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    {v phi : α → ℝ} {g : α → E} {eps M : ℝ}
    (hv : AEStronglyMeasurable v μ) (hg : MemLp g p.q μ)
    (hphi : AEStronglyMeasurable phi μ)
    (hv1 : ∀ᵐ y ∂μ, 1 ≤ v y) (hvM : ∀ᵐ y ∂μ, v y ≤ M)
    (hphi0 : ∀ᵐ y ∂μ, 0 ≤ phi y) (hphi1 : ∀ᵐ y ∂μ, phi y ≤ 1) :
    Integrable (fun y => v y ^ (eps - 1) * ‖g y‖ ^ p.val * phi y ^ p.val) μ := by
  have hi : Integrable (fun y => ‖g y‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q, ENNReal.toReal_ofReal p.pos.le] using
      hg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hw := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv hv1 (eps - 1)
  have hwb : ∀ᵐ y ∂μ, ‖v y ^ (eps - 1)‖ ≤ max 1 (M ^ (eps - 1)) := by
    filter_upwards [hv1, hvM] with y h1 hM
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le h1 hM
  have hpm := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hphi
  have hpb : ∀ᵐ y ∂μ, ‖phi y ^ p.val‖ ≤ 1 := by
    filter_upwards [hphi0, hphi1] with y h0 h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 h1 p.pos.le
  exact (hi.bdd_mul hw hwb).mul_bdd hpm hpb

/-- Assuming local energy data (`h`), the weighted gradient term is integrable
on every compactly contained cylinder under the listed state and cutoff bounds. -/
private theorem integrable_power_gradient_of_local {n : ℕ} {p : PParabolic.Exponent}
    {D U : Set (PParabolic.Space n)} {b T a c eps M : ℝ}
    {v phi : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T v g)
    (hU : IsOpen U) (hc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hba : b < a) (hac : a < c) (hcT : c < T)
    (hphi : AEStronglyMeasurable phi (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c))
    (hv1 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 1 ≤ v y)
    (hvM : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, v y ≤ M)
    (hphi0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 0 ≤ phi y)
    (hphi1 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, phi y ≤ 1) :
    Integrable (fun y => v y ^ (eps - 1) * ‖g y‖ ^ p.val * phi y ^ p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := by
  have he := h.localEnergy U hU hc hUD a c hba hac hcT
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_gradient p he.value_memLp.aestronglyMeasurable
    he.gradient_memLp hphi hv1 hvM hphi0 hphi1

/-- Assuming the weighted extended right-hand side is finite (`hR`), its
integrand is integrable, the spatial gradient has finite `L^q` norm, and the
time derivative is integrable. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_cutoff_of_finite_power_rhs {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    {v dt : α → ℝ} {d : α → E} {eps : ℝ} (heps : 0 < eps)
    (hv : AEStronglyMeasurable v μ) (hd : AEStronglyMeasurable d μ)
    (hdt : AEStronglyMeasurable dt μ) (hv1 : ∀ᵐ y ∂μ, 1 ≤ v y)
    (hR : (∫⁻ y, ENNReal.ofReal
      (v y ^ (p.val - 1 + eps) * (‖d y‖ ^ p.val + |dt y|)) ∂μ) ≠ ⊤) :
    Integrable (fun y => v y ^ (p.val - 1 + eps) * (‖d y‖ ^ p.val + |dt y|)) μ ∧
      MemLp d p.q μ ∧ Integrable dt μ := by
  have hr : 0 ≤ p.val - 1 + eps :=
    add_nonneg (sub_nonneg.mpr p.one_lt.le) heps.le
  have hvm := (Real.continuous_rpow_const hr).comp_aestronglyMeasurable hv
  have hdm := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hd.norm
  have hnonneg : ∀ᵐ y ∂μ,
      0 ≤ v y ^ (p.val - 1 + eps) * (‖d y‖ ^ p.val + |dt y|) := by
    filter_upwards [hv1] with y hy
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hvm.mul (hdm.add hdt.norm)) hnonneg).mp hR
  have hdom : ∀ᵐ y ∂μ, ‖d y‖ ^ p.val + |dt y| ≤
      v y ^ (p.val - 1 + eps) * (‖d y‖ ^ p.val + |dt y|) := by
    filter_upwards [hv1] with y hy
    exact le_mul_of_one_le_left
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
      (Real.one_le_rpow hy hr)
  have hid : Integrable (fun y => ‖d y‖ ^ p.val) μ := hi.mono' hdm (hdom.mono fun y hy => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hy)
  have hit : Integrable dt μ := hi.mono' hdt (hdom.mono fun y hy => by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)).trans hy)
  refine ⟨hi, ?_, hit⟩
  apply (integrable_norm_rpow_iff hd p.q_ne_zero p.q_lt_top.ne).mp
  simpa only [PParabolic.Exponent.q, ENNReal.toReal_ofReal p.pos.le] using hid

end Wiener.LocalEnergy.Power

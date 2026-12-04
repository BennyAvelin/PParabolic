/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy


/-! The source entropy, with its quadratic extension to negative states. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Wiener.LocalEnergy.Entropy

/-- The entropy parameter fixed by the singular exponent. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon (p : ℝ) : ℝ := (2-p)/(2*(p-1))
/-- The sublinear exponent in the entropy differential inequality. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha (p : ℝ) : ℝ := (p-1)*(1+PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon_pos {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p :=
  div_pos (sub_pos.mpr hp2) (mul_pos (by norm_num) (sub_pos.mpr hp))

private theorem alpha_eq {p : ℝ} (hp : 1 < p) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p = p/2 := by
  unfold PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon
  field_simp [ne_of_gt (sub_pos.mpr hp)]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha_mem_Ioo {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p ∈ Ioo 0 1 := by
  rw [Wiener.LocalEnergy.Entropy.alpha_eq hp]
  constructor <;> linarith

/-- Continuous bounded curvature; on negative states it is the constant `e`. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (e s : ℝ) : ℝ := e * (1 + max s 0) ^ (-1-e)
/-- The actual first derivative, defined by its curvature primitive. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (e s : ℝ) : ℝ := ∫ r in 0..s, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e r
/-- The global entropy primitive, normalized to vanish at zero. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (e s : ℝ) : ℝ := ∫ r in 0..s, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e r

private theorem curvature_of_nonneg (e : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s = e * (1+s)^(-1-e) := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature, max_eq_left hs]

private theorem curvature_of_nonpos (e : ℝ) {s : ℝ} (hs : s ≤ 0) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s = e := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature, max_eq_right hs, add_zero, Real.one_rpow, mul_one]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature (e : ℝ) : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e) := by
  apply continuous_const.mul
  exact (continuous_const.add (continuous_id.max continuous_const)).rpow_const
    (fun s => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_right s 0)))))

private theorem hasDerivAt_slope (e s : ℝ) : HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s) s := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e).intervalIntegrable 0 s)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e).aestronglyMeasurable.stronglyMeasurableAtFilter
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e).continuousAt

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope (e : ℝ) : deriv (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) = PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e := by
  funext s
  exact (Wiener.LocalEnergy.Entropy.hasDerivAt_slope e s).deriv

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_slope (e : ℝ) : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) :=
  (show Differentiable ℝ (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) from fun s => (Wiener.LocalEnergy.Entropy.hasDerivAt_slope e s).differentiableAt).continuous

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy (e s : ℝ) : HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s) s := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_slope e).intervalIntegrable 0 s)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_slope e).aestronglyMeasurable.stronglyMeasurableAtFilter
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_slope e).continuousAt

private theorem deriv_entropy (e : ℝ) : deriv (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) = PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e := by
  funext s
  exact (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy e s).deriv

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy (e : ℝ) : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) :=
  (show Differentiable ℝ (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) from fun s => (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy e s).differentiableAt).continuous

private theorem contDiff_entropy (e : ℝ) : ContDiff ℝ 2 (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) := by
  rw [show (2 : ℕ∞ω) = 1+1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy e s).differentiableAt, by simp, ?_⟩
  rw [deriv_entropy, contDiff_one_iff_deriv]
  exact ⟨fun s => (hasDerivAt_slope e s).differentiableAt,
    by rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope]; exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e⟩

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_zero (e : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e 0 = 0 := by simp only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope, intervalIntegral.integral_same]
@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_zero (e : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e 0 = 0 := by simp only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy, intervalIntegral.integral_same]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_of_nonneg (e : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s = 1 - (1+s)^(-e) := by
  have hd : ∀ r ∈ uIcc 0 s, HasDerivAt (fun r : ℝ => 1-(1+r)^(-e))
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e r) r := by
    intro r hr
    have hr0 : 0 ≤ r := (uIcc_of_le hs ▸ hr).1
    have hb : 0 < 1+r := by linarith
    convert! (hasDerivAt_const r (1 : ℝ)).sub
      (((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)).rpow_const
        (Or.inl hb.ne')) using 1
    rw [Wiener.LocalEnergy.Entropy.curvature_of_nonneg e hr0]
    dsimp
    rw [show -e-1 = -1-e by ring]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e).intervalIntegrable 0 s)
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope, add_zero, Real.one_rpow, sub_self, sub_zero] using h

private theorem entropy_eq_literal (e : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s = ∫ r in 0..s, (1-(1+r)^(-e)) := by
  apply intervalIntegral.integral_congr
  intro r hr
  exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_of_nonneg e ((uIcc_of_le hs ▸ hr).1)

private theorem slope_of_nonpos (e : ℝ) {s : ℝ} (hs : s ≤ 0) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s = e*s := by
  calc
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s = ∫ r in 0..s, e := by
      apply intervalIntegral.integral_congr
      intro r hr
      exact curvature_of_nonpos e ((uIcc_of_ge hs ▸ hr).2)
    _ = e*s := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private theorem entropy_of_nonpos (e : ℝ) {s : ℝ} (hs : s ≤ 0) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s = e*s^2/2 := by
  have h : PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s = ∫ r in 0..s, e*r := by
    apply intervalIntegral.integral_congr
    intro r hr
    exact slope_of_nonpos e ((uIcc_of_ge hs ▸ hr).2)
  rw [h]
  have hd : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r : ℝ => e*r^2/2) (e*r) r := by
    intro r _
    convert! (((hasDerivAt_id r).pow 2).const_mul e).div_const 2 using 1
    dsimp
    ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).intervalIntegrable 0 s)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature_pos {e : ℝ} (he : 0 < e) (s : ℝ) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s :=
  mul_pos he (Real.rpow_pos_of_pos (by positivity) _)

private theorem curvature_le {e : ℝ} (he : 0 ≤ e) (s : ℝ) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s ≤ e := by
  have h : (1 + max s 0)^(-1-e) ≤ (1 : ℝ) :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right s 0]) (by linarith)
  exact (mul_le_mul_of_nonneg_left h he).trans_eq (mul_one e)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_curvature_le {e : ℝ} (he : 0 ≤ e) (s : ℝ) : |PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s| ≤ e := by
  rw [abs_of_nonneg (show 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s from mul_nonneg he (Real.rpow_nonneg (by positivity) _))]
  exact Wiener.LocalEnergy.Entropy.curvature_le he s

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_nonneg {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s := by
  apply intervalIntegral.integral_nonneg hs
  intro r _
  exact mul_nonneg he (Real.rpow_nonneg (by positivity) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_le_one {e s : ℝ} (hs : 0 ≤ s) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s ≤ 1 := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_of_nonneg e hs]
  exact sub_le_self _ (Real.rpow_nonneg (by linarith) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s := by
  exact intervalIntegral.integral_nonneg hs (fun r hr => PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_nonneg he hr.1)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_le {e s : ℝ} (hs : 0 ≤ s) : PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s ≤ s := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hs
    ((PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_slope e).intervalIntegrable 0 s) ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).intervalIntegrable 0 s)
    (fun r hr => PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_le_one (e := e) hr.1)
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h

private theorem convexOn_entropy {e : ℝ} (he : 0 ≤ e) : ConvexOn ℝ univ (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e).continuousOn
    (fun s _ => (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy e s).differentiableAt.differentiableWithinAt)
  rw [deriv_entropy]
  exact (monotone_of_deriv_nonneg
    (fun s => (hasDerivAt_slope e s).differentiableAt)
    (fun s => by rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope]; exact mul_nonneg he (Real.rpow_nonneg (by positivity) _))).monotoneOn _

/-- The entropy derivative is globally C¹. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.contDiff_slope (e : ℝ) : ContDiff ℝ 1 (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) := by
  rw [contDiff_one_iff_deriv, PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope]
  exact ⟨fun s => (Wiener.LocalEnergy.Entropy.hasDerivAt_slope e s).differentiableAt, PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_curvature e⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.monotone_slope {e : ℝ} (he : 0 ≤ e) : Monotone (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) :=
  monotone_of_deriv_nonneg (fun s => (Wiener.LocalEnergy.Entropy.hasDerivAt_slope e s).differentiableAt)
    (fun s => by rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope]; exact mul_nonneg he (Real.rpow_nonneg (by positivity) _))

/-- The global derivative bound used by the nonlinear convex time chain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.lipschitzWith_slope {e : ℝ} (he : 0 ≤ e) :
    LipschitzWith ⟨e, he⟩ (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun s => (Wiener.LocalEnergy.Entropy.hasDerivAt_slope e s).differentiableAt)
  intro s
  change ‖deriv (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e) s‖ ≤ e
  rw [PParabolic.Regularity.Internal.LocalEnergy.Entropy.deriv_slope, Real.norm_eq_abs]
  exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_curvature_le he s

/-- The entropy is 1-Lipschitz on the nonnegative half-line. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_entropy_sub_le {e s t : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s - PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e t| ≤ |s-t| := by
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) (f' := PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e)
    (fun r _ => (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy e r).hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_nonneg he hr)]
      exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_le_one hr) ht hs
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- The lower linear estimate uses a constant fixed solely by the entropy parameter. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.exists_entropy_linear_lower {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s/2-C ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s := by
  have hlim : Tendsto (fun s : ℝ => (1+s)^(-e)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hev : ∀ᶠ s : ℝ in atTop, (1+s)^(-e) ≤ 1/2 :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono
      (fun _ h => h.le)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  let a : ℝ := max R 0
  have ha0 : 0 ≤ a := le_max_right R 0
  have hRa : R ≤ a := le_max_left R 0
  refine ⟨a/2, by positivity, fun s hs => ?_⟩
  by_cases has : s ≤ a
  · exact (by linarith : s/2-a/2 ≤ 0).trans (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he.le hs)
  · have has : a ≤ s := le_of_not_ge has
    have hder : ∀ r ∈ interior (Ici a), 1/2 ≤ deriv (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e) r := by
      intro r hr
      have har : a ≤ r := interior_subset hr
      rw [Wiener.LocalEnergy.Entropy.deriv_entropy, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_of_nonneg e (ha0.trans har)]
      linarith only [hR r (hRa.trans har)]
    have h := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e).continuousOn
      (fun r _ => (PParabolic.Regularity.Internal.LocalEnergy.Entropy.hasDerivAt_entropy e r).differentiableAt.differentiableWithinAt)
      hder a (le_refl a) s has has
    linarith only [h, PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he.le ha0]

/-- Exact scalar quotient bound appearing before the cutoff Holder step. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_quotient_le {e p s : ℝ} (he : 0 < e) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    |PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s|^p / (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s)^(p-1) ≤
      e^(1-p) * (1+s)^((p-1)*(1+e)) := by
  have hb : 0 < 1+s := by linarith
  have hcurv := PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature_pos he s
  have hnum : |PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s|^p ≤ 1 := by
    rw [abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_nonneg he.le hs)]
    exact Real.rpow_le_one (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_nonneg he.le hs) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope_le_one hs) hp
  calc
    |PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e s|^p / (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s)^(p-1) ≤ 1 / (PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e s)^(p-1) :=
      div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hcurv.le _)
    _ = e^(1-p) * (1+s)^((p-1)*(1+e)) := by
      rw [Wiener.LocalEnergy.Entropy.curvature_of_nonneg e hs, Real.mul_rpow he.le (Real.rpow_nonneg hb.le _),
        ← Real.rpow_mul hb.le, one_div, mul_inv, ← Real.rpow_neg he.le,
        ← Real.rpow_neg hb.le]
      congr 1 <;> congr 1 <;> ring

end Wiener.LocalEnergy.Entropy
end

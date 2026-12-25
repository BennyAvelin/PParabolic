/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Monotone.VectorSuperposition
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PParabolic.Equation.Operator.MintyIdentification
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Generic norm bounds for time-dependent vector fluxes. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

private theorem norm_power_class {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    (u : Lp E p.q μ) :
    ∃ (m : MemLp (fun x => ‖u x‖ ^ (p.val - 1)) p.dual.q μ),
      ‖m.toLp (fun x => ‖u x‖ ^ (p.val - 1))‖ = ‖u‖ ^ (p.val - 1) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hm := (Lp.memLp u).norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hm
  have hexp : p.q / ENNReal.ofReal r = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [hexp] at hm
  refine ⟨hm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable u) hr]
  have heq : p.dual.q * ENNReal.ofReal r = p.q := by
    rw [← hexp]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [heq, ← ENNReal.toReal_rpow, ← Lp.norm_def]

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.vectorNemytskii_norm_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤
      |C| * (‖hg.toLp g‖ + ‖u‖ ^ (p.val - 1)) := by
  obtain ⟨hp, hpNorm⟩ := Wiener.Existence.Rothe.norm_power_class p u
  let a := hg.norm.toLp (fun x => ‖g x‖)
  let b := hp.toLp (fun x => ‖u x‖ ^ (p.val - 1))
  have haNorm : ‖a‖ = ‖hg.toLp g‖ := by
    calc
      ‖a‖ = (eLpNorm (fun x => ‖g x‖) p.dual.q μ).toReal := Lp.norm_toLp _ _
      _ = (eLpNorm g p.dual.q μ).toReal := by rw [eLpNorm_norm _ hg.aestronglyMeasurable]
      _ = ‖hg.toLp g‖ := (Lp.norm_toLp g hg).symm
  have hcmp : ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤ |C| * ‖a + b‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG u,
      hg.norm.coeFn_toLp, hp.coeFn_toLp, Lp.coeFn_add a b, hG] with
        x hn ha hb hab hx
    change (a+b) x = a x + b x at hab
    rw [hn, hab, ha, hb]
    have hn0 : 0 ≤ ‖g x‖ + ‖u x‖ ^ (p.val - 1) := by positivity
    have h0 := (hx (u x)).trans (le_abs_self _)
    rw [abs_mul] at h0
    have h1 : |g x + ‖u x‖ ^ (p.val - 1)| ≤
        ‖g x‖ + ‖u x‖ ^ (p.val - 1) := by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
        abs_add_le (g x) (‖u x‖ ^ (p.val - 1))
    rw [Real.norm_eq_abs, abs_of_nonneg hn0]
    exact h0.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  calc
    _ ≤ |C| * ‖a+b‖ := hcmp
    _ ≤ |C| * (‖a‖ + ‖b‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le a b) (abs_nonneg C)
    _ = _ := by rw [haNorm, hpNorm]

end Wiener.Existence.Rothe
end

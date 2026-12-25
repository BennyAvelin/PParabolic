/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.Translations
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Strong convergence of the actual nonlinear physical test gradients under
source time translation. No gradient convergence is a source premise. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_memLp_global {n : ℕ} {r : ℝ≥0∞}
    {v : PParabolic.Space n × ℝ → ℝ} (hv : MemLp v r volume)
    {q : PParabolic.Space n × ℝ → ℝ} (hq : Continuous q) (hcq : HasCompactSupport q)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ s, |deriv N s| ≤ A) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue q N v) r volume := by
  have hd (s : ℝ) : deriv (fun s => N s-N 0) s = deriv N s :=
    ((hN.differentiable (by norm_num) s).hasDerivAt.sub_const (N 0)).deriv
  have hNm : MemLp (fun y => N (v y)-N 0) r volume :=
    PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hv (hN.sub contDiff_const) (sub_self _)
      (by simpa only [hd] using hA)
  have hqtop : MemLp q ∞ volume := hq.memLp_of_hasCompactSupport hcq
  have hqm : MemLp q r volume := hq.memLp_of_hasCompactSupport hcq
  have hm : MemLp (fun y => q y*(N (v y)-N 0)) r volume := hqtop.mul hNm
  convert hm.add (hqm.const_mul (N 0)) using 1
  funext y
  dsimp only [Pi.add_apply, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue]
  ring

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul {α X Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {μ : Measure α} {p : ℝ≥0∞}
    {f : ℕ → α → X} {g : ℕ → α → Y} {C : ℝ}
    (hg : Tendsto (fun k => eLpNorm (g k) p μ) atTop (𝓝 0))
    (hb : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ C*‖g k x‖)
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) :
    Tendsto (fun k => eLpNorm (f k) p μ) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hg
    (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ht) (fun _ => zero_le)
  exact fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf k) (hb k) p

/-- Compact C1 localization constructs the actual global physical gradient
class, preserving a possibly nonzero N(0) term. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_memLp_global {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : MemLp v p.q volume) (hg : MemLp g p.q volume)
    {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ r, |deriv N r| ≤ A) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N v g) p.q volume := by
  have hqtop : MemLp q ∞ volume := hq.continuous.memLp_of_hasCompactSupport hcq
  have hdqtop := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hq hcq ∞ volume
  have hdq := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hq hcq p.q volume
  have hmain := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.aestronglyMeasurable hg hN hA
  have hNm : MemLp (fun y => N (v y)-N 0) p.q volume := by
    have hd (r : ℝ) : deriv (fun r => N r-N 0) r = deriv N r :=
      ((hN.differentiable (by norm_num) r).hasDerivAt.sub_const (N 0)).deriv
    exact PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound hv (hN.sub contDiff_const) (sub_self _)
      (by simpa only [hd] using hA)
  have h₁ : MemLp (fun y => q y • (deriv N (v y) • g y)) p.q volume := hqtop.smul hmain
  have h₂ : MemLp (fun y => (N (v y)-N 0) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) p.q volume :=
    hNm.smul hdqtop
  convert h₁.add (h₂.add (hdq.const_smul (𝕜 := ℝ) (N 0))) using 1
  funext y
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, Pi.add_apply, Pi.smul_apply, smul_smul, sub_smul]
  abel

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_nonlinearGradient_timeTranslate {n : ℕ} (p : PParabolic.Exponent)
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : MemLp v p.q volume) (hg : MemLp g p.q volume)
    {q : PParabolic.Space n × ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ r, |deriv N r| ≤ A)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun y =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) g) y -
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N v g y) p.q volume) atTop (𝓝 0) := by
  have hvt := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_timeTranslate_sub p hv).comp hs
  have hgt := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_timeTranslate_sub p hg).comp hs
  have hvs (k : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p hv (s k)
  have hgs (k : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p hg (s k)
  have hpt := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    (fun k => (hvs k).aestronglyMeasurable) hv.aestronglyMeasurable hgs hg hvt hgt hN hA
  obtain ⟨C, hC⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
  obtain ⟨B, hB⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hq).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcq).norm
  have hderc := hN.continuous_deriv (by norm_num)
  have h₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hpt (C := C)
    (f := fun k y => q y • (deriv N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y) • PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) g y -
      deriv N (v y) • g y)) (fun k => Eventually.of_forall fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC (mem_range_self y)) (norm_nonneg _))
    (fun k => hq.continuous.aestronglyMeasurable.smul
      (((hderc.comp_aestronglyMeasurable (hvs k).aestronglyMeasurable).smul (hgs k).aestronglyMeasurable).sub
        ((hderc.comp_aestronglyMeasurable hv.aestronglyMeasurable).smul hg.aestronglyMeasurable)))
  have hA0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have h₂ : Tendsto (fun k => eLpNorm (fun y =>
      (N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y)-N (v y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) p.q volume)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hvt (C := A*B)
    · intro k
      filter_upwards with y
      have hLip := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hA).dist_le_mul
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y) (v y)
      have hLip' : ‖N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y)-N (v y)‖ ≤
          A*‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ hA0] using hLip
      rw [norm_smul]
      calc
        _ ≤ (A*‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y‖)*B :=
          mul_le_mul hLip' (hB (mem_range_self y)) (norm_nonneg _)
            (mul_nonneg hA0 (norm_nonneg _))
        _ = (A*B)*‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y-v y‖ := by ring
    · intro k
      exact ((hN.continuous.comp_aestronglyMeasurable (hvs k).aestronglyMeasurable).sub
        (hN.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)).smul
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hq).aestronglyMeasurable
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using h₁.add h₂) (fun _ => zero_le)
  intro k
  dsimp only
  have heq : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) g) y - PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient q N v g y) = fun y =>
      q y • (deriv N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y) • PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) g y -
        deriv N (v y) • g y) +
      (N (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate (s k) v y)-N (v y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y := by
    funext y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient, mul_smul, smul_sub, sub_smul]
    abel
  rw [heq]
  exact eLpNorm_add_le Fact.out

end Wiener.LocalEnergy.Weak.Renormalized

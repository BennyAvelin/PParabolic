/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.MixedSupport
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Family
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.BoundedSpatial
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_smooth_radial_cutoff_sequence (n : ℕ) :
    ∃ (χ : ℕ → PParabolic.Space n → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k) ∧ HasCompactSupport (χ k) ∧
        (∀ x, χ k x ∈ Icc 0 1) ∧
        (∀ x, ‖fderiv ℝ (χ k) x‖ ≤ C/((k:ℝ)+1))) ∧
      (∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
      (∀ x, Tendsto (fun k => fderiv ℝ (χ k) x) atTop (𝓝 0)) := by
  obtain ⟨θ,hθ,hcθ,_hsθ,hθ01,hθ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (isCompact_closedBall (0 : PParabolic.Space n) 1) (Metric.isOpen_ball (x := (0 : PParabolic.Space n)) (ε := 2)) (by
      intro x hx
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num)))
  have hdθ : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := hdθ.norm.bddAbove_range_of_hasCompactSupport (hcθ.fderiv ℝ).norm
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ θ 0)).trans (hC (mem_range_self 0))
  let r : ℕ → ℝ := fun k => ((k:ℝ)+1)⁻¹
  have hr0 (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let χ : ℕ → PParabolic.Space n → ℝ := fun k x => θ (r k • x)
  have hχd (k : ℕ) (x : PParabolic.Space n) :
      fderiv ℝ (χ k) x = (fderiv ℝ θ (r k • x)).comp (r k • ContinuousLinearMap.id ℝ (PParabolic.Space n)) := by
    have he := ((hθ.differentiable (by norm_num)) (r k • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (r k))
    exact he.fderiv
  have hdBound (k : ℕ) (x : PParabolic.Space n) : ‖fderiv ℝ (χ k) x‖ ≤ C/((k:ℝ)+1) := by
    rw [hχd]
    calc
      _ ≤ ‖fderiv ℝ θ (r k • x)‖*‖r k • ContinuousLinearMap.id ℝ (PParabolic.Space n)‖ := opNorm_comp_le _ _
      _ ≤ C*(r k) := by
        apply mul_le_mul (hC (mem_range_self _)) ?_ (norm_nonneg _) hC0
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr0 k)]
        exact mul_le_of_le_one_right (hr0 k).le (norm_id_le (𝕜 := ℝ) (E := PParabolic.Space n))
      _ = _ := by rw [div_eq_mul_inv]
  refine ⟨χ,C,hC0,?_,?_,?_⟩
  · intro k
    refine ⟨hθ.comp (contDiff_id.const_smul (r k)),?_,fun x => hθ01 _,hdBound k⟩
    exact hcθ.comp_homeomorph (Homeomorph.smulOfNeZero (r k) (hr0 k).ne')
  · intro x
    have hr : Tendsto r atTop (𝓝 0) := by
      simpa only [r,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0))
    have htx : Tendsto (fun k => r k • x) atTop (𝓝 (0 : PParabolic.Space n)) := by simpa only [zero_smul] using hr.smul_const x
    have ht := (hθ.continuous.tendsto (0 : PParabolic.Space n)).comp htx
    have hθ0 : θ 0 = 1 := hθ1.self_of_nhdsSet 0 (by simp only [Metric.mem_closedBall,dist_self]; norm_num)
    simpa only [χ,Function.comp_def,hθ0] using ht
  · intro x
    have ht : Tendsto (fun k : ℕ => C/((k:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [mul_zero,div_eq_mul_inv,one_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => norm_nonneg _) (fun k => hdBound k x))

theorem _root_.PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_cutoff_mul_sub {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    {χ : ℕ → α → ℝ} (hχ : ∀ k, AEStronglyMeasurable (χ k) μ)
    (hχ01 : ∀ k x, χ k x ∈ Icc 0 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun k => χ k x) atTop (𝓝 1))
    {f : α → X} (hf : MemLp f q μ) :
    Tendsto (fun k => eLpNorm (fun x => χ k x • f x-f x) q μ) atTop (𝓝 0) := by
  apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    hq0 hqtop (fun k => (hχ k).smul hf.aestronglyMeasurable) hf hf
  · intro k
    exact Eventually.of_forall fun x => by
      change ‖χ k x • f x‖ ≤ ‖f x‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ01 k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 k x).2
  · filter_upwards [hχlim] with x hx
    change Tendsto (fun k => χ k x • f x) atTop (𝓝 (f x))
    simpa only [one_smul] using hx.smul_const (f x)

theorem _root_.PParabolic.FunctionSpaces.Internal.smoothSpatialGradient_mul {n : ℕ} {a b : PParabolic.Space n → ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (a*b) x = a x • PParabolic.FunctionSpaces.smoothSpatialGradient b x+b x • PParabolic.FunctionSpaces.smoothSpatialGradient a x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (a*b) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [fderiv_mul (ha x) (hb x)]
  rfl

end Wiener
end

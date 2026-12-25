/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.SourceLpAverages
public import PParabolic.Comparison.DifferenceEnergy.SourcePrimitive
public import PParabolic.Comparison.DifferenceEnergy.NonlinearTest
public import PParabolic.Equation.Weak.Renormalized.GradientLimits
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Literal zero extension of the physical source nonlinear test gradient. -/
@[expose] def _root_.PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient {n : ℕ} (b T ell : ℝ) (eta : ℝ → ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  (univ ×ˢ Ioo b T).indicator (fun y => (ell*(ell-1)*eta y.2*(w y)^(ell-2)) • g y)

/-- The ACTUAL moving physical nonlinear gradient is in product Lp and
converges strongly from original memberships and bounded difference alone. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.moving_power_gradient_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ) (heta : Continuous eta)
    (hc : HasCompactSupport eta) {s : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (hst : Tendsto s atTop (𝓝 0)) :
    (∀ k, MemLp (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta w g) p.q ((volume.restrict D).prod volume)) ∧
    MemLp (PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta w g) p.q ((volume.restrict D).prod volume) ∧
    Tendsto (fun k => eLpNorm (fun y => PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta w g y -
      PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta w g y) p.q ((volume.restrict D).prod volume)) atTop (𝓝 0) := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let f := (univ ×ˢ Ioo b T).indicator w
  let G := (univ ×ˢ Ioo b T).indicator g
  let fs : ℕ → PParabolic.Space n × ℝ → ℝ := fun k y => PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => f (y.1,r)) y.2
  let Gs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k y => PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => G (y.1,r)) y.2
  have hf : MemLp f p.q μ := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q w hw
  have hG : MemLp G p.q μ := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q g hg
  have hfs (k : ℕ) : MemLp (fs k) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage _ p hf (hs k)
  have hGs (k : ℕ) : MemLp (Gs k) p.q μ := PParabolic.Comparison.Internal.memLp_vector_average _ p hG (hs k)
  have hfb : ∀ᵐ y ∂μ, 0 ≤ f y ∧ f y ≤ max 1 M := PParabolic.Comparison.Internal.source_time_extension_range D b T M w hb
  have hfsb (k : ℕ) : ∀ᵐ y ∂μ, 0 ≤ fs k y ∧ fs k y ≤ max 1 M :=
    PParabolic.Comparison.Internal.ae_product_range_of_sections _ _ (hfs k).aestronglyMeasurable
      (Eventually.of_forall (PParabolic.Comparison.Internal.raw_moving_average_range (volume.restrict D) f hf.aestronglyMeasurable (max 1 M) hfb (hs k)))
  obtain ⟨F,hF,hF0,⟨C,hC⟩,hFeq⟩ := PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension (ell-1) (max 1 M) (by linarith)
  let Hs := fun k y => deriv F (fs k y) • Gs k y
  let H := fun y => deriv F (f y) • G y
  have hHs (k : ℕ) : MemLp (Hs k) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (hfs k).aestronglyMeasurable (hGs k) hF hC
  have hH : MemLp H p.q μ := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hf.aestronglyMeasurable hG hF hC
  have hHt : Tendsto (fun k => eLpNorm (fun y => Hs k y-H y) p.q μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p (fun k => (hfs k).aestronglyMeasurable) hf.aestronglyMeasurable hGs hG
      (PParabolic.Comparison.Internal.tendsto_source_scalar_average p D b T w hw hs hst)
      (PParabolic.Comparison.Internal.tendsto_source_vector_average p D b T g hg hs hst) hF hC
  obtain ⟨B,hB⟩ := heta.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let e := fun y : PParabolic.Space n × ℝ => ell*eta y.2
  have heb : ∀ᵐ y ∂μ, ‖e y‖ ≤ |ell| *max 1 B := Eventually.of_forall fun y => by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hB (mem_range_self y.2)).trans (le_max_right _ _)) (abs_nonneg ell)
  have hem : MemLp e ∞ μ := memLp_top_of_bound
    ((heta.comp continuous_snd).aestronglyMeasurable.const_mul ell) _ heb
  let Ws := fun k y => e y • Hs k y
  let W := fun y => e y • H y
  have hWs (k : ℕ) : MemLp (Ws k) p.q μ := hem.smul (hHs k)
  have hW : MemLp W p.q μ := hem.smul hH
  have hWt : Tendsto (fun k => eLpNorm (fun y => Ws k y-W y) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hHt (C := |ell| *max 1 B)
    intro k
    filter_upwards [heb] with y hy
    dsimp only [Ws,W]
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    exact fun k => ((hWs k).sub hW).aestronglyMeasurable
  have heqs (k : ℕ) : Ws k =ᵐ[μ] PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta w g := by
    filter_upwards [hfsb k] with y hy
    dsimp only [Ws,e,Hs]
    rw [(hFeq (fs k y) hy).2,show ell-1-1=ell-2 by ring,smul_smul]
    apply congrArg (fun c : ℝ => c • Gs k y)
    change ell*eta y.2*((ell-1)*(fs k y)^(ell-2)) = ell*(ell-1)*eta y.2*(fs k y)^(ell-2)
    ring
  have heq : W =ᵐ[μ] PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta w g := by
    filter_upwards [hfb] with y hy
    dsimp only [W,e,H]
    rw [(hFeq (f y) hy).2,show ell-1-1=ell-2 by ring,smul_smul]
    by_cases hyt : y ∈ univ ×ˢ Ioo b T
    · dsimp only [f,G,PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient]
      rw [indicator_of_mem hyt,indicator_of_mem hyt,indicator_of_mem hyt]
      apply congrArg (fun c : ℝ => c • g y)
      ring
    · dsimp only [G,PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient]
      rw [indicator_of_notMem hyt,indicator_of_notMem hyt,smul_zero]
  refine ⟨fun k => (hWs k).ae_eq (heqs k),hW.ae_eq heq,?_⟩
  exact hWt.congr (fun k => eLpNorm_congr_ae ((heqs k).sub heq))
end Wiener.Necessity

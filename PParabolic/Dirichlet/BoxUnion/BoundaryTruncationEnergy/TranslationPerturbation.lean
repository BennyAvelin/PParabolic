/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- A first-order cutoff error preserves strong convergence of translated tests. -/
private theorem dd36_graph_translation_of_first_order_error
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (p : PParabolic.Exponent)
    {l : Filter ι} {h : ι → ℝ} (ht : Tendsto h l (𝓝 0))
    (R A G : ι → α → X) (w g : α → X)
    (hR : ∀ i, MemLp (R i) p.q μ) (hA : ∀ i, MemLp (A i) p.q μ)
    (hG : ∀ i, MemLp (G i) p.q μ) (hw : MemLp w p.q μ) (hg : MemLp g p.q μ)
    (hAconv : Tendsto (fun i => eLpNorm (A i - w) p.q μ) l (𝓝 0))
    (hGconv : Tendsto (fun i => eLpNorm (G i - g) p.q μ) l (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C)
    (herr : ∀ i, ∀ᵐ x ∂μ, ‖R i x - A i x‖ ≤ (C * |h i|) * ‖G i x‖) :
    Tendsto (fun i => eLpNorm (R i - w) p.q μ) l (𝓝 0) := by
  have hnorm := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG g hg).2 hGconv).norm
  have hGlim : Tendsto (fun i => eLpNorm (G i) p.q μ) l (𝓝 (eLpNorm g p.q μ)) := by
    have hx := ENNReal.tendsto_ofReal hnorm
    simpa only [Lp.norm_toLp, ENNReal.ofReal_toReal (hg.eLpNorm_ne_top),
      ENNReal.ofReal_toReal ((hG _).eLpNorm_ne_top)] using hx
  have hc : Tendsto (fun i => ENNReal.ofReal (C * |h i|)) l (𝓝 0) := by
    simpa only [abs_zero, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (ht.abs.const_mul C)
  have hm : Tendsto (fun i => ENNReal.ofReal (C * |h i|) * eLpNorm (G i) p.q μ)
      l (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (ENNReal.tendsto_mul (Or.inr hg.eLpNorm_ne_top)
      (Or.inr ENNReal.zero_ne_top)).comp (hc.prodMk_nhds hGlim)
  have he : Tendsto (fun i => eLpNorm (R i - A i) p.q μ) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => bot_le)
    intro i
    have heq : eLpNorm ((C * |h i|) • G i) p.q μ =
        ENNReal.ofReal (C * |h i|) * eLpNorm (G i) p.q μ := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hC (abs_nonneg _))]
    change eLpNorm (R i - A i) p.q μ ≤ ENNReal.ofReal (C * |h i|) * eLpNorm (G i) p.q μ
    rw [← heq]
    apply eLpNorm_mono_ae
    filter_upwards [herr i] with x hx
    simpa only [Pi.sub_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC (abs_nonneg _))] using hx
  have hsum := he.add hAconv
  have hle : ∀ i, eLpNorm (R i - w) p.q μ ≤
      eLpNorm (R i - A i) p.q μ + eLpNorm (A i - w) p.q μ := by
    intro i
    have hs := eLpNorm_add_le ((hR i).sub (hA i)).aestronglyMeasurable
      ((hA i).sub hw).aestronglyMeasurable p.q_one_lt.le
    convert hs using 1
    congr 1
    funext x
    simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hsum) (fun _ => bot_le)
    hle

/-- Translation continuity transfers from a source path to any fixed-cutoff
endpoint family with the stated first-order multiplier estimate. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_cutoff_graph_limit_of_error
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T ρ : ℝ} (hρ : 0 < ρ) (p : PParabolic.Exponent)
    {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hs : ∀ i, h i < ρ) (ht : Tendsto h l (𝓝 0))
    (w g : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (R : ι → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → X)
    (hR : ∀ i, MemLp (R i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))
    (C : ℝ) (hC : 0 ≤ C)
    (herr : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
      ‖R i t - PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) w t‖ ≤
        (C * |h i|) * ‖PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) g t‖) :
    Tendsto (fun i => eLpNorm (R i - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) l (𝓝 0) := by
  apply Wiener.Resolutivity.Dirichlet.dd36_graph_translation_of_first_order_error p ht R
    (fun i => PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) w)
    (fun i => PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) g)
    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g)
    hR (fun i => PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hρ hw (hh i) (hs i))
    (fun i => PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hρ hg (hh i) (hs i))
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hw) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hg)
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub p hρ hw hh hs ht)
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub p hρ hg hh hs ht) C hC herr

end Wiener.Resolutivity.Dirichlet
end

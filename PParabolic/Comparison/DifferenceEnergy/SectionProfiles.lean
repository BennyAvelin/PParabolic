/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.SourceLpAverages
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- A raw time-supported product Lp field supplies its genuine whole-line
spatial-class profile, without a finite spatial measure premise. -/
theorem _root_.PParabolic.Comparison.Internal.exists_supported_global_Lp_profile {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ) (w : PParabolic.Space n × ℝ → E)
    (hw : MemLp w p.q ((volume.restrict D).prod volume))
    (hzero : ∀ x t, t ∉ Ioo b T → w (x,t) = 0) :
    ∃ F : ℝ → Lp E p.q (volume.restrict D), MemLp F p.q volume ∧
      ∀ᵐ t ∂volume, (F t : PParabolic.Space n → E) =ᵐ[volume.restrict D] fun x => w (x,t) := by
  have hr : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    hw.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  obtain ⟨F,hF,hs⟩ := PParabolic.Comparison.Internal.exists_source_global_Lp_profile p D b T w hr
  refine ⟨F,hF,?_⟩
  have he (x : PParabolic.Space n) (t : ℝ) : (univ ×ˢ Ioo b T).indicator w (x,t) = w (x,t) := by
    by_cases ht : t ∈ Ioo b T
    · exact indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo b T from ⟨mem_univ _,ht⟩) w
    · rw [indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hx => ht hx.2),hzero x t ht]
  filter_upwards [hs] with t ht
  simpa only [he] using ht

/-- Actual strong raw product convergence transfers to the genuine
Bochner classes through the exact section norm identity. -/
theorem _root_.PParabolic.Comparison.Internal.tendsto_profile_classes_of_raw {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) [SigmaFinite μ]
    (p : PParabolic.Exponent) {ws : ℕ → α × ℝ → E} {w : α × ℝ → E}
    {Fs : ℕ → ℝ → Lp E p.q μ} {F : ℝ → Lp E p.q μ}
    (hws : ∀ k, MemLp (ws k) p.q (μ.prod volume)) (hw : MemLp w p.q (μ.prod volume))
    (hFs : ∀ k, MemLp (Fs k) p.q volume) (hF : MemLp F p.q volume)
    (hss : ∀ k, ∀ᵐ t ∂volume, (Fs k t : α → E) =ᵐ[μ] fun x => ws k (x,t))
    (hsec : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => w (x,t))
    (ht : Tendsto (fun k => eLpNorm (fun y => ws k y-w y) p.q (μ.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun k => (hFs k).toLp (Fs k)) atTop (𝓝 (hF.toLp F)) := by
  have heq (k : ℕ) : ‖(hFs k).toLp (Fs k)-hF.toLp F‖ =
      (eLpNorm (fun y => ws k y-w y) p.q (μ.prod volume)).toReal := by
    rw [← MemLp.toLp_sub]
    have hn := PParabolic.Comparison.Internal.norm_toLp_sections μ p ((hws k).sub hw) ((hFs k).sub hF) (by
      filter_upwards [hss k,hsec] with t hs0 h0
      exact (Lp.coeFn_sub _ _).trans (hs0.sub h0))
    exact hn.symm.trans (Lp.norm_toLp _ _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr := (ENNReal.tendsto_toReal_zero_iff (fun k => ((hws k).sub hw).eLpNorm_ne_top)).mpr ht
  exact hr.congr' (Eventually.of_forall fun k => (heq k).symm)
end Wiener

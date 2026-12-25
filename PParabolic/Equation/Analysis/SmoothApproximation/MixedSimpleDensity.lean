/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.CompactL1Control
public import PParabolic.Equation.Weak.RawEnergyAdapters
public import PParabolic.Equation.Analysis.SmoothApproximation.MeasurableSpatialCore
public import PParabolic.Equation.Weak.DifferenceTruncation
public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.RadialCutoffs
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.exists_simple_simultaneous_Lp_L1_approximation_in_closure
    {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace.SeparableSpace F]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (A : Set (E × F)) (hA0 : (0 : E × F) ∈ A)
    (f : α → E × F) (hf : AEStronglyMeasurable f μ)
    (hfp : MemLp (fun t => (f t).1) p.q μ) (hf1 : MemLp (fun t => (f t).2) 1 μ)
    (hA : ∀ᵐ t ∂μ, f t ∈ closure A) :
    ∃ s : ℕ → SimpleFunc α (E × F), (∀ k t, s k t ∈ A) ∧
      Tendsto (fun k => eLpNorm (fun t => (s k t).1-(f t).1) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t => (s k t).2-(f t).2) 1 μ) atTop (𝓝 0) := by
  classical
  let g := hf.mk f
  have hgm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have heq : f =ᵐ[μ] g := hf.ae_eq_mk
  have hgp : MemLp (fun t => (g t).1) p.q μ := hfp.ae_eq (heq.fun_comp Prod.fst)
  have hg1 : MemLp (fun t => (g t).2) 1 μ := hf1.ae_eq (heq.fun_comp Prod.snd)
  let B (k : ℕ) := {t | ‖g t‖ ≤ (k:ℝ)+1}
  have hB (k : ℕ) : MeasurableSet (B k) := measurableSet_le hgm.norm.measurable measurable_const
  let u : ℕ → α → E × F := fun k => (B k).indicator g
  have hum (k : ℕ) : StronglyMeasurable (u k) := hgm.indicator (hB k)
  have hub (k : ℕ) (t : α) : ‖u k t‖ ≤ (k:ℝ)+1 := by
    by_cases ht : t ∈ B k
    · simpa only [u,indicator_of_mem ht] using (show ‖g t‖ ≤ (k:ℝ)+1 from ht)
    · simp only [u,indicator_of_notMem ht,norm_zero]
      positivity
  have hup (k : ℕ) : MemLp (u k) p.q μ := MemLp.of_bound (hum k).aestronglyMeasurable
    ((k:ℝ)+1) (Eventually.of_forall (hub k))
  have huA (k : ℕ) : ∀ᵐ t ∂μ, u k t ∈ closure A := by
    filter_upwards [hA,heq] with t ht he
    by_cases htB : t ∈ B k
    · change (B k).indicator g t ∈ closure A
      rw [indicator_of_mem htB,← he]
      exact ht
    · change (B k).indicator g t ∈ closure A
      rw [indicator_of_notMem htB]
      exact subset_closure hA0
  have huLim (t : α) : ∀ᶠ k in atTop, u k t = g t := by
    obtain ⟨N,hN⟩ := exists_nat_gt ‖g t‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    exact indicator_of_mem (show t ∈ B k by dsimp [B]; linarith only [hN,hNk]) g
  have huBound1 (k : ℕ) (t : α) : ‖(u k t).1‖ ≤ ‖(g t).1‖ := by
    by_cases ht : t ∈ B k
    · simp only [u,indicator_of_mem ht,le_refl]
    · simp only [u,indicator_of_notMem ht,Prod.fst_zero,norm_zero]; exact norm_nonneg _
  have huBound2 (k : ℕ) (t : α) : ‖(u k t).2‖ ≤ ‖(g t).2‖ := by
    by_cases ht : t ∈ B k
    · simp only [u,indicator_of_mem ht,le_refl]
    · simp only [u,indicator_of_notMem ht,Prod.snd_zero,norm_zero]; exact norm_nonneg _
  have huP : Tendsto (fun k => eLpNorm (fun t => (u k t).1-(g t).1) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' p.q_lt_top.ne
      (fun k => (hum k).fst.aestronglyMeasurable) hgp hgp
      (fun k => Eventually.of_forall (huBound1 k))
    exact Eventually.of_forall (fun t => tendsto_const_nhds.congr'
      ((huLim t).mono (fun _ he => congrArg Prod.fst he.symm)))
  have huOne : Tendsto (fun k => eLpNorm (fun t => (u k t).2-(g t).2) 1 μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (by simp : (1 : ℝ≥0∞) ≠ 0) ENNReal.one_ne_top
      (fun k => (hum k).snd.aestronglyMeasurable) hg1 hg1
      (fun k => Eventually.of_forall (huBound2 k))
    exact Eventually.of_forall (fun t => tendsto_const_nhds.congr'
      ((huLim t).mono (fun _ he => congrArg Prod.snd he.symm)))
  choose S hSp hSA hS using fun k => PParabolic.Equation.Internal.exists_simple_approximation_in_closure μ p A hA0 (u k) (hup k) (huA k)
  have hS1 (k : ℕ) : Tendsto (fun j => eLpNorm (fun t => S k j t-u k t) 1 μ) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent μ p (fun j => S k j) (u k)
      (hSp k) (hup k) (hS k)
  let ε : ℕ → ℝ≥0∞ := fun k => (↑(k+1) : ℝ≥0∞)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hchoice (k : ℕ) : ∃ j, eLpNorm (fun t => S k j t-u k t) p.q μ < ε k ∧
      eLpNorm (fun t => S k j t-u k t) 1 μ < ε k := by
    have hp : 0 < ε k := by
      dsimp only [ε]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k+1))
    exact (((hS k).eventually_lt_const hp).and ((hS1 k).eventually_lt_const hp)).exists
  choose j hjp hj1 using hchoice
  let s := fun k => S k (j k)
  refine ⟨s,fun k t => hSA k (j k) t,?_,?_⟩
  · have ht : Tendsto (fun k => eLpNorm (fun t => (s k t).1-(g t).1) p.q μ) atTop (𝓝 0) := by
      apply PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error (show 1 ≤ p.q from Fact.out) hε
        (fun k => ((hSp k (j k)).aestronglyMeasurable.fst.sub (hum k).fst.aestronglyMeasurable))
        (fun k => (hum k).fst.aestronglyMeasurable.sub hgp.aestronglyMeasurable) ?_ huP
      intro k
      exact (eLpNorm_mono ((hSp k (j k)).aestronglyMeasurable.fst.sub (hum k).fst.aestronglyMeasurable)
        (fun t => norm_fst_le (s k t-u k t))).trans (hjp k).le
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (heq.fun_comp Prod.fst).symm)
  · have ht : Tendsto (fun k => eLpNorm (fun t => (s k t).2-(g t).2) 1 μ) atTop (𝓝 0) := by
      apply PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error le_rfl hε
        (fun k => ((hSp k (j k)).aestronglyMeasurable.snd.sub (hum k).snd.aestronglyMeasurable))
        (fun k => (hum k).snd.aestronglyMeasurable.sub hg1.aestronglyMeasurable) ?_ huOne
      intro k
      exact (eLpNorm_mono ((hSp k (j k)).aestronglyMeasurable.snd.sub (hum k).snd.aestronglyMeasurable)
        (fun t => norm_snd_le (s k t-u k t))).trans (hj1 k).le
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (heq.fun_comp Prod.snd).symm)

end Wiener
end

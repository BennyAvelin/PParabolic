/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Equation.Weak.Renormalized.StateBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReflectedPower
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.IntervalInvariance
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Equation.Weak.Testing.Steklov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PParabolic.Regularity.Power.Young
import PParabolic.Regularity.Entropy.Calculus.ODE
import PParabolic.Regularity.Power.Integrability
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)
local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)
local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

private theorem cold_restrict_integral_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (hst : s ⊆ t) (f : α → ℝ) :
    (∫ x in s, f x ∂μ.restrict t) = ∫ x in s, f x ∂μ := by
  rw [Measure.restrict_restrict hs,inter_eq_left.mpr hst]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_upper_window_limit {n : ℕ} {E : Set (PParabolic.Space n)}
    (hE : MeasurableSet E) {a b c : ℝ} (hac : a ≤ c)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : IntegrableOn f (E ×ˢ Ioo a b)) :
    Tendsto (fun t => ∫ z in E ×ˢ Ioo c t,f z) (𝓝[<] b)
      (𝓝 (∫ z in E ×ˢ Ioo c b,f z)) := by
  let Q := E ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let S := fun t => E ×ˢ Ioo c t
  let J := fun t => (S t).indicator f
  have hS (t : ℝ) : MeasurableSet (S t) := hE.prod measurableSet_Ioo
  have hMeas : ∀ᶠ t in 𝓝[<] b, AEStronglyMeasurable (J t) μ :=
    Eventually.of_forall fun t => hf.1.indicator (hS t)
  have hBound : ∀ᶠ t in 𝓝[<] b, ∀ᵐ z ∂μ, ‖J t z‖ ≤ ‖f z‖ := by
    filter_upwards with t
    filter_upwards with z
    by_cases hz : z ∈ S t
    · simp only [J,indicator_of_mem hz]
      exact le_rfl
    · simp only [J,indicator_of_notMem hz,norm_zero]
      exact norm_nonneg _
  have hPoint : ∀ᵐ z ∂μ, Tendsto (fun t => J t z) (𝓝[<] b) (𝓝 (J b z)) := by
    filter_upwards [ae_restrict_mem (hE.prod measurableSet_Ioo)] with z hz
    by_cases hcz : c < z.2
    · apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_gt_nhds hz.2.2).filter_mono nhdsWithin_le_nhds] with t hzt
      simp only [J,indicator_of_mem (show z ∈ S t from ⟨hz.1,hcz,hzt⟩),
        indicator_of_mem (show z ∈ S b from ⟨hz.1,hcz,hz.2.2⟩)]
    · have hn (t : ℝ) : z ∉ S t := fun h => hcz h.2.1
      apply tendsto_const_nhds.congr'
      filter_upwards with t
      simp only [J,indicator_of_notMem (hn t),indicator_of_notMem (hn b)]
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    hMeas hBound hf.norm hPoint
  have hEq : (fun t => ∫ z,J t z ∂μ) =ᶠ[𝓝[<] b]
      (fun t => ∫ z in E ×ˢ Ioo c t,f z) := by
    filter_upwards [self_mem_nhdsWithin] with t htb
    rw [show J t = (S t).indicator f from rfl,integral_indicator (hS t)]
    exact Wiener.LocalEnergy.Degenerate.cold_restrict_integral_eq (μ := volume) (t := Q) (hS t)
      (fun z hz => ⟨hz.1,hac.trans_lt hz.2.1,hz.2.2.trans htb⟩) f
  have hTarget : (∫ z,J b z ∂μ) = ∫ z in E ×ˢ Ioo c b,f z := by
    rw [show J b = (S b).indicator f from rfl,integral_indicator (hS b)]
    exact Wiener.LocalEnergy.Degenerate.cold_restrict_integral_eq (μ := volume) (t := Q) (hS b)
      (fun z hz => ⟨hz.1,hac.trans_lt hz.2.1,hz.2.2⟩) f
  rw [hTarget] at hlim
  exact hlim.congr' hEq

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_lower_window_limit {n : ℕ} {E : Set (PParabolic.Space n)}
    (hE : MeasurableSet E) {a b d : ℝ} (hdb : d ≤ b)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : IntegrableOn f (E ×ˢ Ioo a b)) :
    Tendsto (fun t => ∫ z in E ×ˢ Ioo t d,f z) (𝓝[>] a)
      (𝓝 (∫ z in E ×ˢ Ioo a d,f z)) := by
  let Q := E ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let S := fun t => E ×ˢ Ioo t d
  let J := fun t => (S t).indicator f
  have hS (t : ℝ) : MeasurableSet (S t) := hE.prod measurableSet_Ioo
  have hMeas : ∀ᶠ t in 𝓝[>] a, AEStronglyMeasurable (J t) μ :=
    Eventually.of_forall fun t => hf.1.indicator (hS t)
  have hBound : ∀ᶠ t in 𝓝[>] a, ∀ᵐ z ∂μ, ‖J t z‖ ≤ ‖f z‖ := by
    filter_upwards with t
    filter_upwards with z
    by_cases hz : z ∈ S t
    · simp only [J,indicator_of_mem hz]
      exact le_rfl
    · simp only [J,indicator_of_notMem hz,norm_zero]
      exact norm_nonneg _
  have hPoint : ∀ᵐ z ∂μ, Tendsto (fun t => J t z) (𝓝[>] a) (𝓝 (J a z)) := by
    filter_upwards [ae_restrict_mem (hE.prod measurableSet_Ioo)] with z hz
    by_cases hzd : z.2 < d
    · apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds hz.2.1).filter_mono nhdsWithin_le_nhds] with t htz
      simp only [J,indicator_of_mem (show z ∈ S t from ⟨hz.1,htz,hzd⟩),
        indicator_of_mem (show z ∈ S a from ⟨hz.1,hz.2.1,hzd⟩)]
    · have hn (t : ℝ) : z ∉ S t := fun h => hzd h.2.2
      apply tendsto_const_nhds.congr'
      filter_upwards with t
      simp only [J,indicator_of_notMem (hn t),indicator_of_notMem (hn a)]
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    hMeas hBound hf.norm hPoint
  have hEq : (fun t => ∫ z,J t z ∂μ) =ᶠ[𝓝[>] a]
      (fun t => ∫ z in E ×ˢ Ioo t d,f z) := by
    filter_upwards [self_mem_nhdsWithin] with t hat
    rw [show J t = (S t).indicator f from rfl,integral_indicator (hS t)]
    exact Wiener.LocalEnergy.Degenerate.cold_restrict_integral_eq (μ := volume) (t := Q) (hS t)
      (fun z hz => ⟨hz.1,hat.trans hz.2.1,hz.2.2.trans_le hdb⟩) f
  have hTarget : (∫ z,J a z ∂μ) = ∫ z in E ×ˢ Ioo a d,f z := by
    rw [show J a = (S a).indicator f from rfl,integral_indicator (hS a)]
    exact Wiener.LocalEnergy.Degenerate.cold_restrict_integral_eq (μ := volume) (t := Q) (hS a)
      (fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le hdb⟩) f
  rw [hTarget] at hlim
  exact hlim.congr' hEq

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_integral_initial_prefix_zero {n : ℕ} {E : Set (PParabolic.Space n)}
    (hE : MeasurableSet E) {a b : ℝ} (hab : a < b)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : IntegrableOn f (E ×ˢ Ioo a b)) :
    Tendsto (fun t => ∫ z in E ×ˢ Ioo a t,f z) (𝓝[>] a) (𝓝 0) := by
  let Q := E ×ˢ Ioo a b
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let S := fun t => E ×ˢ Ioo a t
  let J := fun t => (S t).indicator f
  have hS (t : ℝ) : MeasurableSet (S t) := hE.prod measurableSet_Ioo
  have hMeas : ∀ᶠ t in 𝓝[>] a, AEStronglyMeasurable (J t) μ :=
    Eventually.of_forall fun t => hf.1.indicator (hS t)
  have hBound : ∀ᶠ t in 𝓝[>] a, ∀ᵐ z ∂μ, ‖J t z‖ ≤ ‖f z‖ := by
    filter_upwards with t
    filter_upwards with z
    by_cases hz : z ∈ S t
    · simp only [J,indicator_of_mem hz]
      exact le_rfl
    · simp only [J,indicator_of_notMem hz,norm_zero]
      exact norm_nonneg _
  have hPoint : ∀ᵐ z ∂μ, Tendsto (fun t => J t z) (𝓝[>] a) (𝓝 0) := by
    filter_upwards [ae_restrict_mem (hE.prod measurableSet_Ioo)] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_lt_nhds hz.2.1).filter_mono nhdsWithin_le_nhds] with t htz
    have hn : z ∉ S t := fun h => (not_lt_of_ge htz.le) h.2.2
    simp only [J,indicator_of_notMem hn]
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    hMeas hBound hf.norm hPoint
  have hEq : (fun t => ∫ z,J t z ∂μ) =ᶠ[𝓝[>] a]
      (fun t => ∫ z in E ×ˢ Ioo a t,f z) := by
    filter_upwards [(eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds] with t htb
    rw [show J t = (S t).indicator f from rfl,integral_indicator (hS t)]
    exact Wiener.LocalEnergy.Degenerate.cold_restrict_integral_eq (μ := volume) (t := Q) (hS t)
      (fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans htb⟩) f
  simpa only [integral_zero] using hlim.congr' hEq

end Wiener.LocalEnergy.Degenerate

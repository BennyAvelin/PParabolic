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

private theorem scalar_forward_average_eq {n : ℕ}
    (v : PParabolic.Space n × ℝ → ℝ) (h : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage v h =
      fun z => h⁻¹ * ∫ t in z.2..z.2+h, v (z.1,t) := by
  funext z
  unfold PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceScalarAverage
  congr 1
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (fun t => v (z.1,t)) z.2 (a := 0) (b := h))

private theorem vector_forward_average_eq {n : ℕ}
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (h : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage G h =
      fun z => h⁻¹ • ∫ t in z.2..z.2+h, G (z.1,t) := by
  funext z
  unfold PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage
  congr 1
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (fun t => G (z.1,t)) z.2 (a := 0) (b := h))

private theorem moving_average_interval_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : ℝ → X) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    PParabolic.Analysis.Internal.movingTimeAverage h f t = h⁻¹ • ∫ s in t..t+h, f s := by
  unfold PParabolic.Analysis.Internal.movingTimeAverage
  rw [← intervalIntegral.integral_of_le hh]
  congr 1
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left f t (a := 0) (b := h))

private theorem cylinder_measure_eq {n : ℕ} (E : Set (PParabolic.Space n)) (c d : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d = volume.restrict (E ×ˢ Ioo c d) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_forward_averages_energy_on_interior {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    {a b c d : ℝ} (hac : a < c) (hcd : c < d)
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) v G)
    {m M : ℝ}
    (hr : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), m ≤ v z ∧ v z ≤ M)
    {h : ℝ} (hh : 0 < h) (hhb : h < b-d) :
    let vh := fun z : PParabolic.Space n × ℝ => h⁻¹ * ∫ t in z.2..z.2+h, v (z.1,t)
    let Gh := fun z : PParabolic.Space n × ℝ => h⁻¹ • ∫ t in z.2..z.2+h, G (z.1,t)
    let Ah := fun z : PParabolic.Space n × ℝ => h⁻¹ • ∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t))
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E c d vh Gh ∧
    MemLp Ah p.dual.q (volume.restrict (E ×ˢ Ioo c d)) ∧
    (∀ᵐ z ∂volume.restrict (E ×ˢ Ioo c d), m ≤ vh z ∧ vh z ≤ M) := by
  let a₀ := (a+c)/2
  let b₀ := (b+d+h)/2
  have haa₀ : a < a₀ := by dsimp only [a₀]; linarith only [hac]
  have ha₀c : a₀ < c := by dsimp only [a₀]; linarith only [hac]
  have hdhb₀ : d+h < b₀ := by dsimp only [b₀]; linarith only [hhb]
  have hb₀b : b₀ < b := by dsimp only [b₀]; linarith only [hhb]
  have ha₀b₀ : a₀ < b₀ := by linarith only [ha₀c,hcd,hdhb₀,hh]
  have hsub : closure E ×ˢ Icc a₀ b₀ ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hED hz.1,haa₀.trans_le hz.2.1,hz.2.2.trans_lt hb₀b⟩
  have he := hv.2.2 E hE hEc a₀ b₀ ha₀b₀ hsub
  have hr₀ : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a₀ b₀, m ≤ v z ∧ v z ≤ M := by
    rw [Wiener.LocalEnergy.Degenerate.cylinder_measure_eq]
    have hopenSub : E ×ˢ Ioo a₀ b₀ ⊆ D ×ˢ Ioo a b := by
      intro z hz
      exact hsub ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    exact hr.filter_mono (ae_mono (Measure.restrict_mono hopenSub le_rfl))
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d ≤ (volume.restrict E).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hwindow (z : PParabolic.Space n × ℝ) (hz : z ∈ E ×ˢ Ioo c d) :
      z.2 ∈ Ioo a₀ (b₀-h) := by
    constructor
    · exact ha₀c.trans hz.2.1
    · linarith only [hz.2.2,hdhb₀]
  have hval : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a₀ b₀ v =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d]
      fun z => h⁻¹ * ∫ t in z.2..z.2+h, v (z.1,t) := by
    rw [Wiener.LocalEnergy.Degenerate.cylinder_measure_eq]
    filter_upwards [ae_restrict_mem (hE.measurableSet.prod measurableSet_Ioo)] with z hz
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq v z (hwindow z hz),
      Wiener.LocalEnergy.Degenerate.moving_average_interval_eq _ hh.le, smul_eq_mul]
  have hgrad : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a₀ b₀ G =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d]
      fun z => h⁻¹ • ∫ t in z.2..z.2+h, G (z.1,t) := by
    have heq := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_raw_vector_average_eq_extension p he.gradient_memLp h).filter_mono
      (ae_mono hμ)
    rw [Wiener.LocalEnergy.Degenerate.cylinder_measure_eq] at heq ⊢
    filter_upwards [heq,ae_restrict_mem (hE.measurableSet.prod measurableSet_Ioo)] with z hz hzin
    exact (hz (hwindow z hzin)).symm.trans (Wiener.LocalEnergy.Degenerate.moving_average_interval_eq _ hh.le _)
  have henergy := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hEb he hh c d)) hval hgrad)
  let F := fun z => PParabolic.Equation.pFlux p (G z)
  let F₀ := (univ ×ˢ Ioo a₀ b₀).indicator F
  have hF : MemLp F₀ p.dual.q ((volume.restrict E).prod volume) := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet).mpr
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact PParabolic.Equation.Internal.memLp_pFlux p he.gradient_memLp
  have hFavg := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average (volume.restrict E) p.dual hF hh).mono_measure hμ
  have hflux : MemLp (fun z : PParabolic.Space n × ℝ =>
      h⁻¹ • ∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t))) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c d) := by
    apply hFavg.ae_eq
    rw [Wiener.LocalEnergy.Degenerate.cylinder_measure_eq]
    filter_upwards [ae_restrict_mem (hE.measurableSet.prod measurableSet_Ioo)] with z hz
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_time_indicator_eq a₀ b₀ h F z (hwindow z hz),
      Wiener.LocalEnergy.Degenerate.moving_average_interval_eq _ hh.le]
  have hravg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hEb he hr₀ hh ha₀c.le hdhb₀.le
  dsimp only
  refine ⟨henergy,?_,?_⟩
  · rwa [Wiener.LocalEnergy.Degenerate.cylinder_measure_eq] at hflux
  · rw [Wiener.LocalEnergy.Degenerate.cylinder_measure_eq] at hravg hval
    filter_upwards [hravg,hval] with z hz heq
    rwa [← heq]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_forward_averages_strong_on_interior {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hEc : IsCompact (closure E))
    (hED : closure E ⊆ D) {a b c d : ℝ} (hac : a < c) (hdb : d < b)
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) v G) :
    let Q := E ×ˢ Ioo c d
    let vh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
      h⁻¹ * ∫ t in z.2..z.2+h, v (z.1,t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
      h⁻¹ • ∫ t in z.2..z.2+h, G (z.1,t)
    let Ah := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
      h⁻¹ • ∫ t in z.2..z.2+h, PParabolic.Equation.pFlux p (G (z.1,t))
    MemLp v p.q (volume.restrict Q) ∧
    MemLp G p.q (volume.restrict Q) ∧
    MemLp (fun z => PParabolic.Equation.pFlux p (G z)) p.dual.q (volume.restrict Q) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ),
      MemLp (vh h) p.q (volume.restrict Q) ∧
      MemLp (Gh h) p.q (volume.restrict Q) ∧
      MemLp (Ah h) p.dual.q (volume.restrict Q)) ∧
    Tendsto (fun h => eLpNorm (fun z => vh h z-v z) p.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Gh h z-G z) p.q (volume.restrict Q))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Ah h z-PParabolic.Equation.pFlux p (G z)) p.dual.q
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  let K := closure E ×ˢ Icc c d
  have hK : IsCompact K := hEc.prod isCompact_Icc
  have hKU : K ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hED hz.1, hac.trans_le hz.2.1, hz.2.2.trans_lt hdb⟩
  have hQK : E ×ˢ Ioo c d ⊆ K :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hμ : volume.restrict (E ×ˢ Ioo c d) ≤ volume.restrict K :=
    Measure.restrict_mono hQK le_rfl
  obtain ⟨hvm,hGm⟩ := hv.memLp_compact (hD.prod isOpen_Ioo) hK hKU
  have hFm := PParabolic.Equation.Internal.memLp_pFlux p hGm
  obtain ⟨htv,htG,htA⟩ := hv.source_averages_tendsto_compact
    (hD.prod isOpen_Ioo) K hK hKU
  change Tendsto (fun h => eLpNorm (fun z =>
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.sourceVectorAverage (fun y => PParabolic.Equation.pFlux p (G y)) h z-PParabolic.Equation.pFlux p (G z))
      p.dual.q (volume.restrict K)) (𝓝[>] 0) (𝓝 0) at htA
  have hmem := hv.source_averages_memLp_compact_eventually
    (hD.prod isOpen_Ioo) K hK hKU
  dsimp only
  refine ⟨hvm.mono_measure hμ,hGm.mono_measure hμ,hFm.mono_measure hμ,?_,?_,?_,?_⟩
  · filter_upwards [hmem] with h hm
    simpa only [Wiener.LocalEnergy.Degenerate.scalar_forward_average_eq,Wiener.LocalEnergy.Degenerate.vector_forward_average_eq] using
      And.intro (hm.1.mono_measure hμ)
        (And.intro (hm.2.1.mono_measure hμ) (hm.2.2.mono_measure hμ))
  · have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv
      (fun _ => zero_le) (fun h => eLpNorm_mono_measure _ hμ)
    simpa only [Wiener.LocalEnergy.Degenerate.scalar_forward_average_eq] using ht
  · have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htG
      (fun _ => zero_le) (fun h => eLpNorm_mono_measure _ hμ)
    simpa only [Wiener.LocalEnergy.Degenerate.vector_forward_average_eq] using ht
  · have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htA
      (fun _ => zero_le) (fun h => eLpNorm_mono_measure _ hμ)
    simpa only [Wiener.LocalEnergy.Degenerate.vector_forward_average_eq] using ht

end Wiener.LocalEnergy.Degenerate

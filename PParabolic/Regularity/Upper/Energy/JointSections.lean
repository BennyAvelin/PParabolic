/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod

public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! Uniformly continuous compact joint fields give regular bounded spatial sections. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction CompactlySupported
namespace Wiener.LocalEnergy.Upper.Energy

/-- The literal spatial section of a compact continuous joint field. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : C_c(PParabolic.Space n × ℝ,E)) (t : ℝ) : PParabolic.Space n →ᵇ E :=
  f.toBoundedContinuousFunction.compContinuous
    ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : C_c(PParabolic.Space n × ℝ,E)) (t : ℝ) (x : PParabolic.Space n) :
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f t x = f (x,t) := rfl

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.continuous_compactSection {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : C_c(PParabolic.Space n × ℝ,E)) : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f) := by
  have huc := CompactlySupportedContinuousMapClass.uniformContinuous f
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp huc (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro x
  change dist (f (x,s)) (f (x,t)) ≤ ε/2
  exact (hd (by simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hs)).le

/-- The Banach fundamental theorem identifies the derivative of a bounded
section family from its pointwise derivatives and a continuous derivative
family. No uniform differentiability premise is assumed. -/
private theorem hasDerivAt_boundedSections {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F G : ℝ → X →ᵇ E) (hG : Continuous G)
    (hpoint : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  have heq (s : ℝ) : F s = F 0 + ∫ r in (0:ℝ)..s, G r := by
    apply BoundedContinuousFunction.ext
    intro x
    have he := (BoundedContinuousFunction.evalCLM ℝ x).intervalIntegral_comp_comm
      (hG.intervalIntegrable (μ := volume) 0 s)
    have hcont : Continuous (fun r => G r x) :=
      (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp hG
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hpoint r x) (hcont.intervalIntegrable 0 s)
    change F s x = F 0 x + (∫ r in (0:ℝ)..s, G r) x
    change (∫ r in (0:ℝ)..s, G r x) = (∫ r in (0:ℝ)..s, G r) x at he
    rw [← he,hft]
    abel
  have hder := (intervalIntegral.integral_hasDerivAt_right
    (hG.intervalIntegrable 0 t) hG.stronglyMeasurable.stronglyMeasurableAtFilter
    hG.continuousAt).const_add (F 0)
  have hfun : (fun s => F 0 + ∫ r in (0:ℝ)..s, G r) = F :=
    funext fun s => (heq s).symm
  rw [hfun] at hder
  exact hder



/-- Every smooth compact joint field has a C1 bounded-section family, with
its actual time partial derivative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_C1 {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : C_c(PParabolic.Space n × ℝ,E)) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ 1 (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f) ∧
      ∀ t x, deriv (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f) t x = fderiv ℝ f (x,t) (0,1) := by
  let df : C_c(PParabolic.Space n × ℝ,E) :=
    ⟨⟨fun y => fderiv ℝ f y (0,1),
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const⟩,
      f.hasCompactSupport.fderiv_apply ℝ (0,1)⟩
  have hG : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection df) := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.continuous_compactSection df
  have hd (t : ℝ) : HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f) (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection df t) t := by
    apply Wiener.LocalEnergy.Upper.Energy.hasDerivAt_boundedSections (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f) (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection df) hG
    intro r x
    change HasDerivAt (fun s => f (x,s)) (fderiv ℝ f (x,r) (0,1)) r
    have hh := ((hf.differentiable (by simp)) (x,r)).hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.prodMk (hasDerivAt_const r x) (hasDerivAt_id r))
    simpa only [Function.comp_def,zero_prod,one_smul] using hh
  have hde : deriv (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f) = PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection df := funext fun t => (hd t).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩,?_⟩
  · rw [hde]
    exact hG
  · intro t x
    rw [hde]
    rfl

end Wiener.LocalEnergy.Upper.Energy

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.ScaledMeasureHomeomorphism
import Mathlib.Tactic
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Scaling
/-- Finite nonnegative rescaling and homeomorphic pushforward preserve source regularity and support. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.scaled_homeomorph_source_regular_support {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ≃ₜ Y) (a : ℝ)
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [μ.Regular]
    (K : Set X) (hK : IsClosed K) (hμ : μ.support ⊆ K) :
    let ν := ENNReal.ofReal a • Measure.map e μ
    IsLocallyFiniteMeasure ν ∧ ν.Regular ∧ ν.support ⊆ e '' K := by
  classical
  let μ₀ : Measure Y := Measure.map e μ
  let : IsFiniteMeasureOnCompacts μ₀ := Measure.IsFiniteMeasureOnCompacts.map μ e
  let : μ₀.Regular := Measure.Regular.map e
  have hloc : IsLocallyFiniteMeasure (ENNReal.ofReal a • μ₀) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨S,hS,hmS⟩ := μ₀.finiteAt_nhds y
    refine ⟨S,hS,?_⟩
    change ENNReal.ofReal a * μ₀ S < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmS
  have hregular : (ENNReal.ofReal a • μ₀).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  have hclosed : IsClosed (e '' K) := e.isClosedMap K hK
  have hnull : μ Kᶜ = 0 := by
    apply measure_mono_null ?_ (ae_iff.mp μ.support_mem_ae_of_regular)
    intro x hx
    exact fun hx' => hx (hμ hx')
  have hnull' : (ENNReal.ofReal a • μ₀) (e '' K)ᶜ = 0 := by
    rw [Measure.smul_apply, smul_eq_mul, show μ₀ (e '' K)ᶜ = 0 from ?_, mul_zero]
    dsimp [μ₀]
    rw [Measure.map_apply e.measurable hclosed.isOpen_compl.measurableSet]
    apply measure_mono_null ?_ hnull
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩
  refine ⟨hloc,hregular,?_⟩
  intro y hy
  by_contra hnot
  have hnhds : (e '' K)ᶜ ∈ 𝓝 y := hclosed.isOpen_compl.mem_nhds hnot
  exact (Measure.notMem_support_iff_exists.mpr ⟨_,hnhds,hnull'⟩) hy
end Wiener.LocalEnergy.Scaling

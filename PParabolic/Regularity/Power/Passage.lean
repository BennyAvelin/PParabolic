/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Countable exhaustion preserves the literal essential supremum and the
full nonnegative cylinder energy. No pointwise time representative is selected. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Power

/-- Essential supremum commutes with a countable supremum. In particular all
exceptional time sets from an exhaustion can be removed simultaneously. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.essSup_iSup {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) :
    essSup (fun x => ⨆ k, f k x) μ = ⨆ k, essSup (f k) μ := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_all_iff.mpr (fun k => ENNReal.ae_le_essSup (f k))] with x hx
    exact iSup_le (fun k => (hx k).trans (le_iSup (fun k => essSup (f k) μ) k))
  · refine iSup_le (fun k => essSup_mono_ae (ae_of_all μ (fun x => ?_)))
    exact le_iSup (fun k => f k x) k

/-- Monotone convergence holds before the time essential supremum as well as
for the full space-time energy. -/
private theorem essSup_lintegral_iSup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : ℕ → α → β → ℝ≥0∞)
    (hf : ∀ k t, AEMeasurable (f k t) ν) (hm : ∀ t, Monotone (fun k => f k t)) :
    essSup (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) μ =
      ⨆ k, essSup (fun t => ∫⁻ x, f k t x ∂ν) μ := by
  have heq (t : α) : (∫⁻ x, ⨆ k, f k t x ∂ν) = ⨆ k, ∫⁻ x, f k t x ∂ν :=
    lintegral_iSup' (fun k => hf k t)
      (ae_of_all ν (fun x i j hij => hm t hij x))
  simp_rw [heq]
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.essSup_iSup μ _

/-- The sum of the actual limiting essential supremum and full-cylinder
integral is the increasing supremum of the corresponding sums. -/
private theorem exhaustion_energy_eq_iSup {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (σ : Measure γ)
    (f : ℕ → α → β → ℝ≥0∞) (g : ℕ → γ → ℝ≥0∞)
    (hf : ∀ k t, AEMeasurable (f k t) ν) (hfm : ∀ t, Monotone (fun k => f k t))
    (hg : ∀ k, AEMeasurable (g k) σ) (hgm : Monotone g) :
    essSup (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) μ + (∫⁻ y, ⨆ k, g k y ∂σ) =
      ⨆ k, essSup (fun t => ∫⁻ x, f k t x ∂ν) μ + ∫⁻ y, g k y ∂σ := by
  rw [essSup_lintegral_iSup μ ν f hf hfm,
    lintegral_iSup' hg (ae_of_all σ (fun x i j hij => hgm hij x))]
  apply ENNReal.iSup_add_iSup_of_monotone
  · intro i j hij
    exact essSup_mono_ae (ae_of_all μ (fun t => lintegral_mono (hfm t hij)))
  · intro i j hij
    exact lintegral_mono (hgm hij)

/-- Passage through a spatial exhaustion whose RHS converges with its original
constant. Both left terms are retained, including the full cylinder integral. -/
private theorem exhaustion_energy_le_of_tendsto {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (σ : Measure γ)
    (f : ℕ → α → β → ℝ≥0∞) (g : ℕ → γ → ℝ≥0∞)
    (hf : ∀ k t, AEMeasurable (f k t) ν) (hfm : ∀ t, Monotone (fun k => f k t))
    (hg : ∀ k, AEMeasurable (g k) σ) (hgm : Monotone g)
    {R : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hR : Tendsto R atTop (𝓝 B))
    (h : ∀ k, essSup (fun t => ∫⁻ x, f k t x ∂ν) μ + ∫⁻ y, g k y ∂σ ≤ R k) :
    essSup (fun t => ∫⁻ x, ⨆ k, f k t x ∂ν) μ + (∫⁻ y, ⨆ k, g k y ∂σ) ≤ B := by
  rw [exhaustion_energy_eq_iSup μ ν σ f g hf hfm hg hgm]
  refine iSup_le (fun k => ge_of_tendsto hR ?_)
  filter_upwards [eventually_ge_atTop k] with j hkj
  apply le_trans _ (h j)
  apply add_le_add
  · exact essSup_mono_ae (ae_of_all μ (fun t => lintegral_mono (hfm t hkj)))
  · exact lintegral_mono (hgm hkj)

end Wiener.LocalEnergy.Power

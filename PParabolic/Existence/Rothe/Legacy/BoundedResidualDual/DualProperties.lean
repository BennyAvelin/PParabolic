/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Analysis.LpSections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.DualCore
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener


/-! Positive-source estimates and representative independence. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

theorem _root_.PParabolic.Existence.Internal.sourceA6_posPart_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ ∞ μ) : ‖Lp.posPart g‖ ≤ ‖g‖ := by
  change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
    (max_eq_right le_rfl) g‖ ≤ ‖g‖
  simpa using LipschitzWith.norm_compLp_le
    MeasureTheory.Lp.lipschitzWith_pos_part (max_eq_right le_rfl) g

theorem _root_.PParabolic.Existence.Internal.sourceA6_negPart_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ ∞ μ) : ‖Lp.negPart g‖ ≤ ‖g‖ := by
  change ‖Lp.posPart (-g)‖ ≤ ‖g‖
  calc
    ‖Lp.posPart (-g)‖ ≤ ‖-g‖ := PParabolic.Existence.Internal.sourceA6_posPart_norm (-g)
    _ = ‖g‖ := norm_neg g

theorem _root_.PParabolic.Existence.Internal.sourceA6_posPart_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, 0 ≤ Lp.posPart g x := by
  filter_upwards [Lp.coeFn_posPart g] with x hx
  rw [hx]
  exact le_max_right _ _

theorem _root_.PParabolic.Existence.Internal.sourceA6_negPart_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, 0 ≤ Lp.negPart g x := by
  filter_upwards [Lp.coeFn_negPart_eq_max g] with x hx
  rw [hx]
  exact le_max_right _ _

theorem _root_.PParabolic.Existence.Internal.sourceA6_dual_nonneg_of_pairing {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) (hpair : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ g (x, t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ v : PParabolic.MixedGraph p hD,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) → 0 ≤ G t v := by
  filter_upwards [hpair, hg] with t hpairt hgt
  intro v hv
  rw [hpairt v]
  apply integral_nonneg_of_ae
  filter_upwards [hgt, hv] with x hx hvx
  exact mul_nonneg hx hvx

/-- The residual functional is determined by the space-time equivalence class
of its scalar representative. -/
theorem _root_.PParabolic.Existence.Internal.source_A6_representatives_unique {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (T : ℝ)
    (_hT : 0 < T)
    (g₁ g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G₁ G₂ : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hg : (g₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
      (g₂ : PParabolic.Space n × ℝ → ℝ))
    (hpair₁ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₁ G₁)
    (hpair₂ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₂ G₂) : G₁ = G₂ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, g₁ (x, t) = g₂ (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hg)
  have hintegrals : ∀ᵐ t ∂ν, ∀ v : PParabolic.MixedGraph p hD,
      (∫ x, g₁ (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ) =
        ∫ x, g₂ (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ := by
    filter_upwards [hsections] with t hst
    intro v
    apply integral_congr_ae
    filter_upwards [hst] with x hx
    rw [hx]
  apply Lp.ext
  filter_upwards [hpair₁, hpair₂, hintegrals] with t h₁ h₂ hi
  apply ContinuousLinearMap.ext
  intro v
  calc
    G₁ t v = ∫ x, g₁ (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ := h₁ v
    _ = ∫ x, g₂ (x, t) * (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ := hi v
    _ = G₂ t v := (h₂ v).symm

end Wiener
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Analysis.LpSections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.Sections
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.DualBase
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual.BoundedConstruction
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener


/-! The positive, negative, and original residual duals. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

/-- The three residuals for a bounded source, including positivity for the
positive and negative parts and invariance under changes on null sets. -/
theorem _root_.PParabolic.Existence.Internal.source_A6_dual_composition_step {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    ∃ (G Gplus Gminus : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T),
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g G ∧
      ‖G‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (Lp.posPart g) Gplus ∧
      ‖Gplus‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) ∧
      PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (Lp.negPart g) Gminus ∧
      ‖Gminus‖ ≤ T ^ (1 / p.dual.q.toReal) *
        ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ v : PParabolic.MixedGraph p hD,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) → 0 ≤ Gplus t v) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ∀ v : PParabolic.MixedGraph p hD,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) → 0 ≤ Gminus t v) ∧
      (∀ (g₁ g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
        (G₁ G₂ : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T),
        (g₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)]
          (g₂ : PParabolic.Space n × ℝ → ℝ) →
        PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₁ G₁ →
        PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₂ G₂ → G₁ = G₂) := by
  let dataG := @PParabolic.Existence.Internal.source_A6_dual_from_bounded n hn p D hD hDb hDpos T hT g
  let G := Classical.choose dataG
  have dataGspec := Classical.choose_spec dataG
  have hpair := dataGspec.1
  have hbound := dataGspec.2
  let dataGplus := @PParabolic.Existence.Internal.source_A6_dual_from_bounded n hn p D hD hDb hDpos T hT (Lp.posPart g)
  let Gplus := Classical.choose dataGplus
  have dataGplusspec := Classical.choose_spec dataGplus
  have hpairPlus := dataGplusspec.1
  have hboundPlus := dataGplusspec.2
  let dataGminus := @PParabolic.Existence.Internal.source_A6_dual_from_bounded n hn p D hD hDb hDpos T hT (Lp.negPart g)
  let Gminus := Classical.choose dataGminus
  have dataGminusspec := Classical.choose_spec dataGminus
  have hpairMinus := dataGminusspec.1
  have hboundMinus := dataGminusspec.2
  have hVol : 0 ≤ (volume D).toReal ^ (1 / (2 : ℝ)) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hTpow : 0 ≤ T ^ (1 / p.dual.q.toReal) := Real.rpow_nonneg hT.le _
  have hboundPlus' : ‖Gplus‖ ≤ T ^ (1 / p.dual.q.toReal) *
      ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
    calc
      ‖Gplus‖ ≤ T ^ (1 / p.dual.q.toReal) *
          ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖Lp.posPart g‖) := hboundPlus
      _ ≤ T ^ (1 / p.dual.q.toReal) *
          ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
        apply mul_le_mul_of_nonneg_left _ hTpow
        exact mul_le_mul_of_nonneg_left (PParabolic.Existence.Internal.sourceA6_posPart_norm g) hVol
  have hboundMinus' : ‖Gminus‖ ≤ T ^ (1 / p.dual.q.toReal) *
      ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
    calc
      ‖Gminus‖ ≤ T ^ (1 / p.dual.q.toReal) *
          ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖Lp.negPart g‖) := hboundMinus
      _ ≤ T ^ (1 / p.dual.q.toReal) *
          ((volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
        apply mul_le_mul_of_nonneg_left _ hTpow
        exact mul_le_mul_of_nonneg_left (PParabolic.Existence.Internal.sourceA6_negPart_norm g) hVol
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hPlusProd : ∀ᵐ z ∂(μ.prod ν), 0 ≤ Lp.posPart g z :=
    PParabolic.Existence.Internal.sourceA6_posPart_nonneg g
  have hPlusSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ Lp.posPart g (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hPlusProd)
  have hMinusProd : ∀ᵐ z ∂(μ.prod ν), 0 ≤ Lp.negPart g z :=
    PParabolic.Existence.Internal.sourceA6_negPart_nonneg g
  have hMinusSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ Lp.negPart g (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hMinusProd)
  have hplusPositive := PParabolic.Existence.Internal.sourceA6_dual_nonneg_of_pairing p hD T
    (Lp.posPart g) Gplus hpairPlus hPlusSections
  have hminusPositive := PParabolic.Existence.Internal.sourceA6_dual_nonneg_of_pairing p hD T
    (Lp.negPart g) Gminus hpairMinus hMinusSections
  refine ⟨G, Gplus, Gminus, hpair, hbound, hpairPlus, hboundPlus', hpairMinus,
    hboundMinus', hplusPositive, hminusPositive, ?_⟩
  intro g₁ g₂ G₁ G₂ hg hpair₁ hpair₂
  exact @PParabolic.Existence.Internal.source_A6_representatives_unique n p D hD hDb T hT g₁ g₂ G₁ G₂ hg hpair₁ hpair₂

end Wiener
end

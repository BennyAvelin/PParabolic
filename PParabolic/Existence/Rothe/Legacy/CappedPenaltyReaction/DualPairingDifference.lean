/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Analysis.LpSections
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_value_holder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

/-- The first Sobolev-value component of the source mixed graph, viewed in `Lp`. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let toZeroTrace : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    (WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
      (PParabolic.MixedGraph p hD).subtypeL
  exact ((WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.ZeroTraceClass p hD).subtypeL).comp
    toZeroTrace

/-- The graph p-value map is exactly the source first-value component. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v = v.val.fst.val.fst := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v : PParabolic.Space n → ℝ) := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply]
  have hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (v.val.snd : PParabolic.Space n → ℝ) := v.property
  exact hv.symm


private theorem sourceA6ResidualPairing_sub_at_time {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T t : ℝ)
    (gdiff : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (g₁ g₂ : PParabolic.Space n × ℝ → ℝ)
    (G₁ G₂ : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hpair₁ : ∀ v : PParabolic.MixedGraph p hD,
      G₁ v = ∫ x, g₁ (x, t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hpair₂ : ∀ v : PParabolic.MixedGraph p hD,
      G₂ v = ∫ x, g₂ (x, t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hsub : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      gdiff (x, t) = g₁ (x, t) - g₂ (x, t))
    (hg₁ : MemLp (fun x => g₁ (x, t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg₂ : MemLp (fun x => g₂ (x, t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ∀ v : PParabolic.MixedGraph p hD,
      G₁ v - G₂ v = ∫ x, gdiff (x, t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  intro v
  have hvalue := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p hD v
  have hincl : MemLp (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (memLp_congr_ae hvalue).mpr (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v))
  have hI₁ : Integrable (fun x => g₁ (x, t) *
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    hg₁.integrable_mul hincl
  have hI₂ : Integrable (fun x => g₂ (x, t) *
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    hg₂.integrable_mul hincl
  have hsubIntegral :
      (∫ x, (g₁ (x, t) - g₂ (x, t)) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        (∫ x, g₁ (x, t) *
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          ∫ x, g₂ (x, t) *
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_sub hI₁ hI₂]
    congr 1
    ext x
    ring
  have hclassIntegral :
      (∫ x, gdiff (x, t) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, (g₁ (x, t) - g₂ (x, t)) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hsub] with x hx
    rw [hx]
  calc
    G₁ v - G₂ v =
        (∫ x, g₁ (x, t) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, g₂ (x, t) *
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      congrArg₂ (fun a b : ℝ => a - b) (hpair₁ v) (hpair₂ v)
    _ = ∫ x, (g₁ (x, t) - g₂ (x, t)) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := hsubIntegral.symm
    _ = ∫ x, gdiff (x, t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := hclassIntegral.symm




theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6ResidualPairing_sub {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (T : ℝ)
    (_hT : 0 < T)
    (g₁ g₂ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T)))
    (G₁ G₂ : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hpair₁ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₁ G₁)
    (hpair₂ : PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T g₂ G₂) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p hD T (g₁ - g₂) (G₁ - G₂) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let μν := μ.prod ν
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μν := inferInstance
  have hg₁p' : MemLp (g₁ : PParabolic.Space n × ℝ → ℝ) p.dual.q μν :=
    (Lp.memLp g₁).mono_exponent le_top
  have hg₂p' : MemLp (g₂ : PParabolic.Space n × ℝ → ℝ) p.dual.q μν :=
    (Lp.memLp g₂).mono_exponent le_top
  have hg₁sections := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hg₁p'
  have hg₂sections := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hg₂p'
  have hgsub : (g₁ - g₂ : Lp ℝ ∞ μν) =ᵐ[μν]
      (fun y : PParabolic.Space n × ℝ => (g₁ : PParabolic.Space n × ℝ → ℝ) y - g₂ y) :=
    Lp.coeFn_sub g₁ g₂
  have hgsubsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (g₁ - g₂ : Lp ℝ ∞ μν) (x, t) = g₁ (x, t) - g₂ (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hgsub)
  have hGsub : (G₁ - G₂ : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) =ᵐ[ν]
      (fun t => G₁ t - G₂ t) := Lp.coeFn_sub G₁ G₂
  filter_upwards [hpair₁, hpair₂, hgsubsections, hg₁sections, hg₂sections, hGsub]
    with t h₁ h₂ hsub hs₁ hs₂ hGt
  intro v
  calc
    (G₁ - G₂) t v = (G₁ t - G₂ t) v :=
      congrArg (fun F : StrongDual ℝ (PParabolic.MixedGraph p hD) => F v) hGt
    _ = G₁ t v - G₂ t v := rfl
    _ = ∫ x, (g₁ - g₂ : Lp ℝ ∞ μν) (x, t) *
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) x ∂μ :=
      Wiener.Resolutivity.Obstacle.sourceA6ResidualPairing_sub_at_time p hD T t (g₁ - g₂)
        (g₁ : PParabolic.Space n × ℝ → ℝ) (g₂ : PParabolic.Space n × ℝ → ℝ)
        (G₁ t) (G₂ t) (h₁) (h₂) hsub
        hs₁ hs₂ v



end Wiener.Resolutivity.Obstacle

end

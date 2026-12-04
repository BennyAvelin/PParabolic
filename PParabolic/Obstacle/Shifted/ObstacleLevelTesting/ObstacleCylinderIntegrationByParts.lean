/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SpatialSliceIBP
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DivergenceIntegrable
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Flux
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9SpatialIBPModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem innerAEIntegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure α)
    (A b c : α → E) (h : b =ᵐ[μ] c) :
    (∫ x, inner ℝ (A x) (b x) ∂μ) = ∫ x, inner ℝ (A x) (c x) ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
private theorem mulAEIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b c : α → ℝ) (h : b =ᵐ[μ] c) :
    (∫ x, a x * b x ∂μ) = ∫ x, a x * c x ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
private theorem sliceTransfer {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure α)
    (A b c : α → E) (r f g : α → ℝ)
    (hb : b =ᵐ[μ] c) (hf : f =ᵐ[μ] g)
    (h : (∫ x, inner ℝ (A x) (c x) ∂μ) = -(∫ x, r x * g x ∂μ)) :
    (∫ x, inner ℝ (A x) (b x) ∂μ) = -(∫ x, r x * f x ∂μ) := by
  have h1 := innerAEIntegral μ A b c hb
  have h2 := mulAEIntegral μ r f g hf
  exact h1.trans (h.trans (congrArg Neg.neg h2.symm))
private theorem aeApply3 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (P Q R S : α → Prop) (hP : ∀ᵐ x ∂μ, P x) (hQ : ∀ᵐ x ∂μ, Q x)
    (hR : ∀ᵐ x ∂μ, R x) (h : ∀ x, P x → Q x → R x → S x) :
    ∀ᵐ x ∂μ, S x := by
  filter_upwards [hP,hQ,hR] with x hp hq hr
  exact h x hp hq hr

private theorem transportIntegrable {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (h : μ = ν) (f : α → ℝ) (hf : Integrable f μ) : Integrable f ν := by
  cases h
  exact hf
private theorem transportIntegralIdentity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (h : μ = ν) (f g : α → ℝ)
    (he : (∫ x, f x ∂ν) = -(∫ x, g x ∂ν)) :
    (∫ x, f x ∂μ) = -(∫ x, g x ∂μ) := by
  cases h
  exact he

/-- Spatial integration by parts for the fixed source obstacle over an initial cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_spatial_cylinder_ibp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (v : d.X) (t : ℝ) (ht : t ≤ d.T) :
    (∫ y in d.D ×ˢ Ioo 0 t,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)) (J v y)) =
      -(∫ y in d.D ×ˢ Ioo 0 t, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * P v y) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := volume.restrict (Ioo 0 t)
  have hμν : volume.restrict (d.D ×ˢ Ioo 0 t) = μ.prod ν := by
    change volume.restrict (d.D ×ˢ Ioo 0 t) =
      (volume.restrict d.D).prod (volume.restrict (Ioo 0 t))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hν : ν ≤ PParabolic.FunctionSpaces.timeMeasure d.T := by
    change volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 d.T)
    exact Measure.restrict_mono_set volume (Ioo_subset_Ioo_right ht)
  have hPtime := (hP v).filter_mono (ae_mono hν)
  have hJtime := (hJ v).filter_mono (ae_mono hν)
  have hsliceAt : ∀ s, (∀ᵐ x ∂μ, P v (x,s) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val s) x) →
      (∀ᵐ x ∂μ, J v (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val s) x) →
      s ∈ Ioo 0 t →
      (∫ x, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,s)) (J v (x,s)) ∂μ) =
        -(∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,s) * P v (x,s) ∂μ) := by
    intro s hps hjs hs
    have hsT : s ∈ Ioo 0 d.T := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
    have hslice := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_spatial_slice_ibp d s hsT (v.val s)
    exact @Wiener.Resolutivity.Obstacle.sliceTransfer (PParabolic.Space n) (PParabolic.HilbertVec n) _ _ _ μ
      (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,s))
      (fun x => J v (x,s)) (fun x => (v.val s).val.fst.val.snd x)
      (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,s)) (fun x => P v (x,s))
      (fun x => (v.val s).val.fst.val.fst x) hjs hps hslice
  have htime : ∀ᵐ s ∂ν,
      (∫ x, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,s)) (J v (x,s)) ∂μ) =
        -(∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,s) * P v (x,s) ∂μ) :=
    @Wiener.Resolutivity.Obstacle.aeApply3 ℝ _ ν
      (fun s => ∀ᵐ x ∂μ, P v (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val s) x)
      (fun s => ∀ᵐ x ∂μ, J v (x,s) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val s) x)
      (fun s => s ∈ Ioo 0 t)
      (fun s => (∫ x, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,s)) (J v (x,s)) ∂μ) =
        -(∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,s) * P v (x,s) ∂μ))
      hPtime hJtime (self_mem_ae_restrict measurableSet_Ioo) hsliceAt
  have hF := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_fluxes_integrable d (J v) (J v) t ht).1
  have hD := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_divergence_integrable d (P v) t ht
  have hF' := @Wiener.Resolutivity.Obstacle.transportIntegrable (PParabolic.Space n × ℝ) _
    (volume.restrict (d.D ×ˢ Ioo 0 t)) (μ.prod ν) hμν
    (fun y => inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d y) (J v y)) hF
  have hD' := @Wiener.Resolutivity.Obstacle.transportIntegrable (PParabolic.Space n × ℝ) _
    (volume.restrict (d.D ×ˢ Ioo 0 t)) (μ.prod ν) hμν
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * P v y) hD
  have hiter := integral_congr_ae htime
  have hcalc : (∫ y, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d y) (J v y) ∂(μ.prod ν)) =
      -(∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * P v y ∂(μ.prod ν)) := by
    calc
      _ = ∫ s, ∫ x, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,s)) (J v (x,s)) ∂μ ∂ν :=
        integral_prod_symm _ hF'
      _ = ∫ s, -(∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,s) * P v (x,s) ∂μ) ∂ν := hiter
      _ = -(∫ s, ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,s) * P v (x,s) ∂μ ∂ν) := integral_neg _
      _ = _ := congrArg Neg.neg (integral_prod_symm _ hD').symm
  exact @Wiener.Resolutivity.Obstacle.transportIntegralIdentity (PParabolic.Space n × ℝ) _
    (volume.restrict (d.D ×ˢ Ioo 0 t)) (μ.prod ν) hμν
    (fun y => inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d y) (J v y))
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y * P v y) hcalc
end Wiener.Resolutivity.Obstacle
end

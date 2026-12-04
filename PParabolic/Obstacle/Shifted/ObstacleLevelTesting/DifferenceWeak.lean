/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DifferenceReps
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakAdapter
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakPathSubtraction
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9DiffWeakModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem c9_mapIntegralsAE {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b : α → β) (F : α → β → ℝ) (h : a =ᵐ[μ] b) :
    (∫ t, F t (a t) ∂μ) = ∫ t, F t (b t) ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]
private theorem c9_innerIntegralsAE {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure α)
    (a b : α → H) (v : H) (c : α → ℝ) (h : a =ᵐ[μ] b) :
    (∫ t, inner ℝ (a t) v * c t ∂μ) = ∫ t, inner ℝ (b t) v * c t ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]
/-- The obstacle and solution have the stated weak derivative after subtraction. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_difference_weak {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uψ u : d.X) (Gψ du : d.XStar) (Hψ U : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hU : ContinuousOn U (Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hUweak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du) :
    ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (Gψ-du).val t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((uψ-u).val t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let HP : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := ⟨fun t => Hψ t.val, hC3.1.continuousOn.domRestrict⟩
  let HU : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := ⟨fun t => U t.val, hU.domRestrict⟩
  have hψ : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (uψ.val t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] Hψ :=
    (show Hψ =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (uψ.val t)) from hC3.2.2.1).symm
  have hinc := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T u
  have hU' : U =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val t)) :=
    (show U =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u : ℝ → d.H) from hUae).trans hinc
  have hwψ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_weak_time_adapter d uψ Gψ Hψ hψ hC3.2.2.2.2.2.2.2.2
  have hwU := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_weak_time_adapter d u du U hU'.symm hUweak
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp Gψ
  have hg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp du
  have hw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_weak_path_sub p hD HP HU (fun t => Gψ.val t.val) (fun t => du.val t.val)
    hf hg hwψ hwU
  have hdreal : ((Gψ-du).val : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => Gψ.val t - du.val t) := Lp.coeFn_sub Gψ du
  have hd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_ae_time_of_real hdreal
  have hzreal := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_difference_rep d uψ u Hψ U gψ Gψ hC3 hUae
  have hz := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_ae_time_of_real hzreal
  intro v φ hφ hc hs
  have hleft := Wiener.Resolutivity.Obstacle.c9_mapIntegralsAE (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (fun t => (Gψ-du).val t.val) (fun t => Gψ.val t.val - du.val t.val)
    (fun t a => a v * φ t.val) hd
  have hright := @Wiener.Resolutivity.Obstacle.c9_innerIntegralsAE (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.H _ _ _ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((uψ-u).val t.val)) (fun t => Hψ t.val - U t.val)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) (fun t => deriv φ t.val) hz
  exact hleft.trans ((hw v φ hφ hc hs).trans (congrArg Neg.neg hright.symm))
end Wiener.Resolutivity.Obstacle
end

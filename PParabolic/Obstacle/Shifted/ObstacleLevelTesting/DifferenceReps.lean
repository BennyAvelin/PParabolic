/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9DiffRepsModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem c9_linearSubAE {α E H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure α) (j : E →L[ℝ] H) (a b z : α → E) (A B : α → H)
    (ha : ∀ᵐ t ∂μ, A t = j (a t)) (hb : ∀ᵐ t ∂μ, B t = j (b t))
    (hz : ∀ᵐ t ∂μ, z t = a t - b t) :
    ∀ᵐ t ∂μ, j (z t) = A t - B t := by
  filter_upwards [ha,hb,hz] with t hat hbt hzt
  rw [hzt,map_sub,hat,hbt]
/-- The original obstacle and solution determine the H representative of their graph difference. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_difference_rep {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uψ u : d.X) (Hψ U : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((uψ-u).val t) = Hψ t - U t := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hI := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T u
  have hU : U =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => j (u.val t)) := by
    exact Filter.EventuallyEq.trans hUae hI
  have hψ : Hψ =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => j (uψ.val t)) := hC3.2.2.1
  have hz : ((uψ-u).val : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => uψ.val t - u.val t) := Lp.coeFn_sub uψ u
  exact @Wiener.Resolutivity.Obstacle.c9_linearSubAE ℝ d.V d.H _ (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD) _ _ (PParabolic.FunctionSpaces.timeMeasure d.T) j
    (fun t => uψ.val t) (fun t => u.val t) (fun t => (uψ-u).val t) Hψ U hψ hU hz
/-- Restriction of a real-time a.e. statement to the open-time carrier. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_ae_time_of_real {T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, P t) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
  have hi : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), P t := hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi
end Wiener.Resolutivity.Obstacle
end

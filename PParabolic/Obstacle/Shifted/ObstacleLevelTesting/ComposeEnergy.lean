/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Endpoint
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ResidualIdentity
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SplitEquation
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceEnergy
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ComposeEnergyModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- The localized source residual, equation, and endpoint give the energy identity. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_energy_from_fixed_source_test {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (uψ u v w : d.X) (Gψ du : d.XStar) (Hψ U V : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (epsilon : ℝ) (he : 0 < epsilon)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hU : ContinuousOn U (Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hUweak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hC7 : ∀ w : d.X,
      (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y) * P w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hV : ContinuousOn V (Icc 0 d.T)) (hV0 : V 0 = 0)
    (hVae : V =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v : ℝ → d.H))
    (hv : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val s).val.fst.val.fst x = max (((uψ-u).val s).val.snd x - epsilon) 0)
    (hlevel : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      v.val s = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he.le⟩ (-(uψ-u).val s))
    (hvalue : ∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P u y - epsilon) 0)
    (hmask : ∀ᵐ y ∂volume.restrict d.Q, J v y =
      if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ d.T)
    (hw : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0) :
    (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
      (∫ y in d.D ×ˢ Ioo 0 t, if P v y > 0 then
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y) else 0) =
      (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
        max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ∧
    (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
      max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ≤ 0 := by
  have hres := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_residual_identity d P hP J hJ uψ Hψ gψ Gψ hC3 v w t ht hw
  have hpen := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_split_cylinder_penalized_equation d P hP J hJ u du epsilon hC7 v w t ht he hvalue hw
  have hend := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_localized_endpoint d uψ u v w Gψ du Hψ U V gψ epsilon he.le
    hC3 hU hUae hUweak hV hV0 hVae hv hlevel ⟨t,ht0,ht⟩ hw
  have hsubset : d.D ×ˢ Ioo 0 t ⊆ d.Q := by
    intro y hy
    exact ⟨hy.1,hy.2.1,lt_of_lt_of_le hy.2.2 ht⟩
  have hmask' := hmask.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl))
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_energy_of_localized_identities d epsilon t P J u v w Gψ du V he ht
    hvalue hmask' hres hpen hend
end Wiener.Resolutivity.Obstacle
end

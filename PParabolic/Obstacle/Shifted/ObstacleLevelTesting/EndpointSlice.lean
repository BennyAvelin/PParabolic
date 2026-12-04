/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DifferenceReps
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakAdapter
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.IdentifyTruncatedLevel
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DifferenceWeak
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LevelEnergy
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9EndpointModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- The fixed difference satisfies the level identity with the fixed test path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_difference_endpoint_slice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uψ u v : d.X) (Gψ du : d.XStar) (Hψ U V : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (k : ℝ) (hk : 0 ≤ k)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hU : ContinuousOn U (Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hUweak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hV : ContinuousOn V (Icc 0 d.T)) (hV0 : V 0 = 0)
    (hVae : V =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v : ℝ → d.H))
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - k) 0) :
    ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
      (∫ τ, (Gψ-du).val τ.val
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨k, hk⟩ (-(uψ-u).val τ.val))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
      (1 / 2 : ℝ) * ‖V t.val‖ ^ 2 := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let Z : ℝ → d.H := fun t => Hψ t - U t
  have hZ : ContinuousOn Z (Icc 0 d.T) := hC3.1.continuousOn.sub hU
  have hZinc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_difference_rep d uψ u Hψ U gψ Gψ hC3 hUae
  have hZae : Z =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (uψ-u) : ℝ → d.H) := by
    have hi := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T (uψ-u)
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hZinc) hi.symm
  let Zc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H) := ⟨fun t => Z t.val, hZ.domRestrict⟩
  have hZsub := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_ae_time_of_real hZinc
  have hw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_difference_weak d uψ u Gψ du Hψ U gψ hC3 hU hUae hUweak
  have hlevel := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_c8_level_identified d.dimension_pos p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T_pos
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp (uψ-u)) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp (Gψ-du)) hw Zc hZsub
  have henergy := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_endpoint_energy d (uψ-u) v k Z V hZ hV hZae hVae hv
  intro t
  have he := hlevel k hk (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t t.property.1
  have ht := henergy t.val t.property.1 t.property.2
  have hzero := henergy 0 le_rfl d.T_pos.le
  rw [hV0, norm_zero, zero_pow (by decide), mul_zero] at hzero
  change (∫ τ, (Gψ-du).val τ.val
        (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p hD ⟨k, hk⟩ (-(uψ-u).val τ.val))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) = _ at he
  change _ = (∫ x, (1 / 2 : ℝ) * (max (Z t.val x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure d.D) -
      (∫ x, (1 / 2 : ℝ) * (max (Z 0 x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure d.D) at he
  have hr : (∫ x, (1 / 2 : ℝ) * (max (Z t.val x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure d.D) -
      (∫ x, (1 / 2 : ℝ) * (max (Z 0 x - k) 0) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        (1 / 2 : ℝ) * ‖V t.val‖ ^ 2 := by rw [ht, hzero, sub_zero]
  exact he.trans hr
end Wiener.Resolutivity.Obstacle
end

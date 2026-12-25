/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
open scoped Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

/-- The scalar finite-measure inclusion from Lp to L1. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 (p : PParabolic.Exponent) (T : ℝ)
    (f : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  ((Lp.memLp f).mono_exponent (inferInstance : Fact (1 ≤ p.q)).out).toLp (fun t => f t)

private theorem rotheObservationLpToL1_ae (p : PParabolic.Exponent) (T : ℝ)
    (f : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => f t :=
  ((Lp.memLp f).mono_exponent p.q_one_lt.le).coeFn_toLp

private def rotheObservationLpToL1Linear (p : PParabolic.Exponent) (T : ℝ) :
    Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →ₗ[ℝ] Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) where
  toFun := PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T
  map_add' f g := by
    apply Lp.ext
    filter_upwards [rotheObservationLpToL1_ae p T (f + g),
      Lp.coeFn_add f g, Lp.coeFn_add (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f) (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T g),
      rotheObservationLpToL1_ae p T f, rotheObservationLpToL1_ae p T g] with t hfg hadd hsum hf hg
    rw [hfg, hadd, hsum]
    change f t + g t = PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f t + PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T g t
    rw [hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [rotheObservationLpToL1_ae p T (c • f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c (PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f), rotheObservationLpToL1_ae p T f] with t hcf hsm hsm' hf
    change PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T (c • f) t = (c • PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f) t
    rw [hcf, hsm, hsm']
    change c • f t = c • PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f t
    rw [hf]

/-- The finite-time inclusion from scalar Lp to scalar L1 is continuous. -/
private def rotheObservationLpToL1CLM (p : PParabolic.Exponent) (T : ℝ) :
    Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
  let a : ℝ≥0∞ := μ Set.univ ^ (1 - 1 / p.val)
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr ((div_le_one p.pos).mpr p.one_lt.le)) (measure_ne_top _ _)
  apply (rotheObservationLpToL1Linear p T).mkContinuous a.toReal
  intro f
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.q_one_lt.le
    (Lp.aestronglyMeasurable f)
  simp only [ENNReal.toReal_one, div_one, PParabolic.Exponent.q_toReal] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top ha) h
  rw [ENNReal.toReal_mul] at ht
  change ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T f‖ ≤ a.toReal * ‖f‖
  rw [Lp.norm_def, eLpNorm_congr_ae (rotheObservationLpToL1_ae p T f), Lp.norm_def]
  simpa only [mul_comm] using ht



def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (p : PParabolic.Exponent) (T : ℝ) (v : V) (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T (((((innerSL ℝ).flip (J v)).comp J).compLpL p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) u)

/-- The observation has the source pointwise scalar pairing as representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (p : PParabolic.Exponent) (T : ℝ) (v : V) (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation J p T v u : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => inner ℝ (J (u t)) (J v)) := by
  let L : V →L[ℝ] ℝ := ((innerSL ℝ).flip (J v)).comp J
  filter_upwards [Wiener.Resolutivity.Obstacle.rotheObservationLpToL1_ae p T ((L.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) u),
    L.coeFn_compLpL u] with t h1 h2
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheObservationLpToL1 p T ((L.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) u) t = _
  rw [h1, h2]
  rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation_weak {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : V →L[ℝ] H)
    (p : PParabolic.Exponent) (T : ℝ) (v : V) (u : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (us : ℕ → Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hw : ∀ L : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] ℝ,
      Tendsto (fun j => L (us j)) atTop (𝓝 (L u))) :
    ∀ K : Lp ℝ 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →L[ℝ] ℝ,
      Tendsto (fun j => K (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation J p T v (us j))) atTop
        (𝓝 (K (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation J p T v u))) := by
  intro K
  exact hw ((K.comp (Wiener.Resolutivity.Obstacle.rotheObservationLpToL1CLM p T)).comp
    ((((innerSL ℝ).flip (J v)).comp J).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)))
end Wiener.Resolutivity.Obstacle
end

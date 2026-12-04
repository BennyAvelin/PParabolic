/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ZeroTraceC1IBP
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ExtendC1
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
private theorem boundedContinuous_memLp {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (q : ℝ≥0∞) (f : PParabolic.Space n → ℝ)
    (hf : ContinuousOn f (closure D)) : MemLp f q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hsm : AEStronglyMeasurable f (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hf.mono subset_closure).aestronglyMeasurable hD.measurableSet
  obtain ⟨C,hC⟩ := (hDb.isCompact_closure.image_of_continuousOn hf).isBounded.exists_norm_le
  apply MemLp.of_bound hsm C
  filter_upwards [self_mem_ae_restrict hD.measurableSet] with x hx
  exact hC _ ⟨x,subset_closure hx,rfl⟩
/-- Zero-trace integration by parts for a C¹ coefficient near the bounded domain. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_zeroTrace_local_C1_ibp {n : ℕ} (p : PParabolic.Exponent) {D U : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hU : IsOpen U) (hDU : closure D ⊆ U)
    (i : Fin n) (f : PParabolic.Space n → ℝ) (hf : ContDiffOn ℝ 1 f U)
    (v : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (∫ x, f x * v.val.snd x i ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ x, fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * v.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D = 0 := by
  let hex := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_extend_C1_near_compact hDb.isCompact_closure hU hDU f hf
  let F := Classical.choose hex
  have hF := (Classical.choose_spec hex).1
  have hnear := (Classical.choose_spec hex).2
  have hFmem : MemLp F p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    Wiener.Resolutivity.Obstacle.boundedContinuous_memLp hD hDb p.dual.q F hF.continuous.continuousOn
  have hdF : Continuous (fun x => fderiv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdFmem : MemLp (fun x => fderiv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    Wiener.Resolutivity.Obstacle.boundedContinuous_memLp hD hDb p.dual.q _ hdF.continuousOn
  have hpair := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_zeroTrace_C1_ibp p hD i F hF hFmem hdFmem v
  have h1 : (∫ x, F x * v.val.snd x i ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x * v.val.snd x i ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict hD.measurableSet] with x hx
    have he : F x = f x := (hnear x (subset_closure hx)).self_of_nhds
    rw [he]
  have h2 : (∫ x, fderiv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i) * v.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) * v.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict hD.measurableSet] with x hx
    have he : fderiv ℝ F x = fderiv ℝ f x := (hnear x (subset_closure hx)).fderiv_eq
    rw [he]
  rw [h1,h2] at hpair
  exact hpair
end Wiener.Resolutivity.Obstacle
end

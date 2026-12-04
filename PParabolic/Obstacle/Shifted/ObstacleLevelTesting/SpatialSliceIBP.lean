/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.FluxSlice
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LocalC1IBP
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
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
/-- Spatial integration by parts on one source time slice. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_spatial_slice_ibp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) (ht : t ∈ Ioo 0 d.T) (v : d.V) :
    (∫ x, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t)) (v.val.fst.val.snd x)
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      -(∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,t) * v.val.fst.val.fst x
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let U : Set (PParabolic.Space n) := {x | (x,t) ∈ d.aNeighborhood}
  let f : Fin n → PParabolic.Space n → ℝ := fun i x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t) i
  let z := v.val.fst
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_flux_slice_C1 d t ht
  have hU : IsOpen U := hs.1
  have hDU : closure d.D ⊆ U := hs.2.1
  have hf : ∀ i, ContDiffOn ℝ 1 (f i) U := hs.2.2.1
  have hder : ∀ i x, x ∈ d.D → fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) i := hs.2.2.2
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have h1int (i : Fin n) : Integrable (fun x => f i x * z.val.snd x i) μ := by
    have hfi := Wiener.Resolutivity.Obstacle.boundedContinuous_memLp hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) p.dual.q (f i)
      ((hf i).continuousOn.mono hDU)
    exact hfi.integrable_mul ((Lp.memLp z.val.snd).eval_piLp i)
  have h2int (i : Fin n) : Integrable (fun x => fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * z.val.fst x) μ := by
    have hdf : ContinuousOn (fun x => fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) U :=
      ((hf i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
    have hdi := Wiener.Resolutivity.Obstacle.boundedContinuous_memLp hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) p.dual.q _ (hdf.mono hDU)
    exact hdi.integrable_mul (Lp.memLp z.val.fst)
  have hcomp (i : Fin n) : (∫ x, f i x * z.val.snd x i ∂μ) +
      (∫ x, fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * z.val.fst x ∂μ) = 0 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_zeroTrace_local_C1_ibp p hD (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) hU hDU i (f i) (hf i) z
  have hsum : (∑ i : Fin n, ∫ x, f i x * z.val.snd x i ∂μ) +
      (∑ i : Fin n, ∫ x, fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * z.val.fst x ∂μ) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun i _ => hcomp i)
  have hleft : (∫ x, inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d (x,t)) (v.val.fst.val.snd x) ∂μ) =
      ∑ i : Fin n, ∫ x, f i x * z.val.snd x i ∂μ := by
    calc
      _ = ∫ x, ∑ i : Fin n, f i x * z.val.snd x i ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply,conj_trivial]
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := integral_finsetSum Finset.univ (fun i _ => h1int i)
  have hright : (∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d (x,t) * v.val.fst.val.fst x ∂μ) =
      ∑ i : Fin n, ∫ x, fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * z.val.fst x ∂μ := by
    calc
      _ = ∫ x, ∑ i : Fin n, fderiv ℝ (f i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * z.val.fst x ∂μ := by
        apply integral_congr_ae
        filter_upwards [self_mem_ae_restrict hD.measurableSet] with x hx
        change (∑ i : Fin n, (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) i) * z.val.fst x = _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => congrArg (fun a : ℝ => a * z.val.fst x) (hder i x hx).symm)
      _ = _ := integral_finsetSum Finset.univ (fun i _ => h2int i)
  rw [← hleft, ← hright] at hsum
  linarith only [hsum]
end Wiener.Resolutivity.Obstacle
end

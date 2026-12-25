/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.EulerDualBudget
public import PParabolic.Existence.Rothe.EulerBarDualIntegrability
public import PParabolic.Existence.Rothe.Legacy.CDataEvolutionNorms
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Obstacle.Shifted.EulerUniformOperatorAE
import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualBudgetGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualBudgetGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
private theorem clm_uniform_growth {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : V → X) (q : V → Y),
      (∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) → (∀ v, ‖q v‖ ≤ H) →
      ∀ v, ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro f q hf hp v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) + ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

private theorem cDataEulerUniformCombine {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
      (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d),
      (∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val-1))) →
      (∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H) →
      ∀ v, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤ M * (1 + ‖v‖ ^ (p.val-1)) := by
  let : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDualPrecomposition (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure d.D) p.dual.q p.q)
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxMap d
  obtain ⟨M, hM, hcombine⟩ := @clm_uniform_growth d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) (StrongDual ℝ d.V)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
    F P (p.val-1) K H hK hH
  refine ⟨M, hM, ?_⟩
  intro epsilon he t ht hf hp v
  change ‖F (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v) + P (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v)‖ ≤ _
  exact hcombine _ _ hf hp v


private def eulerOperatorNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t‖

private theorem eulerUniformOperatorGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (v : d.V),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        eulerOperatorNorm d epsilon he v t ≤ M * (1 + ‖v‖ ^ (p.val - 1)) := by
  obtain ⟨A, H, hA, hH, hs⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficients_uniform_ae d
  obtain ⟨K, hK, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_uniform_growth d A hA
  let H' := H * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / p.dual.val)
  have hH' : 0 ≤ H' := by positivity
  obtain ⟨M, hM, hcombine⟩ := cDataEulerUniformCombine d K H' hK hH'
  refine ⟨M, hM, ?_⟩
  intro epsilon he v
  filter_upwards [hs, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v] with t hslice ht heq
  have ha : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.aExtension (x,t)‖ ≤ A := hslice.mono fun _ h => h.1
  have hh : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H := hslice.mono fun _ h => h.2
  have hp : ∀ w, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht w‖ ≤ H' :=
    fun w => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht H hH hh w
  change ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t‖ ≤ _
  rw [← heq ht]
  exact hcombine epsilon he t ht (hk t ht ha) hp v

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u t‖

/-- Equality of the operator-path norms holds on the common representative set. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm
        (↑d : PParabolic.RotheData n p) epsilon he N hN u := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBAtBarPath_toEvolutionData_ae d epsilon he N hN u] with t ht
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm
  rw [ht]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_norm d _

private theorem eulerBAtBarUniformGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t ≤
          M * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ (p.val - 1)) := by
  obtain ⟨M, hM, hgrowth⟩ := eulerUniformOperatorGrowth d
  refine ⟨M, hM, ?_⟩
  intro epsilon he N hN u
  have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ k : Fin N,
      eulerOperatorNorm d epsilon he (u k.succ) t ≤ M * (1 + ‖u k.succ‖ ^ (p.val-1)) :=
    ae_all_iff.mpr fun k => hgrowth epsilon he (u k.succ)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) d.T)), t ∈ Set.Ioo (0 : ℝ) d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hall, htime] with t ht htime
  let tt : PParabolic.FunctionSpaces.Evolution.Time 0 d.T := ⟨t, htime⟩
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN tt
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath_cell d epsilon he N hN u k t hk
  have hv : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t = u k.succ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t, ⟨htime.1, htime.2.le⟩⟩ hk
  rw [hv]
  have hnorm : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t =
      eulerOperatorNorm d epsilon he (u k.succ) t := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm eulerOperatorNorm
    rw [hb]
  rw [hnorm]
  exact ht k

private theorem eulerRpowSum (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

private theorem eulerGrowthConjugateBound (p : PParabolic.Exponent) (M x : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) :
    (M * (1 + x ^ (p.val - 1))) ^ p.conjugate ≤
      (M ^ p.conjugate * (2 : ℝ) ^ p.conjugate) * (1 + x ^ p.val) := by
  have hs : 0 ≤ x ^ (p.val - 1) := Real.rpow_nonneg hx _
  have hc : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have hsum := eulerRpowSum p.conjugate 1 (x ^ (p.val - 1)) hc (by norm_num) hs
  have hpower : (x ^ (p.val - 1)) ^ p.conjugate = x ^ p.val := by
    rw [← Real.rpow_mul hx]
    congr 1
    change (p.val - 1) * (p.val / (p.val - 1)) = p.val
    exact mul_div_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
  rw [Real.one_rpow, hpower] at hsum
  rw [Real.mul_rpow hM (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hM _)).trans_eq (by ring)


private theorem eulerBAtBar_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath
  apply memLp_finsetSum
  intro k _
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_memLp d epsilon he (u k.succ)).indicator (by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell
    exact measurableSet_Ioc.nullMeasurableSet)




private theorem eulerBAtBarNormPower_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t ^ p.conjugate)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  have h := eulerBAtBar_memLp d epsilon he N hN u
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  exact hpow

private theorem eulerSourceBar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN t
  have hcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hcell]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩ hk



private theorem eulerBarPower_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile d.T_pos hN
    (fun k => u k.succ) p.val
  apply h.congr
  exact Filter.Eventually.of_forall fun t =>
    congrArg (fun x : d.V => ‖x‖ ^ p.val) (eulerSourceBar_eq_step d N hN u t).symm


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarIntegralGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  obtain ⟨M, hM, hgrowth⟩ := Wiener.Resolutivity.Obstacle.eulerBAtBarUniformGrowth d
  let C := M ^ p.conjugate * (2 : ℝ) ^ p.conjugate
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hBint : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    have h := Wiener.Resolutivity.Obstacle.eulerBAtBarNormPower_integrable d epsilon he N hN u
    rw [← hmap, emb.integrable_map_iff] at h
    exact h
  have hVint := Wiener.Resolutivity.Obstacle.eulerBarPower_integrable d N hN u
  have hmajor := ((integrable_const (1 : ℝ)).add hVint).const_mul C
  have hAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ≤
        M * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ (p.val-1)) := by
    have h := hgrowth epsilon he N hN u
    rw [← hmap, emb.ae_map_iff] at h
    exact h
  have hle : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        C * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_mono_ae hBint hmajor
    filter_upwards [hAE] with t ht
    have hx : 0 ≤ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ := norm_nonneg _
    have ht' : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val := by
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm
      exact norm_nonneg _
    have hpow := Real.rpow_le_rpow ht' ht (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    exact hpow.trans (Wiener.Resolutivity.Obstacle.eulerGrowthConjugateBound p M _ hM hx)
  calc
    _ ≤ _ := hle
    _ = C * ((∫ _t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (1 : ℝ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      rw [integral_const_mul, integral_add (integrable_const _) hVint]
    _ = _ := by
      have hone : (∫ _t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (1 : ℝ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = d.T := by
        have h := @PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp 0 d.T (fun _ : ℝ => (1 : ℝ))
        simpa [d.T_pos.le] using h
      rw [hone]


private theorem eulerBAtBarIntegral_of_graph_budget {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V) (B : ℝ),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ C * (d.T + B) := by
  obtain ⟨C, hC, hb⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarIntegralGrowth d
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u B hgraph
  have hs : d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      d.T + B := by linarith only [hgraph]
  exact (hb epsilon he N hN u).trans (mul_le_mul_of_nonneg_left hs hC)

private theorem eulerUniformAveragePowerContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (r : PParabolic.Exponent) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f t‖ ^ r.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ‖f t‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) t‖ ^ r.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
  exact PParabolic.Existence.Internal.Replacement.sum_uniformTimeAverage_rpow_le hT hN r hf



private theorem eulerUniformAverageNormContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (r : PParabolic.Exponent) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) r.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ eLpNorm f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hp : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) r.q
  have h := eulerUniformAveragePowerContraction T hT N hN r f hf
  have hq0 : r.q ≠ 0 := (ENNReal.ofReal_pos.mpr r.pos).ne'
  rw [hp.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top,
    hf.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top, PParabolic.Exponent.q_toReal]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) h (inv_nonneg.mpr r.pos.le))

private theorem eulerCell_restrict_volume {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) =
      volume.restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hn
  have hmul : (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T := by
    dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    field_simp
  have hnum : ((k.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast k.isLt
  have hup : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≤ d.T := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hnum htau.le
  have hsub : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k ⊆ Set.Ioc (0 : ℝ) d.T := by
    intro t ht
    change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN at ht
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) htau.le) ht.1,
      ht.2.trans hup⟩
  have hm : MeasurableSet (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell
    exact measurableSet_Ioc
  rw [PParabolic.FunctionSpaces.timeMeasure, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict hm, Set.inter_eq_self_of_subset_left hsub]


private theorem eulerCellIntegralTransport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → E) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, f t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ) := by
  rw [eulerCell_restrict_volume, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
    zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell]


private theorem eulerCellMean_eq_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → E) (k : Fin N) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, f t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage d.T_pos hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) k := by
  rw [eulerCellIntegralTransport d N hN f k]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep,
    sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]


private theorem eulerPPath_eq_uniform {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V)
      (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val =
        @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
          (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val) t := by
  intro N hN f t
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN t
  have hc : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, Set.mem_Ioc] using hk
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath_cell d N hN f k t.val hk]
  change _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
    (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
      (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val)) t
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hc]
  exact @eulerCellMean_eq_uniform (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) n p d N hN f k


private theorem eulerPPath_power_contraction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
      MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ^ r.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  intro N hN r f hf
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.memLp_map_measure_iff] at hf
    exact hf
  have h := @eulerUniformAveragePowerContraction (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN r
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
          (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val) t‖ ^ r.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun x : StrongDual ℝ d.V => ‖x‖ ^ r.val) (eulerPPath_eq_uniform d N hN f t)
    _ ≤ _ := h


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_norm_contraction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (r : PParabolic.Exponent) (f : ℝ → StrongDual ℝ d.V),
      MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
        r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro N hN r f hf
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.memLp_map_measure_iff] at hf
    exact hf
  have h := @Wiener.Resolutivity.Obstacle.eulerUniformAverageNormContraction (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN r
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
      r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    eLpNorm (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall (Wiener.Resolutivity.Obstacle.eulerPPath_eq_uniform d N hN f)
  exact he.le.trans h


private theorem eulerCellMean_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (f g : ℝ → E)
    (hfg : ∀ t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, f t = g t) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, f t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, g t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  apply congrArg (fun x : E => (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • x)
  exact setIntegral_congr_fun (by unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell; exact measurableSet_Ioc) hfg

private theorem eulerBAtBar_cellAverage {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V) (k : Fin N),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k := by
  intro epsilon he N hN u k
  exact @eulerCellMean_congr (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) n p d N hN k
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ))
    (fun t ht => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath_cell d epsilon he N hN u k t ht)




def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t‖

/-- Cell averaging removes the null-set choice in the operator representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (t : ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm
        (↑d : PParabolic.RotheData n p) epsilon he N hN u t := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath_eq_eulerPPath]
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerPPath
  congr 1

private theorem eulerUniformBarOperatorGrowth {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta H : ℝ) (hA : 0 ≤ A)
    (hDelta : 0 ≤ Delta) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t ≤
          M * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ (p.val - 1)) := by
  obtain ⟨M, hM, hgrowth⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformOperatorAE p center radius A Delta H hA hDelta hH
  refine ⟨M, hM, ?_⟩
  intro d hc hr hdel hprod epsilon he N hN u
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ k : Fin N,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t‖ ≤ M * (1 + ‖u k.succ‖ ^ (p.val-1)) :=
    ae_all_iff.mpr fun k => hgrowth d hc hr hdel hprod epsilon he (u k.succ)
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) d.T)), t ∈ Set.Ioo (0 : ℝ) d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hall, htime] with t ht htime
  let tt : PParabolic.FunctionSpaces.Evolution.Time 0 d.T := ⟨t, htime⟩
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN tt
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath_cell d epsilon he N hN u k t hk
  have hv : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t = u k.succ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t, ⟨htime.1, htime.2.le⟩⟩ hk
  rw [hv]
  change ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u t‖ ≤ _
  rw [hb]
  exact ht k

/-- Uniform conjugate-power bound for the source operator on the Euler bar path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformBAtBarIntegralGrowth {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta H : ℝ) (hA : 0 ≤ A)
    (hDelta : 0 ≤ Delta) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  obtain ⟨M, hM, hgrowth⟩ := Wiener.Resolutivity.Obstacle.eulerUniformBarOperatorGrowth p center radius A Delta H hA hDelta hH
  let C := M ^ p.conjugate * (2 : ℝ) ^ p.conjugate
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  intro d hc hr hdel hprod epsilon he N hN u
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hBint : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    have h := Wiener.Resolutivity.Obstacle.eulerBAtBarNormPower_integrable d epsilon he N hN u
    rw [← hmap, emb.integrable_map_iff] at h
    exact h
  have hVint := Wiener.Resolutivity.Obstacle.eulerBarPower_integrable d N hN u
  have hmajor := ((integrable_const (1 : ℝ)).add hVint).const_mul C
  have hAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ≤
        M * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ (p.val-1)) := by
    have h := hgrowth d hc hr hdel hprod epsilon he N hN u
    rw [← hmap, emb.ae_map_iff] at h
    exact h
  have hle : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        C * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_mono_ae hBint hmajor
    filter_upwards [hAE] with t ht
    have hx : 0 ≤ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ := norm_nonneg _
    have ht' : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val := by
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm
      exact norm_nonneg _
    have hpow := Real.rpow_le_rpow ht' ht (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    exact hpow.trans (Wiener.Resolutivity.Obstacle.eulerGrowthConjugateBound p M _ hM hx)
  calc
    _ ≤ _ := hle
    _ = C * ((∫ _t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (1 : ℝ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      rw [integral_const_mul, integral_add (integrable_const _) hVint]
    _ = _ := by
      have hone : (∫ _t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (1 : ℝ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = d.T := by
        have h := @PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp 0 d.T (fun _ : ℝ => (1 : ℝ))
        simpa [d.T_pos.le] using h
      rw [hone]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarIntegralGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  obtain ⟨C, hC, hg⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarIntegralGrowth d
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u
  have hp := Wiener.Resolutivity.Obstacle.eulerPPath_power_contraction d N hN p.dual
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) (Wiener.Resolutivity.Obstacle.eulerBAtBar_memLp d epsilon he N hN u)
  have hp' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    simpa only [PParabolic.Exponent.dual_val, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm] using hp
  exact hp'.trans (hg epsilon he N hN u)

private theorem eulerDerivativePairingFromCells {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hstep : (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k))
    (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T) (hk : t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) (w : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t w =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t w -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t w := by
  have hd : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_cell d N hN u k t.val hk
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource_cell d epsilon he N hN u k t hk
  have hq := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource_cell d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k t hk
  have hs := congrArg (fun L : StrongDual ℝ d.V => L w) (hstep k)
  have hmean := eulerBAtBar_cellAverage d epsilon he N hN u k
  have hdw := congrArg (fun L : StrongDual ℝ d.V => L w) hd
  have hbw := congrArg (fun L : StrongDual ℝ d.V => L w) hb
  have hew := congrArg (fun L : StrongDual ℝ d.V => L w) hmean
  have hqw := congrArg (fun L : StrongDual ℝ d.V => L w) hq
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k w + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k w =
    _ at hs
  linarith only [hs, hdw, hbw, hew, hqw]


private theorem eulerDerivativePairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hstep : (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k))
    (t : Set.Ioc (0 : ℝ) d.T) (w : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t w =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t w -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t w := by
  have hex := @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover_Ioc n p d N hN t
  rcases hex with ⟨k, hk⟩
  exact eulerDerivativePairingFromCells d epsilon he N hN u hstep k t hk w

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a b : StrongDual ℝ d.V) : StrongDual ℝ d.V := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact a - b

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hstep : (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k))
    (t : Set.Ioc (0 : ℝ) d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity
    (↑d : PParabolic.RotheData n p) epsilon he N hN u
    (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_step d epsilon he N hN u k (hstep k)) t
  have hq := congrArg (fun f : d.XStar => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN f.val t)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource_toEvolutionData d epsilon he N hN u t
  have hr := congrArg₂ (fun a b : StrongDual ℝ d.V => a - b) hq hb
  exact (congrFun (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource_eq_eulerDSource d N hN u) t).trans (h.trans hr.symm)


def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t‖

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm
      (↑d : PParabolic.RotheData n p) N hN u t := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_eulerDStepPath]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_dual_norm d _

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourcePath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : ℝ → StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)

private def eulerQAverageNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourcePath d) t‖

private def eulerDualNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a : StrongDual ℝ d.V) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖a‖

private theorem eulerDualNorm_difference {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a b : StrongDual ℝ d.V) :
    eulerDualNorm d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d a b) ≤ eulerDualNorm d a + eulerDualNorm d b := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact norm_sub_le a b

private theorem eulerDStepNorm_le {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (hstep : (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k))
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ≤ eulerQAverageNorm d N hN t.val +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val := by
  let tt : Set.Ioc (0 : ℝ) d.T := ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity d epsilon he N hN u hstep tt
  have heq := congrArg (eulerDualNorm d) h
  have hle := eulerDualNorm_difference d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) tt)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u tt)
  change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val = _ at heq
  change _ ≤ eulerQAverageNorm d N hN t.val + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val at hle
  exact heq.le.trans hle


def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  exact ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourcePath d t‖

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t = PParabolic.Existence.Internal.Existence.Rothe.eulerQNorm
      (↑d : PParabolic.RotheData n p) t := by
  exact congrArg (fun f : d.XStar => ‖f.val t‖) (PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData d)

private theorem eulerQAverageIntegral_le {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, eulerQAverageNorm d N hN t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let F := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourcePath d
  have hmem : MemLp F p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
  have h := eulerPPath_power_contraction d N hN p.dual F hmem
  rw [PParabolic.Exponent.dual_val] at h
  exact h


private theorem eulerFiniteIndicatorMemLp {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (q : ℝ≥0∞) (v : Fin N → E) :
    MemLp (fun t => ∑ k : Fin N, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
      (fun _ : ℝ => v k) t) q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply memLp_finsetSum
  intro k _
  exact (memLp_const (v k)).indicator (by unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell; exact measurableSet_Ioc.nullMeasurableSet)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStep_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact @Wiener.Resolutivity.Obstacle.eulerFiniteIndicatorMemLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) n p d N hN p.dual.q
    (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact @Wiener.Resolutivity.Obstacle.eulerFiniteIndicatorMemLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) n p d N hN p.dual.q
    (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k)


private theorem eulerDStepPower_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStep_memLp d N hN u
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow


private theorem eulerPAtBarPower_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_memLp d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow

private theorem eulerQAveragePower_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      eulerQAverageNorm d N hN t.val ^ p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  have h := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_memLp n p d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourcePath d)
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepIntegralGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V), (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + C *
          (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := by
  have hprovider := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarIntegralGrowth d
  obtain ⟨C, hC, hg⟩ := hprovider
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u hs
  have hD := Wiener.Resolutivity.Obstacle.eulerDStepPower_integrable d N hN u
  have hQ := Wiener.Resolutivity.Obstacle.eulerQAveragePower_integrable d N hN
  have hB := Wiener.Resolutivity.Obstacle.eulerPAtBarPower_integrable d epsilon he N hN u
  have hmaj := (hQ.add hB).const_mul ((2 : ℝ) ^ p.conjugate)
  have hr : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have h2 : 0 ≤ (2 : ℝ) ^ p.conjugate := Real.rpow_nonneg (by norm_num) _
  have hpoint : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate ≤
        (2 : ℝ) ^ p.conjugate *
          (Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val ^ p.conjugate +
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate) := by
    intro t
    have hD0 : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val := by unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm; exact norm_nonneg _
    have hQ0 : 0 ≤ Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val := by unfold Wiener.Resolutivity.Obstacle.eulerQAverageNorm; exact norm_nonneg _
    have hB0 : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val := by unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm; exact norm_nonneg _
    exact (Real.rpow_le_rpow hD0 (Wiener.Resolutivity.Obstacle.eulerDStepNorm_le d epsilon he N hN u hs t) hr.le).trans
      (Wiener.Resolutivity.Obstacle.eulerRpowSum p.conjugate _ _ hr hQ0 hB0)
  have hint := integral_mono_ae hD hmaj (Filter.Eventually.of_forall hpoint)
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (2 : ℝ) ^ p.conjugate *
        (Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val ^ p.conjugate +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hint
    _ = (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by rw [integral_const_mul, integral_add hQ hB]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (Wiener.Resolutivity.Obstacle.eulerQAverageIntegral_le d N hN) (hg epsilon he N hN u)) h2


private theorem eulerQSourcePath_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQSourcePath d) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  exact Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))

private theorem eulerQNormPower_integrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  have h := eulerQSourcePath_memLp d
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  rw [← hmap, emb.integrable_map_iff] at hpow
  exact hpow


private theorem eulerUniformAverageL1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤
    ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  have htau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hT hN
  have hcell : ∀ k : Fin N, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N *
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k‖ ≤
      ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) := by
    intro k
    have hn := norm_integral_le_integral_norm (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)) f
    calc
      _ = ‖∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr htau.le)]
        rw [← mul_assoc, mul_inv_cancel₀ htau.ne', one_mul]
      _ ≤ _ := hn
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hcell k
  have hsum : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N *
      (∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k‖) ≤
      ∫ t, ‖f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    rw [Finset.mul_sum]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hT hN _ hf.norm]
    exact hs
  have heq := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) (1 : ℝ)
  simp only [Real.rpow_one] at heq
  change (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) t‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ _
  rw [heq]
  exact hsum


private theorem eulerUniformAverageLinf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : MemLp f (∞ : ℝ≥0∞) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ eLpNorm f ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T
  let K := (eLpNorm f ∞ μ).toReal
  have htop : eLpNorm f ∞ μ ≠ ∞ := hf.eLpNorm_ne_top
  have hnorm : ∀ᵐ t ∂μ, ‖f t‖ ≤ K := by
    have heq : eLpNormEssSup f μ = ENNReal.ofReal K := by
      calc
        eLpNormEssSup f μ = eLpNorm f ∞ μ := (eLpNorm_exponent_top hf.aestronglyMeasurable).symm
        _ = ENNReal.ofReal K := (ENNReal.ofReal_toReal htop).symm
    filter_upwards [enorm_ae_le_eLpNormEssSup (f := f) μ] with t ht
    have ht' : ENNReal.ofReal ‖f t‖ ≤ ENNReal.ofReal K := by
      simpa only [ofReal_norm, heq] using ht
    exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ K from ENNReal.toReal_nonneg)).mp ht'
  have hcell : ∀ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k‖ ≤ K := by
    intro k
    let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)
    let _ : IsFiniteMeasure ν := by dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
    have htau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hT hN
    have hmass := PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hT hN k).le
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] at hmass
    have ha : ∀ᵐ t ∂ν, ‖f t‖ ≤ K := ae_restrict_of_ae hnorm
    calc
      _ = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ * ‖∫ t, f t ∂ν‖ := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr htau.le)]
      _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N * K) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr htau.le)
        simpa only [ν, hmass, mul_comm K] using norm_integral_le_of_norm_le_const (μ := ν) ha
      _ = K := inv_mul_cancel_left₀ htau.ne' K
  have hprofile : ∀ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f t‖ ≤ K := by
    intro t
    exact hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t)
  have hm : AEStronglyMeasurable
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) μ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hT hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  have hs : eLpNormEssSup (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) μ ≤
      ENNReal.ofReal K := eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hprofile)
  exact hs.trans_eq (ENNReal.ofReal_toReal htop)


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_L1_contraction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V),
      Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  intro N hN f hf
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.integrable_map_iff] at hf
    exact hf
  have h := @Wiener.Resolutivity.Obstacle.eulerUniformAverageL1 (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
          (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val) t‖
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun x : StrongDual ℝ d.V => ‖x‖) (Wiener.Resolutivity.Obstacle.eulerPPath_eq_uniform d N hN f t)
    _ ≤ _ := h


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_Linf_contraction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V),
      MemLp f (∞ : ℝ≥0∞) (PParabolic.FunctionSpaces.timeMeasure d.T) →
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
        ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro N hN f hf
  let emb := MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.memLp_map_measure_iff] at hf
    exact hf
  have h := @Wiener.Resolutivity.Obstacle.eulerUniformAverageLinf (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) inferInstance d.T d.T_pos N hN
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.val)
      ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    eLpNorm (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) 0 d.T d.T_pos N hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val)) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall (Wiener.Resolutivity.Obstacle.eulerPPath_eq_uniform d N hN f)
  exact he.le.trans h

/-- Uniform averaged-operator growth on the source Euler path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformPAtBarIntegralGrowth {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta H : ℝ) (hA : 0 ≤ A)
    (hDelta : 0 ≤ Delta) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have hprovider := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformBAtBarIntegralGrowth p center radius A Delta H hA hDelta hH
  obtain ⟨C, hC, hg⟩ := hprovider
  refine ⟨C, hC, ?_⟩
  intro d hc hradius hdel hprod epsilon he N hN u
  have hp := Wiener.Resolutivity.Obstacle.eulerPPath_power_contraction d N hN p.dual
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) (Wiener.Resolutivity.Obstacle.eulerBAtBar_memLp d epsilon he N hN u)
  have hp' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    simpa only [PParabolic.Exponent.dual_val, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm] using hp
  exact hp'.trans (hg d hc hradius hdel hprod epsilon he N hN u)

/-- Uniform discrete-derivative growth for the actual source Euler equation. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformDStepIntegralGrowth {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta H : ℝ) (hA : 0 ≤ A)
    (hDelta : 0 ≤ Delta) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N+1) → d.V), (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + C *
          (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := by
  have hprovider := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformPAtBarIntegralGrowth p center radius A Delta H hA hDelta hH
  obtain ⟨C, hC, hg⟩ := hprovider
  refine ⟨C, hC, ?_⟩
  intro d hc hradius hdel hprod epsilon he N hN u hs
  have hD := Wiener.Resolutivity.Obstacle.eulerDStepPower_integrable d N hN u
  have hQ := Wiener.Resolutivity.Obstacle.eulerQAveragePower_integrable d N hN
  have hB := Wiener.Resolutivity.Obstacle.eulerPAtBarPower_integrable d epsilon he N hN u
  have hmaj := (hQ.add hB).const_mul ((2 : ℝ) ^ p.conjugate)
  have hr : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have h2 : 0 ≤ (2 : ℝ) ^ p.conjugate := Real.rpow_nonneg (by norm_num) _
  have hpoint : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate ≤
        (2 : ℝ) ^ p.conjugate *
          (Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val ^ p.conjugate +
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate) := by
    intro t
    have hD0 : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val := by unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm; exact norm_nonneg _
    have hQ0 : 0 ≤ Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val := by unfold Wiener.Resolutivity.Obstacle.eulerQAverageNorm; exact norm_nonneg _
    have hB0 : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val := by unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm; exact norm_nonneg _
    exact (Real.rpow_le_rpow hD0 (Wiener.Resolutivity.Obstacle.eulerDStepNorm_le d epsilon he N hN u hs t) hr.le).trans
      (Wiener.Resolutivity.Obstacle.eulerRpowSum p.conjugate _ _ hr hQ0 hB0)
  have hint := integral_mono_ae hD hmaj (Filter.Eventually.of_forall hpoint)
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (2 : ℝ) ^ p.conjugate *
        (Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val ^ p.conjugate +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hint
    _ = (2 : ℝ) ^ p.conjugate *
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, Wiener.Resolutivity.Obstacle.eulerQAverageNorm d N hN t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by rw [integral_const_mul, integral_add hQ hB]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (Wiener.Resolutivity.Obstacle.eulerQAverageIntegral_le d N hN) (hg d hc hradius hdel hprod epsilon he N hN u)) h2


end Wiener.Resolutivity.Obstacle
end

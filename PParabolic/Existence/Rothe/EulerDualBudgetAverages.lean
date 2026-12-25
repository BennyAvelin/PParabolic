/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerDualBudgetGrowth
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.FunctionSpaces.TimeDependent.UniformPartition
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Integrability, averaging, and cell-transport estimates for the Euler dual budget. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- A power of a sum is controlled by the sum of the powers. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum (r a b : ℝ) (hr : 0 < r)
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

/-- The conjugate power of the Euler growth bound has p-power growth. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGrowthConjugateBound (p : PParabolic.Exponent) (M x : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) :
    (M * (1 + x ^ (p.val - 1))) ^ p.conjugate ≤
      (M ^ p.conjugate * (2 : ℝ) ^ p.conjugate) * (1 + x ^ p.val) := by
  have hs : 0 ≤ x ^ (p.val - 1) := Real.rpow_nonneg hx _
  have hc : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have hsum := PParabolic.Existence.Internal.Existence.Rothe.eulerRpowSum p.conjugate 1 (x ^ (p.val - 1)) hc (by norm_num) hs
  have hpower : (x ^ (p.val - 1)) ^ p.conjugate = x ^ p.val := by
    rw [← Real.rpow_mul hx]
    congr 1
    change (p.val - 1) * (p.val / (p.val - 1)) = p.val
    exact mul_div_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
  rw [Real.one_rpow, hpower] at hsum
  rw [Real.mul_rpow hM (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hM _)).trans_eq (by ring)

/-- The piecewise constant Euler operator belongs to the dual time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBar_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) p.dual.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath
  apply memLp_finsetSum
  intro k _
  exact (PParabolic.Existence.Internal.Existence.Rothe.eulerB_memLp d epsilon he (u k.succ)).indicator (by
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCell
    exact (measurableSet_Ioc : MeasurableSet (Set.Ioc (_ : ℝ) _)).nullMeasurableSet)

/-- The conjugate power of the piecewise constant Euler operator is integrable. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNormPower_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    Integrable (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t ^ p.conjugate)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBar_memLp d epsilon he N hN u
  have hq0 : p.dual.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.dual.pos).ne'
  have hpow := h.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  rw [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] at hpow
  exact hpow

/-- The right-continuous Euler bar path agrees with the uniform step profile. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN t
  have hcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.Existence.Internal.Existence.Rothe.eulerCell,
      Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hcell]
  simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource] using
    (PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k
      ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩ hk)

/-- The p-power of the Euler bar path is integrable. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBarPower_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile d.T_pos hN
    (fun k => u k.succ) p.val
  apply h.congr
  exact Filter.Eventually.of_forall fun t =>
    congrArg (fun x : d.V => ‖x‖ ^ p.val) (PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBar_eq_step d N hN u t).symm

/-- The Euler operator path has a dual-power integral bound in terms of the graph path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarIntegralGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
        C * (d.T + ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  obtain ⟨M, hM, hgrowth⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarUniformGrowth d
  let C := M ^ p.conjugate * (2 : ℝ) ^ p.conjugate
  have hC : 0 ≤ C :=
    mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hBint : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    have h := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNormPower_integrable d epsilon he N hN u
    rw [← hmap, emb.integrable_map_iff] at h
    exact h
  have hVint := PParabolic.Existence.Internal.Existence.Rothe.eulerBarPower_integrable d N hN u
  have hmajor := ((integrable_const (1 : ℝ)).add hVint).const_mul C
  have hAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ≤
        M * (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ (p.val-1)) := by
    have h := hgrowth epsilon he N hN u
    rw [← hmap, emb.ae_map_iff] at h
    exact h
  have hle : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        C * (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_mono_ae hBint hmajor
    filter_upwards [hAE] with t ht
    have hx : 0 ≤ ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ := norm_nonneg _
    have ht' : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val := by
      unfold PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm
      exact norm_nonneg _
    have hpow := Real.rpow_le_rpow ht' ht
      (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    exact hpow.trans (PParabolic.Existence.Internal.Existence.Rothe.eulerGrowthConjugateBound p M _ hM hx)
  calc
    _ ≤ _ := hle
    _ = C * ((∫ _t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (1 : ℝ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
      rw [integral_const_mul, integral_add (integrable_const _) hVint]
    _ = _ := by
      have hone : (∫ _t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (1 : ℝ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = d.T := by
        have h := @PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp 0 d.T
          (fun _ : ℝ => (1 : ℝ))
        simpa [d.T_pos.le] using h
      rw [hone]

/-- A graph-path integral budget gives the corresponding Euler operator budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarIntegral_of_graph_budget {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ),
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ C * (d.T + B) := by
  obtain ⟨C, hC, hb⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarIntegralGrowth d
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN u B hgraph
  have hs : d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ d.T + B := by
    linarith only [hgraph]
  exact (hb epsilon he N hN u).trans (mul_le_mul_of_nonneg_left hs hC)

/-- Uniform time averaging is contractive for powers between one and infinity. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAveragePowerContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T)
    (N : ℕ) (hN : 1 ≤ N) (r : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f t‖ ^ r.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ‖f t‖ ^ r.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) t‖ ^ r.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
  exact PParabolic.Existence.Internal.Replacement.sum_uniformTimeAverage_rpow_le hT hN r hf

/-- Uniform time averaging is contractive in the corresponding Lp norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAverageNormContraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 < T)
    (N : ℕ) (hN : 1 ≤ N) (r : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) r.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤
      eLpNorm f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hp : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN f) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f) r.q
  have h := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAveragePowerContraction T hT N hN r f hf
  have hq0 : r.q ≠ 0 := (ENNReal.ofReal_pos.mpr r.pos).ne'
  rw [hp.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top,
    hf.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top, PParabolic.Exponent.q_toReal]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) h
    (inv_nonneg.mpr r.pos.le))

/-- Restricting time measure to an Euler cell agrees with ambient Lebesgue measure. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell_restrict_volume {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) =
      volume.restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos hn
  have hmul : (N : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN = d.T := PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N d N hN
  have hnum : ((k.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast k.isLt
  have hup : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN ≤ d.T := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hnum htau.le
  have hsub : PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k ⊆ Set.Ioc (0 : ℝ) d.T := by
    intro t ht
    change (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN at ht
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) htau.le) ht.1,
      ht.2.trans hup⟩
  have hm : MeasurableSet (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := by
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCell
    exact measurableSet_Ioc
  rw [PParabolic.FunctionSpaces.timeMeasure, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict hm, Set.inter_eq_self_of_subset_left hsub]

/-- Integrals over a source Euler cell transport to the matching time slice. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegralTransport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → E) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, f t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ) := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCell_restrict_volume, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
    zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.Existence.Internal.Existence.Rothe.eulerCell]

/-- The normalized source cell integral equals the uniform time average. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellMean_eq_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → E) (k : Fin N) :
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
      (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k, f t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage d.T_pos hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) k := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerCellIntegralTransport d N hN f k]
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep,
    sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau]

/-- The step path of cell averages is the uniform time-average profile. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_eq_uniform {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V)
      (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T),
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val =
        @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d)
          0 d.T d.T_pos N hN
          (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val) t := by
  intro N hN f t
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN t
  have hc : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.Existence.Internal.Existence.Rothe.eulerCell,
      Set.mem_Ioc] using hk
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_cell d N hN f k t.val hk]
  change _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
    (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d)
      0 d.T d.T_pos N hN
      (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val)) t
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hc]
  exact @PParabolic.Existence.Internal.Existence.Rothe.eulerCellMean_eq_uniform (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d) n p d N hN f k

/-- Cell averaging contracts the p-power integral of a dual-valued source path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_power_contraction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d
    ∀ (N : ℕ) (hN : 1 ≤ N) (r : PParabolic.Exponent)
      (f : ℝ → StrongDual ℝ d.V),
      MemLp f r.q (PParabolic.FunctionSpaces.timeMeasure d.T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f t.val‖ ^ r.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ^ r.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
  intro N hN r f hf
  let emb := MeasurableEmbedding.subtype_coe
    (s := Set.Ioo (0 : ℝ) d.T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) = PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    rfl
  have hf' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) r.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    rw [← hmap, emb.memLp_map_measure_iff] at hf
    exact hf
  have h := @PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAveragePowerContraction (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d) inferInstance d.T d.T_pos N hN r
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) hf'
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerDualBudgetAveragesDualNormedSpace d)
          0 d.T d.T_pos N hN
          (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f s.val) t‖ ^ r.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun x : StrongDual ℝ d.V => ‖x‖ ^ r.val)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_eq_uniform d N hN f t)
    _ ≤ _ := h

end Wiener.Existence.Rothe
end


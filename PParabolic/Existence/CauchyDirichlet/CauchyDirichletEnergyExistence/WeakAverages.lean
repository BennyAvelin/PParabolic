/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Integrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SourceFamily
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- Strong convergence of the literal time-cell averages. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_uniform_time_average_strong
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a < b) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j)) atTop (𝓝 0))
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ hQ : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      Tendsto (fun j => (hQ j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f))
        atTop (𝓝 (hf.toLp f)) := by
  classical
  let P : ℕ → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition a b hab := fun j => {
    Cell := Fin (K j)
    left := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (hK j) k.castSucc
    right := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (hK j) k.succ
    positive := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab (hK j) k
    disjoint := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro t hk hl
      exact hkl (((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab (hK j) t k).mpr hk).symm.trans
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab (hK j) t l).mpr hl))
    cover := ae_of_all _ fun t => ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (hK j) t,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab (hK j) t⟩ }
  have hlen (j : ℕ) (k : Fin (K j)) :
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) k = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j) :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab (hK j) k
  have hmeshP (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j) = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j) := by
    let : Nonempty (Fin (K j)) := ⟨⟨0, hK j⟩⟩
    change sSup (Set.range (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j))) = _
    have he : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) = fun _ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (K j) := funext (hlen j)
    rw [he, Set.range_const, csSup_singleton]
  have hmesh' : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)) atTop (𝓝 0) := by
    simpa only [hmeshP] using hmesh
  let hQ : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (hK j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (hK j) f) p.q
  refine ⟨hQ, ?_⟩
  obtain ⟨E, hE, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family
    (X := X) hab p.q (by simp [PParabolic.Exponent.q])
  have heq (j : ℕ) : E (P j) (hf.toLp f) =
      (hQ j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (hK j) f) := by
    apply Lp.ext
    have hall := ae_all_iff.mpr fun k : Fin (K j) => (hE.2.1 (P j) (hf.toLp f) k).2.1
    filter_upwards [hall, (hQ j).coeFn_toLp] with t ht hQt
    rw [hQt]
    have hv := ht (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (hK j) t) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab (hK j) t)
    rw [hlen] at hv
    refine hv.trans ?_
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    congr 1
    apply integral_congr_ae
    exact hf.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
  have hlim := hE.2.2.2.2 ℕ atTop P hmesh' (hf.toLp f)
  simpa only [heq] using hlim


private theorem dd12WeakAverageToIntegral {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) (k : Fin K)
    (J : V →L[ℝ] H) (x z : V) (B q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hB : Integrable B (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hq : Integrable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (havg : (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * inner ℝ (J x) (J z) +
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK B k) z = (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK q k) z) :
    inner ℝ (J x) (J z) +
      (∫ t, B t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)) =
      ∫ t, q t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)
  have hBI : Integrable B μ := hB.mono_measure Measure.restrict_le_self
  have hQI : Integrable q μ := hq.mono_measure Measure.restrict_le_self
  have hBs : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK B k) z =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * (∫ t, B t z ∂μ) := by
    change ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • ∫ t, B t ∂μ) z = _
    rw [smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hBI z]
  have hQs : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK q k) z =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * (∫ t, q t z ∂μ) := by
    change ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • ∫ t, q t ∂μ) z = _
    rw [smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hQI z]
  rw [hBs, hQs] at havg
  have htau : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K ≠ 0 := (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).ne'
  have heq := congrArg (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * t) havg
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ htau, one_mul] at heq
  exact heq

section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance

private theorem dd12WeakAverageForcingIntegrable (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨_, _, _, _, hs⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  have ht := hs D hD hDb a b F
  exact ht.2.2.2.1.integrable p.dual.q_one_lt.le

/-- The actual source-cell average equations give the integral Euler equations. -/
private theorem dd12_source_averaged_euler_eq_integral (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (N : ℕ)
    (u : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (havg : ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ)) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) k) z) :
    ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ) := by
  intro k z
  apply dd12WeakAverageToIntegral hab (Nat.succ_pos N) k (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    (u k.succ - u k.castSucc) z
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t)
  · exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable p hD hn hDb F (u k.succ)
  · exact dd12WeakAverageForcingIntegrable p hD hn hDb F
  · exact havg k z
private theorem dd12WeakSubtractIntegrals {T V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure T)
    (B q : T → StrongDual ℝ V) (hB : Integrable B μ) (hq : Integrable q μ)
    (z : V) (A c : ℝ) (he : A + (∫ t, B t z ∂μ) = ∫ t, q t z ∂μ) :
    c * (A + ∫ t, (B t z - q t z) ∂μ) = 0 := by
  have hb : Integrable (fun t => B t z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hB
  have hq' : Integrable (fun t => q t z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hq
  rw [integral_sub hb hq']
  rw [← he]
  ring

private theorem dd12WeakIntegralForm (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (N : ℕ)
    (u : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (hu : ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) :
    ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N+1))⁻¹ * (inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) + ∫ t,
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) z - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0 := by
  intro k z
  rw [← map_sub]
  apply dd12WeakSubtractIntegrals _
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ))
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t)
  · exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable p hD hn hDb F (u k.succ)).mono_measure Measure.restrict_le_self
  · exact (dd12WeakAverageForcingIntegrable p hD hn hDb F).mono_measure Measure.restrict_le_self
  · exact hu k z

/-- A fixed source Euler family equals any zero-initial family satisfying the source averaged equations. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_euler_family_unique_of_averages (hn : 1 ≤ n)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (N : ℕ)
    (u v : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ))
    (hv : ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v k.succ - v k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v k.succ)) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAverageDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) k) z) : u = v := by
  apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_family_unique hn p hD hDb hab F N u v (hu0.trans hv0.symm)
  · exact Wiener.Resolutivity.Dirichlet.dd12WeakIntegralForm p hD hn hDb hab F N u hu
  · exact Wiener.Resolutivity.Dirichlet.dd12WeakIntegralForm p hD hn hDb hab F N v
      (Wiener.Resolutivity.Dirichlet.dd12_source_averaged_euler_eq_integral p hD hn hDb hab F N v hv)

end
end Wiener.Resolutivity.Dirichlet
end

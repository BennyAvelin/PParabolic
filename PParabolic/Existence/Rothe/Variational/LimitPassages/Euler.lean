/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Existence.Rothe.Variational.EulerDualDensityLimits
public import PParabolic.Existence.Rothe.Variational.EulerReactionLimit
public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.Existence.Rothe.Variational.EulerProductEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import PParabolic.Existence.Reaction.LinearizedEnergyIdentity
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Equation.Operator.Reaction.ReactionEnergy
import PParabolic.Existence.Rothe.Variational.EulerLinearizedLimits
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.Existence.Rothe.Variational.LimitPassages.GoodTimes
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.IntegratedEquation
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.WeakPairing
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.LimitPassages
end Wiener.Evolution.LimitPassages

/-! Original-data integrated tests and good-time energy limits before Minty.
The Euler family, test limits, and energy bounds hold on a common strict
subsequence. Literal uniform cell means converge in the original Banach Lp space,
and the right-cell telescope yields the shortened energy bound with its collar.

-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution.LimitPassages
private instance dualHolder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm
private theorem uniform_average_limit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (v : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hN j) (fun t => v t)) q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hN j) (fun t => v t)))) atTop (𝓝 v) := by
  classical
  let P (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := {
    Cell := Fin (N j)
    left := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (hN j) k.castSucc
    right := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (hN j) k.succ
    positive := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt (hN j)
    disjoint := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro t hk hl
      exact hkl (((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt (hN j) t k).mpr hk).symm.trans
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hbt (hN j) t l).mpr hl))
    cover := ae_of_all _ fun t => ⟨PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (hN j) t,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt (hN j) t⟩ }
  have hlen (j : ℕ) (k : Fin (N j)) :
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) k = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j) := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt (hN j) k
  have hm (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j) = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j) := by
    have : Nonempty (Fin (N j)) := ⟨⟨0, hN j⟩⟩
    unfold PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh
    rw [funext (hlen j)]
    change sSup (range (fun _ : Fin (N j) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j))) = _
    rw [Set.range_const, csSup_singleton]
  obtain ⟨E, hE, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family (X := X) hbt q hq
  have heq (j : ℕ) : E (P j) v =
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hN j) (fun t => v t)) q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hN j) (fun t => v t))) := by
    apply Lp.ext
    have hae := ae_all_iff.mpr fun k : Fin (N j) => (hE.2.1 (P j) v k).2.1
    filter_upwards [hae, (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hN j) (fun t => v t)) q).coeFn_toLp] with t ht hv
    rw [hv]
    have h := ht (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (hN j) t) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt (hN j) t)
    rw [hlen] at h
    exact h
  have ht := hE.2.2.2.2 ℕ atTop P (by simpa only [hm] using hmesh) v
  simpa only [heq] using ht

private theorem finite_energy_prefix
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val) (h : ℝ) (hh : 0<h) {K : ℕ}
    (u : Fin (K+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : Fin K → PParabolic.Space n → ℝ → ℝ)
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp))
    (heq : ∀ k, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h (u k.castSucc) (f k) (w k))
    (k : Fin K) :
    ‖u k.succ‖^2/2 +
      (∑ i ∈ (Finset.univ : Finset (Fin K)).filter (fun i => i ≤ k), ‖u i.succ-u i.castSucc‖^2)/2 +
      h*(∑ i ∈ (Finset.univ : Finset (Fin K)).filter (fun i => i ≤ k), ‖w i‖^p.val) =
      ‖u 0‖^2/2 + h*∑ i ∈ (Finset.univ : Finset (Fin K)).filter (fun i => i ≤ k),
        ∫ x, f i x (u i.succ x)*u i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  classical
  let S (j : Fin (K+1)) : Finset (Fin K) := Finset.univ.filter (fun i => i.val<j.val)
  have hzero : S 0 = ∅ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, Fin.val_zero, Nat.not_lt_zero,
      and_false, Finset.notMem_empty]
  have hsucc (i : Fin K) : S i.succ = insert i (S i.castSucc) := by
    ext l
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
      Fin.val_castSucc, Finset.mem_insert]
    constructor
    · intro hli
      by_cases he : l=i
      · exact Or.inl he
      · exact Or.inr (by have hne : l.val ≠ i.val := fun h => he (Fin.ext h); omega)
    · rintro (rfl | hli)
      · omega
      · omega
  have ht (j : Fin (K+1)) : ‖u j‖^2/2 + (∑ i ∈ S j, ‖u i.succ-u i.castSucc‖^2)/2 +
      h*(∑ i ∈ S j, ‖w i‖^p.val) = ‖u 0‖^2/2 +
      h*∑ i ∈ S j, ∫ x, f i x (u i.succ x)*u i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    induction j using Fin.induction with
    | zero => rw [hzero, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]; ring
    | succ i ih =>
      have hnot : i ∉ S i.castSucc := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, lt_self_iff_false,
          and_false, not_false_eq_true]
      rw [hsucc, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hstep := PParabolic.Existence.Internal.dirichlet_euler_energy_step hn ho hb p hp h hh
        (u i.castSucc) (f i) (w i) (heq i)
      rw [← huw i] at hstep
      linarith only [ih, hstep]
  have he : S k.succ = Finset.univ.filter (fun i => i ≤ k) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.le_iff_val_le_val]
    omega
  simpa only [he] using ht k.succ

private theorem dual_pairing_raw
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {b T : ℝ} (p : PParabolic.Exponent)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X) (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → X) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => d t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q)
      (hd.toLp d) (hv.toLp v) = ∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  refine ⟨PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hv, ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp, hv.coeFn_toLp] with t hdt hvt
  rw [hdt, hvt]
  rfl

private theorem flux_pairing_raw
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G v (x,t) = (v t).gradientLp x)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    PParabolic.Analysis.Internal.fluxLpPairing p (hf.toLp f) (G (hv.toLp v)) =
      ∫ t, ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hi := PParabolic.Analysis.Internal.integrable_dual_inner p hf (Lp.memLp (G (hv.toLp v)))
  have he : (fun t => ∫ x, inner ℝ (f (x,t)) (G (hv.toLp v) (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hG (hv.toLp v), hv.coeFn_toLp] with t hgt hvt
    apply integral_congr_ae
    filter_upwards [hgt] with x hx
    rw [hx, hvt]
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  calc
    _ = ∫ y, inner ℝ (f y) (G (hv.toLp v) y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with y hy
      rw [hy]
    _ = _ := (integral_prod_symm _ hi).trans (integral_congr_ae he)

private theorem reaction_pairing_raw
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      S v (x,t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hr : MemLp r p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) p.dual.q p.q)
      (hr.toLp r) (S (hv.toLp v)) =
      ∫ t, ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hi := hr.integrable_mul (Lp.memLp (S (hv.toLp v)))
  have he : (fun t => ∫ x, r (x,t)*S (hv.toLp v) (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hS (hv.toLp v), hv.coeFn_toLp] with t hst hvt
    apply integral_congr_ae
    filter_upwards [hst] with x hx
    rw [hx, hvt]
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc
    _ = ∫ y, r y*S (hv.toLp v) y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      apply integral_congr_ae
      filter_upwards [hr.coeFn_toLp] with y hy
      rw [hy]
      rfl
    _ = _ := (integral_prod_symm _ hi).trans (integral_congr_ae he)

private theorem reaction_work_collar
    {n : ℕ} {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D)
    {b T M Kbound : ℝ} (hbt : b<T) {N : ℕ} (hN : 0<N)
    (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (f : Fin N → PParabolic.Space n → ℝ → ℝ)
    (hf : ∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k))
    (hbound : ∀ k : Fin N, ‖u k.succ‖ ≤ Kbound)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    |∫ τ, ∫ x, f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ) x
      (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ).succ x) * u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ).succ x
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t| ≤
      |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ) * Kbound * (t.val-s.val) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure; infer_instance
  let c (k : Fin N) : ℝ := ∫ x, f k x (u k.succ x)*u k.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hcoeff (k : Fin N) : |c k| ≤ |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ) * Kbound := by
    have hu := (Lp.memLp (u k.succ)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have hi := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_value (hf := (hf k)) (Lp.aestronglyMeasurable (u k.succ)) (Lp.memLp (u k.succ)))
    have hL := PParabolic.Equation.Internal.integral_abs_le_measure_rpow_mul_norm_toLp (Lp.memLp (u k.succ))
    rw [Lp.toLp_coeFn] at hL
    change (∫ x, |u k.succ x| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)^(1/2:ℝ) * ‖u k.succ‖ at hL
    calc
      _ ≤ ∫ x, |f k x (u k.succ x)*u k.succ x| ∂PParabolic.FunctionSpaces.spatialMeasure D := abs_integral_le_integral_abs
      _ ≤ ∫ x, |M| * |u k.succ x| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_mono_ae hi.abs (hu.abs.const_mul |M|)
        filter_upwards [(hf k).2] with x hx
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hx.1 _).trans (le_abs_self M)) (abs_nonneg _)
      _ = |M| * ∫ x, |u k.succ x| ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_const_mul _ _
      _ ≤ |M| * (((PParabolic.FunctionSpaces.spatialMeasure D).real univ)^(1/2:ℝ)*‖u k.succ‖) :=
        mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      _ ≤ _ := by
        rw [← Real.sqrt_eq_rpow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound k) (Real.sqrt_nonneg _))
          (abs_nonneg _)
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hN c).restrict (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)
  calc
    _ ≤ ∫ τ, |PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN c τ| ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := abs_integral_le_integral_abs
    _ ≤ ∫ _ : PParabolic.FunctionSpaces.Evolution.Time b T, |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)*Kbound
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := integral_mono hi.abs (integrable_const _)
          (fun τ => hcoeff (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ))
    _ = _ := by rw [integral_const, smul_eq_mul, PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s t hst]; ring

private theorem uniformTime_monotone {b T : ℝ} (hbt : b<T) {N : ℕ} (hN : 0<N) :
    Monotone (fun i : Fin (N+1) => (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN i).val) := by
  intro i j hij
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val]
  have hh : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (Fin.le_def.mp hij)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN).le)

private theorem cell_index_le_iff {b T : ℝ} (hbt : b<T) {N : ℕ} (hN : 0<N)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (k : Fin N) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t ≤ k ↔ t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ).val := by
  have ht := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t
  constructor
  · intro h
    exact ht.2.trans (uniformTime_monotone hbt hN (Fin.succ_le_succ_iff.mpr h))
  · intro h
    by_contra hn
    have hki : k.succ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).castSucc := by
      change k.val+1 ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).val
      have he : k.val < (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).val := Fin.lt_def.mp (lt_of_not_ge hn)
      omega
    have hc := uniformTime_monotone hbt hN hki
    exact (not_lt_of_ge (h.trans hc)) ht.1

private theorem integral_step_prefix {b T : ℝ} (hbt : b<T) {N : ℕ} (hN : 0<N)
    (a : Fin N → ℝ) (k : Fin N) :
    (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN a τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N * ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => i ≤ k), a i := by
  classical
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, ← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
  have he : (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)).indicator
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN a) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN (fun i => if i ≤ k then a i else 0) := by
    funext τ
    have hm : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) ↔
        PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ ≤ k := by
      change (b<τ.val ∧ τ.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ).val) ↔ _
      exact (and_iff_right τ.property.1).trans (cell_index_le_iff hbt hN τ k).symm
    by_cases h : PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ ≤ k
    · rw [indicator_of_mem (hm.mpr h)]
      exact (if_pos h).symm
    · rw [indicator_of_notMem (fun hmem => h (hm.mp hmem))]
      exact (if_neg h).symm
  rw [he, PParabolic.FunctionSpaces.Internal.Evolution.integral_uniformStepProfile]
  simp only [smul_eq_mul, Finset.sum_filter]

private theorem bilinear_strong_limit
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {x : ℕ → X} {y : ℕ → Y} {u : X} {v : Y}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun j => B (x j) (y j)) atTop (𝓝 (B u v)) := by
  have hc : Continuous (fun a : X × Y => B a.1 a.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto (u,v)).comp (hx.prodMk_nhds hy)

private theorem l2_product_set_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : ℕ → α → ℝ) (F G : α → ℝ)
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hflim : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hF.toLp F)))
    (hglim : Tendsto (fun j => (hg j).toLp (g j)) atTop (𝓝 (hG.toLp G)))
    (s : Set α) :
    Tendsto (fun j => ∫ x in s, f j x*g j x ∂μ) atTop (𝓝 (∫ x in s, F x*G x ∂μ)) := by
  have hfg (j : ℕ) : MemLp (fun x => f j x*g j x) 1 μ := (hf j).mul' (hg j)
  have hFG : MemLp (fun x => F x*G x) 1 μ := hF.mul' hG
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1
  have hprod : Tendsto (fun j => B ((hf j).toLp (f j)) ((hg j).toLp (g j))) atTop
      (𝓝 (B (hF.toLp F) (hG.toLp G))) :=
    bilinear_strong_limit B hflim hglim
  have he (j : ℕ) : B ((hf j).toLp (f j)) ((hg j).toLp (g j)) =
      (hfg j).toLp (fun x => f j x*g j x) := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1)
      ((hf j).toLp (f j)) ((hg j).toLp (g j)), (hf j).coeFn_toLp, (hg j).coeFn_toLp,
      (hfg j).coeFn_toLp] with x hx hfx hgx hpx
    rw [hfx, hgx] at hx
    exact hx.trans hpx.symm
  have hlim : B (hF.toLp F) (hG.toLp G) = hFG.toLp (fun x => F x*G x) := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) (hF.toLp F) (hG.toLp G),
      hF.coeFn_toLp, hG.coeFn_toLp, hFG.coeFn_toLp] with x hx hfx hgx hpx
    rw [hfx,hgx] at hx
    exact hx.trans hpx.symm
  rw [show (fun j => B ((hf j).toLp (f j)) ((hg j).toLp (g j))) =
    (fun j => (hfg j).toLp (fun x => f j x*g j x)) from funext he, hlim] at hprod
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j x => f j x*g j x) hfg
      (fun x => F x*G x) hFG).mp hprod
  exact tendsto_setIntegral_of_L1' _
    (Eventually.of_forall fun j => (hf j).integrable_mul (hg j)) hnorm s

private theorem energy_limsup_of_upper {e a r v c : ℕ → ℝ} {A R V : ℝ}
    (he : ∀ j, 0 ≤ e j) (hupper : ∀ j, e j ≤ a j+r j-v j+c j)
    (ha : Tendsto a atTop (𝓝 A)) (hr : Tendsto r atTop (𝓝 R))
    (hv : Tendsto v atTop (𝓝 V)) (hc : Tendsto c atTop (𝓝 0)) :
    Filter.limsup e atTop ≤ A+R-V := by
  have ht : Tendsto (fun j => a j+r j-v j+c j) atTop (𝓝 (A+R-V)) := by
    simpa only [add_zero] using ((ha.add hr).sub hv).add hc
  exact (limsup_le_limsup (Eventually.of_forall hupper) (isCoboundedUnder_le_of_le atTop he)
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq

private theorem integrated_equation_raw
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    (G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, G v (x,t) = (v t).gradientLp x)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, S v (x,t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hr : MemLp r p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (f (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => d t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ t, ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hid := (dual_pairing_raw p d hd v hv).1
  have hif := (flux_pairing_raw G hG f hf v hv).1
  have hir := (reaction_pairing_raw hp S hS r hr v hv).1
  refine ⟨hid,hif,hir,?_⟩
  rw [← integral_add hid hif]
  exact integral_congr_ae (heq.mono fun t ht => ht (v t))

private theorem moving_pairing_limits
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val) (hbt : b<T)
    (G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, G v (x,t) = (v t).gradientLp x)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, S v (x,t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (N : ℕ → ℕ) (hN : ∀ j, 0<N j)
    (hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (N j)) atTop (𝓝 0))
    (ds : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hds : ∀ j, MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (fs : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hfs : ∀ j, MemLp (fs j) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (rs : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hrs : ∀ j, MemLp (rs j) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hr : MemLp r p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hdlim : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L ((hds j).toLp (ds j))) atTop (𝓝 (L d)))
    (hflim : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
      Tendsto (fun j => L ((hfs j).toLp (fs j))) atTop (𝓝 (L f)))
    (hrlim : Tendsto (fun j => (hrs j).toLp (rs j)) atTop (𝓝 (hr.toLp r)))
    (Cd Cf : ℝ) (hdb : ∀ j, ‖(hds j).toLp (ds j)‖ ≤ Cd)
    (hfb : ∀ j, ‖(hfs j).toLp (fs j)‖ ≤ Cf)
    (v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (hN j) (fun t => v t)
    Tendsto (fun j => ∫ t, ds j t (av j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop
      (𝓝 (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    Tendsto (fun j => ∫ t, ∫ x, inner ℝ (fs j (x,t)) ((av j t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop
      (𝓝 (∫ t, ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    Tendsto (fun j => ∫ t, ∫ x, rs j (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop
      (𝓝 (∫ t, ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  classical
  let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (hN j) (fun t => v t))
  have hav (j : ℕ) : MemLp (av j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j) _ p.q
  let A := fun j => (hav j).toLp (av j)
  have hA : Tendsto A atTop (𝓝 v) := uniform_average_limit hbt p.q ENNReal.ofReal_ne_top N hN hmesh v
  let BD : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q).flip
  let BF : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ] ℝ :=
    (PParabolic.Analysis.Internal.fluxLpPairing p (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)).flip.comp G.toContinuousLinearMap
  let BR : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) p.dual.q p.q).flip.comp S
  have hD := PParabolic.Existence.Internal.Replacement.Compactness.tendsto_bilinear_of_strong_weak_of_bound
    BD A (fun j => (hds j).toLp (ds j)) v d hA hdlim Cd hdb
  have hF := PParabolic.Existence.Internal.Replacement.Compactness.tendsto_bilinear_of_strong_weak_of_bound
    BF A (fun j => (hfs j).toLp (fs j)) v f hA hflim Cf hfb
  have hR := bilinear_strong_limit BR hA hrlim
  have heD (j : ℕ) : BD (A j) ((hds j).toLp (ds j)) = ∫ t, ds j t (av j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    (dual_pairing_raw p (ds j) (hds j) (av j) (hav j)).2
  have heF (j : ℕ) : BF (A j) ((hfs j).toLp (fs j)) =
      ∫ t, ∫ x, inner ℝ (fs j (x,t)) ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    (flux_pairing_raw G hG (fs j) (hfs j) (av j) (hav j)).2
  have heR (j : ℕ) : BR (A j) ((hrs j).toLp (rs j)) =
      ∫ t, ∫ x, rs j (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    (reaction_pairing_raw hp S hS (rs j) (hrs j) (av j) (hav j)).2
  have hlD : BD v d = ∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa only [BD, ContinuousLinearMap.flip_apply, Lp.toLp_coeFn] using (dual_pairing_raw p (fun t => d t) (Lp.memLp d) (fun t => v t) (Lp.memLp v)).2
  have hlF : BF v f = ∫ t, ∫ x, inner ℝ (f (x,t)) ((v t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa only [BF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, LinearIsometry.coe_toContinuousLinearMap, Lp.toLp_coeFn] using (flux_pairing_raw G hG (fun t => f t) (Lp.memLp f) (fun t => v t) (Lp.memLp v)).2
  have hlR : BR v (hr.toLp r) = ∫ t, ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    simpa only [BR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Lp.toLp_coeFn] using (reaction_pairing_raw hp S hS r hr (fun t => v t) (Lp.memLp v)).2
  exact ⟨by simpa only [heD,hlD,av,PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] using hD, by simpa only [heF,hlF,av,PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] using hF,
    by simpa only [heR,hlR,av,PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] using hR⟩

private theorem shortened_energy_upper
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    {b T M Kbound : ℝ} (hbt : b<T) (hKbound : 0 ≤ Kbound) {N : ℕ} (hN : 0<N)
    (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : Fin N → PParabolic.Space n → ℝ → ℝ)
    (hf : ∀ k, PParabolic.Equation.IsBoundedNonincreasingReaction D M (f k))
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp))
    (heq : ∀ k, PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N) (u k.castSucc) (f k) (w k))
    (hbound : ∀ k : Fin N, ‖u k.succ‖ ≤ Kbound) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (∫ τ, ∫ x, ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hN w (x,τ)‖^p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
      ‖u 0‖^2/2 +
      (∫ τ, ∫ x, f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ) x
        (u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ).succ x) * u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN τ).succ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
      ‖u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).succ‖^2/2 +
      (|M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)*Kbound)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
  classical
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t
  let e := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ
  let c (i : Fin N) : ℝ := ∫ x, f i x (u i.succ x)*u i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let R := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN c
  let V := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN (fun i => ‖w i‖^p.val)
  have ht : t.val ≤ e.val := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t).2
  have hlen : e.val-t.val ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
    have hlo := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t).1
    have hsub := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hN k
    change e.val-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc).val = _ at hsub
    linarith only [hlo,hsub]
  have hcollar := (reaction_work_collar hb hbt hN u f hf hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) e ht).trans
    (mul_le_mul_of_nonneg_left hlen (by positivity))
  have hR : Integrable R (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hN c
  have hV : Integrable V (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hN _
  have hsplit := PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hR (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) e ht
  change (∫ τ, R τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) e) -
    (∫ τ, R τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
      ∫ τ, R τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) e at hsplit
  have hshort : (∫ τ, V τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
      ∫ τ, V τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) e := by
    apply setIntegral_mono_set hV.integrableOn (Eventually.of_forall fun τ => by
      exact Real.rpow_nonneg (norm_nonneg _) _) ?_
    exact Eventually.of_forall (fun τ => by
      change τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
          (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) →
        τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
          (PParabolic.FunctionSpaces.Evolution.initialTime hbt) e
      intro hτ
      exact ⟨hτ.1, hτ.2.trans ht⟩)
  have htelescope := finite_energy_prefix hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN)
    u w f huw heq k
  have hprefixV := integral_step_prefix hbt hN (fun i => ‖w i‖^p.val) k
  have hprefixR := integral_step_prefix hbt hN c k
  have hjump : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => i ≤ k),
      ‖u i.succ-u i.castSucc‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hupper : (∫ τ, V τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤
      ‖u 0‖^2/2 + (∫ τ, R τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
        ‖u k.succ‖^2/2 + (|M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)*Kbound)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
    have hcollar' : (∫ τ, R τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) e) ≤
        (|M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)*Kbound)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N :=
      (le_abs_self _).trans hcollar
    change (∫ τ, V τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) e) = _ at hprefixV
    change (∫ τ, R τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) e) = _ at hprefixR
    linarith only [hshort,htelescope,hprefixV,hprefixR,hjump,hsplit,hcollar']
  convert hupper using 1
  · apply integral_congr_ae
    exact Eventually.of_forall fun τ => PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_section hbt hN w τ
  · rfl

private theorem product_time_slice {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (∫ y in univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ τ, ∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure; infer_instance
  have hmeasure : (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).restrict (univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t) =
      (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hmeasure]
  exact integral_prod_symm _ (hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

private theorem l2_product_time_slice_limit {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (f g : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (F G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : ∀ j, MemLp (f j) 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hg : ∀ j, MemLp (g j) 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hF : MemLp F 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) (hG : MemLp G 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hflim : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hF.toLp F)))
    (hglim : Tendsto (fun j => (hg j).toLp (g j)) atTop (𝓝 (hG.toLp G)))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    Tendsto (fun j => ∫ τ, ∫ x, f j (x,τ)*g j (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
      atTop (𝓝 (∫ τ, ∫ x, F (x,τ)*G (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) := by
  have he (j : ℕ) := product_time_slice (fun y => f j y*g j y) ((hf j).integrable_mul (hg j)) s t
  have hlim := product_time_slice (fun y => F y*G y) (hF.integrable_mul hG) s t
  simpa only [he,hlim] using l2_product_set_limit f g F G hf hg hF hG hflim hglim (univ ×ˢ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)

private theorem measurable_full_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : α → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∃ E : Set α, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ x ∈ E, P x := by
  let A := {x | ¬ P x}
  have hA : μ A = 0 := ae_iff.mp hP
  refine ⟨(toMeasurable μ A)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,measure_toMeasurable,hA]
  · intro x hx
    by_contra hp
    exact hx (subset_toMeasurable μ A hp)

private theorem right_endpoint_gap {b T : ℝ} (hbt : b<T) {N : ℕ} (hN : 0<N)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    0 ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).succ).val-t.val ∧
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t).succ).val-t.val ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
  have hm := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN t
  have hs := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN t)
  exact ⟨sub_nonneg.mpr hm.2, by linarith only [hm.1,hs]⟩

-- Internal passage from the actual produced finite equations and limit data.
-- Every input is discharged by the original-data main theorem below.
private theorem good_time_passage
    {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    {b T M K : ℝ} (hbt : b<T) (hK : 0≤K)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (u : (j : ℕ) → Fin (j+1+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (W : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (dlimit : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hstep : ∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k))
    (hknots : ∀ j k, ‖u j k‖ ≤ K)
    (hinitial : Tendsto (fun j => u (φ j) 0) atTop (𝓝 q₀))
    (hAEH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t)
        atTop (𝓝 (W.interior t)))
    (hpair : Integrable (fun t => dlimit t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hflux : Integrable (fun t => ∫ x, inner ℝ (F (x,t)) ((z t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hreact : Integrable (fun t => ∫ x, g x t (W.interior t x)*W.interior t x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hworklim : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      Tendsto (fun j => ∫ τ, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
        (u (φ j)) (x,τ)*PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) τ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop
        (𝓝 (∫ τ, ∫ x, g x τ (W.interior τ x)*W.interior τ x
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))))
    (hshared : (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior)
    (hW0 : W (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=q₀)
    (hPDE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      dlimit t v+(∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (W.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (henergy : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val≤t.val →
      (1/2:ℝ)*‖W t‖^2-(1/2:ℝ)*‖W s‖^2 =
        ∫ τ, dlimit τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
∃ E : Set (PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet E ∧ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Eᶜ = 0 ∧
  ∀ t ∈ E,
    Tendsto (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t)
      atTop (𝓝 (W.interior t)) ∧
    (∀ f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      (f = (fun τ => dlimit τ (z τ)) ∨
       f = (fun τ => ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
       f = (fun τ => ∫ x, g x τ (W.interior τ x) * W.interior τ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
       (∃ j, f = (fun τ => ∫ x,
         ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
           (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∨
       (∃ j, f = (fun τ => ∫ x,
         PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
           (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
           (Nat.succ_pos (φ j)) (u (φ j)) τ x ∂PParabolic.FunctionSpaces.spatialMeasure D))) →
      Tendsto (fun r : ℝ =>
        ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
          ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f τ-f t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (let k := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t
     let e := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos (φ j)) (k j).succ
     Tendsto (fun j => (e j).val) atTop (𝓝 t.val) ∧
     Tendsto (fun j => u (φ j) (k j).succ) atTop (𝓝 (W.interior t)) ∧
     (∀ j,
       ‖u (φ j) (k j).succ‖ ^ 2 / 2 +
         (∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
           ‖u (φ j) i.succ - u (φ j) i.castSucc‖ ^ 2) / 2 +
         PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
           ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
             ‖w (φ j) i‖ ^ p.val =
       ‖u (φ j) 0‖ ^ 2 / 2 + PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
         ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
           ∫ x, PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g i x
             (u (φ j) i.succ x) * u (φ j) i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
     (∀ j, |∫ τ, ∫ x,
       PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
         (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
         (Nat.succ_pos (φ j)) (u (φ j)) τ x
         ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (e j)| ≤
       |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ) * K *
         PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1))) ∧
    Filter.limsup (fun j => ∫ τ, ∫ x,
      ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
        (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop ≤
      (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
        ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 ∧
    (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
      ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 =
      ∫ τ, ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  classical
  let grad (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := ∫ x,
    ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t)‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
  let work (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) := ∫ x,
    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)) (x,t)*
      PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let pair := fun t => dlimit t (z t)
  let flux := fun t => ∫ x, inner ℝ (F (x,t)) ((z t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let react := fun t => ∫ x, g x t (W.interior t x)*W.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hgrad (j : ℕ) : Integrable (grad j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have he : grad j = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (fun k => ‖w (φ j) k‖^p.val) := by
      funext t
      exact PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_section hbt (Nat.succ_pos (φ j)) (w (φ j)) t
    rw [he]
    exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt (Nat.succ_pos (φ j)) _
  have hwork (j : ℕ) : Integrable (work j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt (Nat.succ_pos (φ j))
      (fun k => ∫ x, PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g k x
        (u (φ j) k.succ x)*u (φ j) k.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D)
  let seq (i : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := match (Nat.unpair i).1 with
    | 0 => pair
    | 1 => flux
    | 2 => react
    | 3 => grad (Nat.unpair i).2
    | _ => work (Nat.unpair i).2
  have hseq (i : ℕ) : Integrable (seq i) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    dsimp only [seq]
    split
    · exact hpair
    · exact hflux
    · exact hreact
    · exact hgrad _
    · exact hwork _
  obtain ⟨E₀,hE₀,hE₀null,hpoints⟩ := PParabolic.Existence.Internal.Evolution.LimitPassages.common_scalar_lebesgue_points hbt seq hseq
  have hmem : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t∈E₀ := ae_iff.mpr hE₀null
  have hgood := hAEH.and (hmem.mono fun t ht => hpoints t ht)
  obtain ⟨E,hEm,hEnull,hE⟩ := measurable_full_subset _ hgood
  refine ⟨E,hEm,hEnull,?_⟩
  intro t ht
  obtain ⟨hconv,hLp⟩ := hE t ht
  refine ⟨hconv,?_,?_,?_,?_⟩
  · intro f hf
    rcases hf with rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simpa only [seq,Nat.unpair_pair,pair] using hLp (Nat.pair 0 0)
    · simpa only [seq,Nat.unpair_pair,flux] using hLp (Nat.pair 1 0)
    · simpa only [seq,Nat.unpair_pair,react] using hLp (Nat.pair 2 0)
    · have he : seq (Nat.pair 3 j) = grad j := by
        dsimp only [seq]
        rw [Nat.unpair_pair]
        rfl
      simpa only [he,grad] using hLp (Nat.pair 3 j)
    · have he : seq (Nat.pair 4 j) = work j := by
        dsimp only [seq]
        rw [Nat.unpair_pair]
        rfl
      simpa only [he,work] using hLp (Nat.pair 4 j)
  · dsimp only
    refine ⟨?_,hconv,?_,?_⟩
    · have hdiff : Tendsto (fun j =>
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos (φ j)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t).succ).val-t.val)
          atTop (𝓝 0) :=
        squeeze_zero (fun j => (right_endpoint_gap hbt (Nat.succ_pos (φ j)) t).1)
          (fun j => (right_endpoint_gap hbt (Nat.succ_pos (φ j)) t).2)
          ((PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).comp hφ.tendsto_atTop)
      simpa only [sub_add_cancel,zero_add] using hdiff.add_const t.val
    · intro j
      exact finite_energy_prefix hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt (Nat.succ_pos (φ j)))
        (u (φ j)) (w (φ j)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g)
        (fun k => (hstep (φ j) k).1) (fun k => (hstep (φ j) k).2)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t)
    · intro j
      have hc := reaction_work_collar hb hbt (Nat.succ_pos (φ j)) (u (φ j))
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g)
        (fun k => (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt (Nat.succ_pos (φ j)) k))
        (fun k => hknots (φ j) k.succ) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos (φ j)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t).succ)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt (Nat.succ_pos (φ j)) t).2
      exact hc.trans (mul_le_mul_of_nonneg_left
        (right_endpoint_gap hbt (Nat.succ_pos (φ j)) t).2 (by positivity))
  · have hupper (j : ℕ) := shortened_energy_upper hp hbt hK (Nat.succ_pos (φ j))
      (u (φ j)) (w (φ j)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g)
      (fun k => (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.uniformCellReaction (hg := hg) hbt (Nat.succ_pos (φ j)) k))
      (fun k => (hstep (φ j) k).1) (fun k => (hstep (φ j) k).2)
      (fun k => hknots (φ j) k.succ) t
    have hl := energy_limsup_of_upper
      (fun j => integral_nonneg fun τ => integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
      hupper ((hinitial.norm.pow 2).div_const 2) (hworklim t) ((hconv.norm.pow 2).div_const 2)
      (by
        simpa only [mul_zero,Function.comp_def] using
          (((PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).comp hφ.tendsto_atTop).const_mul
            (|M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real univ)*K)))
    linarith only [hl]
  · have hpde : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, pair τ+flux τ=react τ := by
      filter_upwards [hPDE,hshared] with τ he hs
      have he' := he (z τ)
      rw [hs] at he'
      exact he'
    have hi := integral_congr_ae (ae_restrict_of_ae hpde :
      (fun τ => pair τ+flux τ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] react)
    rw [integral_add hpair.integrableOn hflux.integrableOn] at hi
    change (∫ τ, pair τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) +
      (∫ τ, flux τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
      ∫ τ, react τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) at hi
    have he := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) t.property.1.le
    rw [hW0] at he
    change (1/2:ℝ)*‖W.interior t‖^2-(1/2:ℝ)*‖q₀‖^2 =
      ∫ τ, pair τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) at he
    change (∫ τ, react τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
      ‖W.interior t‖^2/2+‖q₀‖^2/2 =
      ∫ τ, flux τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    linarith only [hi,he]


-- The L² error bound implies convergence of the raw representatives in L².
private theorem l2_class_limit_of_raw_error
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (a : X → ℝ) (hf : ∀ j, MemLp (f j) 2 μ) (ha : MemLp a 2 μ)
    (h : Tendsto (fun j => eLpNorm (fun x => f j x-a x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (ha.toLp a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (j : ℕ) : ‖(hf j).toLp (f j)-ha.toLp a‖ =
      (eLpNorm (fun x => f j x-a x) 2 μ).toReal := by
    rw [← MemLp.toLp_sub (hf j) ha,Lp.norm_toLp]
    rfl
  simpa only [he,ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

variable {n : ℕ} {D : Set (PParabolic.Space n)}

/-- The full original Euler family, integrated moving-test limits, and one
common measurable good-time set on the same strict subsequence and limit data.
-/
theorem _root_.PParabolic.Existence.Internal.Evolution.LimitPassages.exists_euler_integrated_good_time_limits
    (hn : 2 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (q₀ : PParabolic.FunctionSpaces.ValueLp D) (M : ℝ) (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g) :
    ∃ (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧ ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb ∧
    ∃ C₁ C Cδ Binit : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ Cδ ∧ 0 ≤ Binit ∧
    ∃ (v₀ : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (u : (j : ℕ) → Fin ((j + 1) + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (
    let h := fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)
    let E := (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate
    let Bδ := Cδ * ((‖q₀‖ + 1) ^ 2 + (T - b) * |M| ^ p.conjugate)
    let Hbar := fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (u j)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j)
    let dstep := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j)
    let Hgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - Hbar j t
    let Dgap := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (Hgap j t)
    (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => h j * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)‖ ≤ ‖q₀‖ + 1) ∧
    (∀ j, h j * ‖v₀ j‖ ^ p.val ≤ Binit) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (h j) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp))
      (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (h j) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (h j)⁻¹ * inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j k v, d j k v +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (∫ τ, g x τ (u j k.succ x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k.succ)) / h j * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vbar j t)) hp) = Hbar j t) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) t)) hp) = Uhat j t) ∧
    (∀ j, Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) ∧
    Tendsto (fun j => Uhat j (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) atTop (𝓝 q₀) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (Uhat j) (dstep j)) ∧
    (∀ j (r : ℝ≥0∞), MemLp (Hbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vbar j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (dstep j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Vhat j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Uhat j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp (Hgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp (Dgap j) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    (∀ j t, ‖dstep j t‖ ≤ ‖Vbar j t‖ ^ (p.val - 1) + C₁ * |M|) ∧
    (∀ j k, ‖u j k‖ ^ 2 ≤ E) ∧
    (∀ j t, ‖Hbar j t‖ ^ 2 ≤ E) ∧
    (∀ j (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T), ‖Uhat j t‖ ^ 2 ≤ E) ∧
    (∀ j, (∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ≤ E) ∧
    (∀ j, (∫ t, ‖Vbar j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ E) ∧
    (∀ j, (∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ Bδ) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (2 : ℝ) ^ (p.val - 1) * (Binit + 2 * E)) ∧
    (∀ j t, ‖Hgap j t‖ ≤
      ‖u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).succ -
        u j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc‖) ∧
    (∀ j t, Dgap j t =
      (-(1 - (t.val - (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos j) t).castSucc).val) / h j) * h j) • dstep j t) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      h j * ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ∧
    (∀ j, (∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ h j * E) ∧
    Tendsto (fun j => ∫ t, ‖Hgap j t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (h j) ^ p.conjugate * ∫ t, ‖dstep j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ j, (∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ (h j) ^ p.conjugate * Bδ) ∧
    Tendsto (fun j => ∫ t, ‖Dgap j t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0)
    ) ∧
    ∃ A B K : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
    let Vknots := fun j => Fin.cases (v₀ j) (w j)
    let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (Vknots j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Uhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let Ubar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (fun k => u j k.succ)
    let UhatLp := fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (u j) p.q).toLp (Uhat j)
    let UbarLp := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j)
      (fun k => u j k.succ) p.q).toLp (Ubar j)
    Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) atTop (𝓝 q₀) ∧
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ‖v₀ j‖ ^ p.val) atTop (𝓝 0) ∧
    (∀ j, PParabolic.Existence.Internal.IsFiniteDirichletEulerChain hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v₀ j)) hp)) (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g) (u j)) ∧
    (∀ j k, u j k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) hp) ∧
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1)) (u j k.castSucc)
        (PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos j) g k) (w j k)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1))⁻¹ *
      inner ℝ (u j k.succ - u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))) ∧
    (∀ j t, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Vhat j t)) hp) = Uhat j t) ∧
    (∀ j, (∫ t, ‖Vhat j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A) ∧
    (∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (u j) t‖ ^
      p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) ∧
    (∀ j t, ‖Uhat j t‖ ≤ K) ∧
    TotallyBounded (range UhatLp) ∧
    (∀ r : ℝ, 1 ≤ r → Tendsto (fun j => eLpNorm (fun t => Uhat j t - Ubar j t)
      (ENNReal.ofReal r) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) ∧
    ∃ U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (UhatLp ∘ φ) atTop (𝓝 U) ∧
      Tendsto (UbarLp ∘ φ) atTop (𝓝 U) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K) ∧
      ∃ z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z = U ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (w (φ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
            atTop (𝓝 (L z))) ∧
        ∃ hU2 : MemLp (fun t => U t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
          Tendsto (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) 2).toLp
            (Uhat (φ j))) atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
            (fun k => u (φ j) k.succ) 2).toLp (Ubar (φ j)))
            atTop (𝓝 (hU2.toLp (fun t => U t))) ∧
          ∃ G : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
              Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
            (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
              G v (x, t) = (v t).gradientLp x) ∧
            (∀ j, G ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos j) (w j) p.q).toLp
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j))) =
              (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos j) (w j))) ∧
            (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
              Tendsto (fun j => L
                ((PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                  (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                atTop (𝓝 (L (G z)))) ∧
            ∃ F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
              (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
                Tendsto (fun j => L
                  ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))))
                  atTop (𝓝 (L F))) ∧
              ∃ Ujoint : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = U t x) ∧
                (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
                  Ujoint (x, t) = (z t).scalarLp x) ∧
                Tendsto (fun j =>
                  (PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (φ j)) (u (φ j))).toLp
                    (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (φ j)) (u (φ j))))
                  atTop (𝓝 Ujoint) ∧
                ∃ hscalar : ∀ j, MemLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j))
                    2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                  Tendsto (fun j => (hscalar (φ j)).toLp
                    (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j))))
                    atTop (𝓝 Ujoint) ∧
                  TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
                    (fun j => PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
                    atTop (fun y => Ujoint y) ∧
                  AEStronglyMeasurable (fun y => g y.1 y.2 (Ujoint y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
                  (∀ q : ℝ≥0∞, MemLp (fun y => g y.1 y.2 (Ujoint y)) q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ j q, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                    q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ∧
                  (∀ q : ℝ, 1 ≤ q → Tendsto (fun j => eLpNorm (fun y =>
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)) y -
                      g y.1 y.2 (Ujoint y)) (ENNReal.ofReal q) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0)) ∧
                  (∀ r : PParabolic.Exponent, ∃ hR : MemLp (fun y => g y.1 y.2 (Ujoint y)) r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    ∃ hRs : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
                      r.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
                    Tendsto (fun j => (hRs (φ j)).toLp
                      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j))))
                      atTop (𝓝 (hR.toLp (fun y => g y.1 y.2 (Ujoint y))))) ∧
                  (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ j,
                    PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt (Nat.succ_pos j) g
                      (PParabolic.Existence.Internal.Evolution.dirichletScalarStepProductProfile hbt (Nat.succ_pos j) (w j)) y =
                    PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) y) ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                    Integrable (fun x => inner ℝ
                      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                      (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    Integrable (fun x => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)
                      (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t v +
                      (∫ x, inner ℝ (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j) (x, t))
                        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                      ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j) (x, t) *
                        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                  ∃ (hRdual : MemLp (fun y => g y.1 y.2 (Ujoint y))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hRfinite : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                      (Nat.succ_pos j) g (u j)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
                    (hd : ∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))
                      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (dlimit : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
                    (W : PParabolic.FunctionSpaces.Evolution.HPath D b T),
                    dlimit = PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                      (F, hRdual.toLp (fun y => g y.1 y.2 (Ujoint y))) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
                      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j) t =
                        PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                          ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                            (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                           (hRfinite j).toLp
                             (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))) t) ∧
                    (∀ j, (hd j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j)) =
                      PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR
                        ((PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)),
                         (hRfinite j).toLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j)))) ∧
                    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (Nat.succ_pos (φ j)) (u (φ j)) =
                      (hd (φ j)).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))) ∧
                    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
                      Tendsto (fun j => L ((hd (φ j)).toLp
                        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)))))
                        atTop (𝓝 (L dlimit))) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = U ∧
                    (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
                    W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ K) ∧
                    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ^ 2 ≤
                      (‖q₀‖ + 1) ^ 2 + C * (T - b) * |M| ^ p.conjugate) ∧
                    MemLp (fun t => dlimit t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    Integrable (fun t => dlimit t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => dlimit t) ∧
                    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
                      (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
                        ∫ τ, dlimit τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
                    PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb W (fun t => z t)
                      (fun y => Ujoint y) (fun y => G z y) ∧
                    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
                      Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      Integrable (fun x => g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
                      dlimit t v + (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                        ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                    (∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
                      Integrable (fun t => dlimit t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Integrable (fun t => ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Integrable (fun t => ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                        (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
                        ∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                    (∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
                      let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos (φ j))
                        (fun t => v t)
                      (∀ j, (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                        (∫ t, ∫ x, inner ℝ
                          (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
                          ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
                        ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j))
                          g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
                      Tendsto (fun j => ∫ t,
                        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
                      Tendsto (fun j => ∫ t, ∫ x, inner ℝ
                        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
                        ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                        atTop (𝓝 (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
                      Tendsto (fun j => ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
                        (Nat.succ_pos (φ j)) g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                        atTop (𝓝 (∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) ∧
                    ∃ E : Set (PParabolic.FunctionSpaces.Evolution.Time b T), MeasurableSet E ∧ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Eᶜ = 0 ∧
                      ∀ t ∈ E,
                        Tendsto (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t)
                          atTop (𝓝 (W.interior t)) ∧
                        (∀ f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
                          (f = (fun τ => dlimit τ (z τ)) ∨
                           f = (fun τ => ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
                           f = (fun τ => ∫ x, g x τ (W.interior τ x) * W.interior τ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∨
                           (∃ j, f = (fun τ => ∫ x,
                             ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
                               (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) ∨
                           (∃ j, f = (fun τ => ∫ x,
                             PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
                               (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
                               (Nat.succ_pos (φ j)) (u (φ j)) τ x ∂PParabolic.FunctionSpaces.spatialMeasure D))) →
                          Tendsto (fun r : ℝ =>
                            ((PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real {τ | |τ.val-t.val| < r})⁻¹ *
                              ∫ τ in {τ : PParabolic.FunctionSpaces.Evolution.Time b T | |τ.val-t.val| < r}, |f τ-f t| ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
                            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
                        (let k := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos (φ j)) t
                         let e := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos (φ j)) (k j).succ
                         Tendsto (fun j => (e j).val) atTop (𝓝 t.val) ∧
                         Tendsto (fun j => u (φ j) (k j).succ) atTop (𝓝 (W.interior t)) ∧
                         (∀ j,
                           ‖u (φ j) (k j).succ‖ ^ 2 / 2 +
                             (∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                               ‖u (φ j) i.succ - u (φ j) i.castSucc‖ ^ 2) / 2 +
                             PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
                               ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                                 ‖w (φ j) i‖ ^ p.val =
                           ‖u (φ j) 0‖ ^ 2 / 2 + PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1) *
                             ∑ i ∈ (Finset.univ : Finset (Fin (φ j+1))).filter (fun i => i ≤ k j),
                               ∫ x, PParabolic.Existence.Internal.Evolution.uniformCellReaction hbt (Nat.succ_pos (φ j)) g i x
                                 (u (φ j) i.succ x) * u (φ j) i.succ x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
                         (∀ j, |∫ τ, ∫ x,
                           PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
                             (u (φ j)) (x,τ) * PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt
                             (Nat.succ_pos (φ j)) (u (φ j)) τ x
                             ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (e j)| ≤
                           |M| * Real.sqrt ((PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ) * K *
                             PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1))) ∧
                        Filter.limsup (fun j => ∫ τ, ∫ x,
                          ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt (Nat.succ_pos (φ j))
                            (w (φ j)) (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
                            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop ≤
                          (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
                            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
                            ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 ∧
                        (∫ τ, ∫ x, g x τ (W.interior τ x) * W.interior τ x
                          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
                          ‖W.interior t‖ ^ 2 / 2 + ‖q₀‖ ^ 2 / 2 =
                          ∫ τ, ∫ x, inner ℝ (F (x,τ)) ((z τ).gradientLp x)
                            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
 := by
  classical
  obtain ⟨AF,AR,hAF,hAR,C₁,C,Cδ,Binit,hC₁,hC,hCδ,hBinit,base⟩ :=
    PParabolic.Existence.Internal.Evolution.exists_euler_common_linearized_limits hn ho hb p hp hDboundary b T hbt q₀ M g hg
  obtain ⟨v₀,u,w,d,hfamily,A,B,K,hA,hB,hK,hlimits⟩ := base
  dsimp only at hlimits
  obtain ⟨hinit,hweighted,hchain,hstep,haction,hcanonical,hdist,hJhat,tail₁⟩ := hlimits
  obtain ⟨hVhat,hD,hbound,ht,hgap,U,σ,hσ,tail₂⟩ := tail₁
  obtain ⟨hhat,hbar,hUbound,z,hJz,hJae,hweak,hU2,tail₃⟩ := tail₂
  obtain ⟨hhat2,hbar2,G,hGsec,hGstep,hgrad,F,hF,tail₄⟩ := tail₃
  obtain ⟨Ujoint,hUjoint,hUscalar,hHjoint,hscalar,hscalarlim,hmeasure,hRm,tail₅⟩ := tail₄
  obtain ⟨hR,hRs,hRlim,hRclasses,hRsame,hfinite,hRdual,hRfinite,hd,dlimit,W,tail₆⟩ := tail₅
  obtain ⟨hddef,hdae,hdclass,hcanonicalClass,hdweak,hWclass,hshared,hW0,hWbound,hWsq,
    hdmem,hpair,hdistW,henergy,hrep,hPDE⟩ := tail₆
  obtain ⟨τ,hτ,hAE⟩ := PParabolic.Existence.Internal.Evolution.LimitPassages.ae_subsequence_full_range p.q ENNReal.ofReal_ne_top hbt
    (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (σ j))
      (fun k => u (σ j) k.succ) p.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ))) U hbar
  let φ := σ ∘ τ
  have hφ : StrictMono φ := hσ.comp hτ
  have hWU : (fun t => U t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior := by
    rw [← hWclass]
    exact PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W
  have hAEH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) t)
        atTop (𝓝 (W.interior t)) := by
    have hc := ae_all_iff.mpr fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j))
      (fun k => u (φ j) k.succ) p.q).coeFn_toLp
    filter_upwards [hAE,hc,hWU] with t hat hct hwt
    rw [hwt] at hat
    exact hat.congr (fun j => hct j)
  obtain ⟨S,hS⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_jointScalarMap (hn := hn)
    (ho := ho) (hb := hb) (b := b) (T := T) hp
  let r := fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g y.1 y.2 (Ujoint y)
  have hPDEraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      dlimit t v + (∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hPDE,hrep.2.2] with t ht hrt
    intro v
    exact (ht v).2.2.trans (integral_congr_ae (hrt.1.mono fun x hx =>
      congrArg (fun a : ℝ => g x t a*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) hx.symm))
  have hReaction (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      (fun t => ∫ x, r (x,t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, g x t (W.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hrep.2.2] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hx
    dsimp only [r]
    rw [hx]
  have hInt (v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    Wiener.Evolution.LimitPassages.integrated_equation_raw hp G hGsec S hS (fun t => dlimit t) hdmem
      (fun y => F y) (Lp.memLp F) r hRdual hPDEraw (fun t => v t) (Lp.memLp v)
  have hIntW (v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      Integrable (fun t => dlimit t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => ∫ x, g x t (W.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, g x t (W.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    ⟨(hInt v).1,(hInt v).2.1,(hInt v).2.2.1.congr (hReaction _),
      (hInt v).2.2.2.trans (integral_congr_ae (hReaction _))⟩
  have hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (φ j+1)) atTop (𝓝 0) :=
    (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T).comp hφ.tendsto_atTop
  have hdb (j : ℕ) : ‖(hd j).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (d j))‖ ≤
      B^p.conjugate⁻¹ := by
    apply PParabolic.Existence.Internal.Evolution.norm_toLp_le_of_integral_norm_rpow_bound p.dual (hd j) B
    rw [← hcanonical j]
    exact hD j
  let E := (‖q₀‖+1)^2+C*(T-b) * |M|^p.conjugate
  have hE : 0≤E := by dsimp only [E]; positivity
  have hfam := hfamily
  dsimp only at hfam
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hknots,_,_,_,hVstep,_,_⟩ := hfam
  have hfb (j : ℕ) :
      ‖(PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j)).toLp
        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos j) (w j))‖ ≤ E^p.conjugate⁻¹ := by
    rw [Lp.norm_toLp]
    have he := (PParabolic.Existence.Internal.Evolution.gradient_flux_step_product_eLpNorm_bounds hbt (Nat.succ_pos j) (w j) (hVstep j)).2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg hE _))
  obtain ⟨hRconv,hRsconv,hRstrong⟩ := hRclasses p.dual
  have hRstrong' : Tendsto (fun j => (hRfinite (φ j)).toLp
      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)))) atTop
      (𝓝 (hRdual.toLp r)) := hRstrong.comp hτ.tendsto_atTop
  have hMoving (v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    Wiener.Evolution.LimitPassages.moving_pairing_limits hp hbt G hGsec S hS (fun j => φ j+1) (fun j => Nat.succ_pos (φ j)) hmesh
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j))) (fun j => hd (φ j))
      (fun j => PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
      (fun j => PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
      (fun j => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)))
      (fun j => hRfinite (φ j)) dlimit F r hRdual
      (fun L => (hdweak L).comp hτ.tendsto_atTop) (fun L => (hF L).comp hτ.tendsto_atTop)
      hRstrong' (B^p.conjugate⁻¹) (E^p.conjugate⁻¹) (fun j => hdb (φ j)) (fun j => hfb (φ j)) v
  -- Complete good-time/shortened-energy construction follows on SAME phi.
  have hMovingW :
(∀ v : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
  let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos (φ j))
    (fun t => v t)
  (∀ j, (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
    (∫ t, ∫ x, inner ℝ
      (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
      ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
    ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j))
      g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
  Tendsto (fun j => ∫ t,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j)) t (av j t)
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 (∫ t, dlimit t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
  Tendsto (fun j => ∫ t, ∫ x, inner ℝ
    (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) (x,t))
    ((av j t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    atTop (𝓝 (∫ t, ∫ x, inner ℝ (F (x,t)) ((v t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
  Tendsto (fun j => ∫ t, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
    (Nat.succ_pos (φ j)) g (u (φ j)) (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (av j t)) hp x)
    ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    atTop (𝓝 (∫ t, ∫ x, g x t (W.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
    intro v
    have hm := hMoving v
    dsimp only at hm ⊢
    refine ⟨?_,hm.1,hm.2.1,?_⟩
    · intro j
      let av := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j))
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt (Nat.succ_pos (φ j)) (fun t => v t))
      have hav : MemLp av p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j)) _ p.q
      exact (Wiener.Evolution.LimitPassages.integrated_equation_raw hp G hGsec S hS
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (d (φ j))) (hd (φ j))
        (PParabolic.Existence.Internal.Evolution.dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
        (PParabolic.Existence.Internal.Evolution.memLp_dirichletFluxStepProductProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
        (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j))) (hRfinite (φ j))
        (hfinite.mono fun t ht v => (ht (φ j) v).2.2) av hav).2.2.2
    · simpa only [integral_congr_ae (hReaction (fun t => v t))] using hm.2.2
  have hclosedK (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j) t‖ ≤ K :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae hbt (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (u j)) K
      (Eventually.of_forall fun τ => hbound j τ) t
  have hknotsK (j : ℕ) (k : Fin (j+1+1)) : ‖u j k‖ ≤ K := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_knot] using hclosedK j (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos j) k)
  have hinitial : Tendsto (fun j => u (φ j) 0) atTop (𝓝 q₀) :=
    (hinit.comp hφ.tendsto_atTop).congr (fun j => (hchain (φ j)).1.symm)
  have hworkPhysical : (fun t => ∫ x, r (x,t)*Ujoint (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, g x t (W.interior t x)*W.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hrep.2.2] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hx
    dsimp only [r]
    rw [hx]
  have hreactTime : Integrable (fun t => ∫ x, g x t (W.interior t x)*W.interior t x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((hR 2).integrable_mul (Lp.memLp Ujoint)).integral_prod_right.congr hworkPhysical
  have hR2lim : Tendsto (fun j => (hRs (φ j) 2).toLp
      (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)))) atTop
      (𝓝 ((hR 2).toLp r)) := by
    apply Wiener.Evolution.LimitPassages.l2_class_limit_of_raw_error
    simpa only [ENNReal.ofReal_ofNat,φ,r,Function.comp_def] using (hRlim 2 (by norm_num)).comp hτ.tendsto_atTop
  have hworklim (t : PParabolic.FunctionSpaces.Evolution.Time b T) := Wiener.Evolution.LimitPassages.l2_product_time_slice_limit
    (fun j => PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g (u (φ j)))
    (fun j => PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hbt (Nat.succ_pos (φ j)) (u (φ j)))
    r (fun y => Ujoint y) (fun j => hRs (φ j) 2)
    (fun j => PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (hb := hb) hbt (Nat.succ_pos (φ j)) (u (φ j)))
    (hR 2) (Lp.memLp Ujoint) hR2lim
    (by simpa only [Lp.toLp_coeFn,φ,Function.comp_def] using hHjoint.comp hτ.tendsto_atTop)
    (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hworklimW (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      Tendsto (fun j => ∫ τ, ∫ x, PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos (φ j)) g
        (u (φ j)) (x,τ)*PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos (φ j)) (u (φ j)) τ x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop
        (𝓝 (∫ τ, ∫ x, g x τ (W.interior τ x)*W.interior τ x
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) := by
    have he := integral_congr_ae (ae_restrict_of_ae hworkPhysical :
      (fun τ => ∫ x, r (x,τ)*Ujoint (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
      (fun τ => ∫ x, g x τ (W.interior τ x)*W.interior τ x ∂PParabolic.FunctionSpaces.spatialMeasure D))
    change (∫ τ, ∫ x, r (x,τ)*Ujoint (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
      (∫ τ, ∫ x, g x τ (W.interior τ x)*W.interior τ x ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) at he
    rw [← he]
    exact hworklim t
  have hgood := Wiener.Evolution.LimitPassages.good_time_passage hn ho hb p hp hbt hK g hg u w φ hφ q₀ W z dlimit F
    hstep hknotsK hinitial hAEH hpair (hIntW z).2.1 hreactTime hworklimW hshared hW0
    (hPDE.mono fun t ht v => (ht v).2.2) henergy
  have hRclasses' (r₀ : PParabolic.Exponent) :
      ∃ hR₀ : MemLp (fun y => g y.1 y.2 (Ujoint y)) r₀.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∃ hRs₀ : ∀ j, MemLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt (Nat.succ_pos j) g (u j))
        r₀.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      Tendsto (fun j => (hRs₀ (φ j)).toLp (PParabolic.Existence.Internal.Evolution.eulerReactionStepProductProfile hbt
        (Nat.succ_pos (φ j)) g (u (φ j)))) atTop
        (𝓝 (hR₀.toLp (fun y => g y.1 y.2 (Ujoint y)))) := by
    obtain ⟨hR₀,hRs₀,hlim⟩ := hRclasses r₀
    exact ⟨hR₀,hRs₀,hlim.comp hτ.tendsto_atTop⟩
  refine ⟨AF,AR,hAF,hAR,C₁,C,Cδ,Binit,hC₁,hC,hCδ,hBinit,v₀,u,w,d,hfamily,
    A,B,K,hA,hB,hK,?_⟩
  dsimp only
  exact ⟨hinit,hweighted,hchain,hstep,haction,hcanonical,hdist,hJhat,hVhat,hD,hbound,ht,hgap,
    U,φ,hφ,hhat.comp hτ.tendsto_atTop,hbar.comp hτ.tendsto_atTop,hUbound,
    z,hJz,hJae,(fun L => (hweak L).comp hτ.tendsto_atTop),hU2,
    hhat2.comp hτ.tendsto_atTop,hbar2.comp hτ.tendsto_atTop,G,hGsec,hGstep,
    (fun L => (hgrad L).comp hτ.tendsto_atTop),F,(fun L => (hF L).comp hτ.tendsto_atTop),
    Ujoint,hUjoint,hUscalar,hHjoint.comp hτ.tendsto_atTop,hscalar,hscalarlim.comp hτ.tendsto_atTop,
    hmeasure.comp hτ.tendsto_atTop,hRm,hR,hRs,(fun q hq => (hRlim q hq).comp hτ.tendsto_atTop),
    hRclasses',hRsame,hfinite,hRdual,hRfinite,hd,dlimit,W,hddef,hdae,hdclass,
    (fun j => hcanonicalClass (τ j)),(fun L => (hdweak L).comp hτ.tendsto_atTop),
    hWclass,hshared,hW0,hWbound,hWsq,hdmem,hpair,hdistW,henergy,hrep,hPDE,hIntW,hMovingW,hgood⟩

end Wiener.Evolution.LimitPassages
end

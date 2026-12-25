/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.FiniteBounds
import PParabolic.Analysis.EpsilonYoung
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.StrongWeak
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.ShiftedFlux
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.DualExtraction
import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Equation.Evolution.SpaceTimeDualOperators
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.Equation.Evolution.MonotonicityPairings
import PParabolic.Existence.Reaction.LinearizedEnergyIdentity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.IsSmoothLiftedSolution
end Wiener.Replacement.IsSmoothLiftedSolution

@[expose] public section
open scoped NNReal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators ContDiff
namespace Wiener.Replacement
open Wiener.Evolution

/-- Source-smooth lifted equation and genuine energy class on the original interval. -/
def _root_.PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a b : ℝ} (hab : a < b)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b) : Prop :=
  ∃ (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (e f : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) he) = W.interior t) ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he W e ∧ W (PParabolic.FunctionSpaces.Evolution.initialTime hab) = q ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      f t v = ∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => inner ℝ
        (PParabolic.Equation.pFlux p ((w t).gradientLp x.val + PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      e t v + (∫ x : D, inner ℝ
        (PParabolic.Equation.pFlux p ((w t).gradientLp x.val + PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -f t v)


end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Construct the exact lifted family, the actual affine dual slopes, the literal
forcing duals and every discrete tested identity, retaining the original initial datum. -/
private theorem exists_lifted_discrete_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (a b : ℝ) (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j)) ∧
    (∀ j k v, d j k v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹ *
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) ∧
    (∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))*
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ j k, (‖u j k.succ‖^2-‖u j k.castSucc‖^2+‖u j k.succ-u j k.castSucc‖^2)/2+
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∫ x : D, inner ℝ
        (PParabolic.Equation.pFlux p ((w j k).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ x))
        ((w j k).gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) =
      -PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*f j k (w j k)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j))) ∧
    (∀ j (r : ℝ≥0∞),
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  classical
  have hs (j : ℕ) := ((PParabolic.Existence.Internal.Replacement.exists_lifted_euler_chain p).2 n hn hp D ho hb hl he a b hab F q
    (j+1) (Nat.succ_pos j)).exists
  choose u hu using hs
  choose w hw using hu
  choose fh hfh using (fun (j : ℕ) (k : Fin (j+1)) =>
    PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
      (PParabolic.Existence.Internal.Replacement.memLp_lifting_cell_forcing ho hb hab (Nat.succ_pos j) F k))
  let d : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j)
  let f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun j k => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual he (fh j k)
  have hf (j : ℕ) (k : Fin (j+1)) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      f j k v = ∫ x : D,
        ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x-
          PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))*
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
    change inner ℝ (fh j k) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) = _
    rw [L2.inner_def,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    apply integral_congr_ae
    filter_upwards [hfh j k] with x hx
    simp only [RCLike.inner_apply,conj_trivial,hx]
    exact mul_comm _ _
  refine ⟨u,w,d,f,hw,?_,hf,?_,?_,?_⟩
  · intro j k v
    exact PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply hn p ho hb he (u j) k v
  · intro j k
    have ht := ((hw j).2 k).2 (w j k)
    have ht' := ht.2.2
    rw [← hf j k (w j k),← ((hw j).2 k).1] at ht'
    have hi : inner ℝ (u j k.succ-u j k.castSucc) (u j k.succ) =
        (‖u j k.succ‖^2-‖u j k.castSucc‖^2+‖u j k.succ-u j k.castSucc‖^2)/2 := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq]
      have hs' := norm_sub_sq_real (u j k.succ) (u j k.castSucc)
      have hc := real_inner_comm (u j k.castSucc) (u j k.succ)
      linarith only [hs',hc]
    rw [hi] at ht'
    have hmul := congrArg (fun r : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*r) ht'
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).ne',one_mul] at hmul
    linarith only [hmul]
  · intro j
    exact PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb he hab (Nat.succ_pos j) (u j)
  · intro j r
    exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (w j) r,
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (d j) r,
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (f j) r⟩
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Full-flux coercivity on the genuine Lp carrier, uniformly in dimension and domain. -/
private theorem exists_integrated_fullFlux_coercivity (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (n : ℕ) (D : Set (PParabolic.Space n))
      (a b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      c*‖b‖^p.val-C*‖a‖^p.val ≤ PParabolic.Existence.Internal.Replacement.fluxPairing p (a+b) b := by
  obtain ⟨c,C,hc,hC,hpoint⟩ := PParabolic.Existence.Internal.Replacement.exists_fullFlux_coercivity_constants p
  refine ⟨c,C,hc,hC,fun n D a b => ?_⟩
  have hi := integral_mono_ae
    (((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp b)).const_mul c).sub
      ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp a)).const_mul C))
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (a+b)) (Lp.memLp b))
    (by
      filter_upwards [Lp.coeFn_add a b] with x hx
      rw [hx,Pi.add_apply,add_comm (a x) (b x)]
      exact hpoint n (b x) (a x))
  simp only [Pi.sub_apply] at hi
  rw [integral_sub ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp b)).const_mul c)
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp a)).const_mul C),
    integral_const_mul,integral_const_mul,PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp,PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp] at hi
  exact hi

/-- Structural finite-chain energy and dual budgets for the full shifted flux.
The equations are consumed as literal discrete equations, and constants depend only on p. -/
private theorem exists_fullFlux_finite_budget_constants (p : PParabolic.Exponent) :
    ∃ K E : ℝ, 0<K ∧ 0<E ∧
    ∀ (n : ℕ) (hn : 2≤n) (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) (N : ℕ) (h : ℝ), 0<h →
    ∀ (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (a : Fin N → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (d f : Fin N → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      (∀ k, u k.succ=(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) he)) →
      (∀ k v, d k v=h⁻¹*inner ℝ (u k.succ-u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) →
      (∀ k v, d k v+PParabolic.Existence.Internal.Replacement.fluxPairing p (a k+(w k).gradientLp) v.gradientLp = -f k v) →
      let R := ‖u 0‖^2+h*(∑ k, ‖a k‖^p.val)+h*(∑ k, ‖f k‖^p.conjugate)
      (∀ j, ‖u j‖^2 ≤ K*R) ∧
      (∀ j, ‖u j‖^2+(∑ k : Fin N, ‖u k.succ-u k.castSucc‖^2)+h*(∑ k, ‖w k‖^p.val) ≤ K*R) ∧
      h*(∑ k, ‖d k‖^p.conjugate) ≤
        E*(h*(∑ k, ‖a k‖^p.val)+h*(∑ k, ‖w k‖^p.val)+h*(∑ k, ‖f k‖^p.conjugate)) := by
  obtain ⟨c,C,hc,hC,hcoerc⟩ := exists_integrated_fullFlux_coercivity p
  let Y := (p.val*(c/2))^(-p.conjugate/p.val)/p.conjugate
  have hY : 0<Y := div_pos (Real.rpow_pos_of_pos (mul_pos p.pos (by positivity)) _) p.dual.pos
  let L := 1+C+Y
  have hL : 0<L := by dsimp only [L]; positivity
  obtain ⟨E,hE,hpower⟩ := PParabolic.Existence.Internal.Replacement.exists_discrete_power_constant p
  refine ⟨(4+2/c)*L,E+1,mul_pos (by positivity) hL,by positivity,?_⟩
  intro n hn D ho hb he N h hh u w a d f huw hd heq
  let R := ‖u 0‖^2+h*(∑ k, ‖a k‖^p.val)+h*(∑ k, ‖f k‖^p.conjugate)
  have ha0 : 0≤h*(∑ k, ‖a k‖^p.val) := mul_nonneg hh.le
    (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _))
  have hw0 : 0≤h*(∑ k, ‖w k‖^p.val) := mul_nonneg hh.le
    (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _))
  have hf0 : 0≤h*(∑ k, ‖f k‖^p.conjugate) := mul_nonneg hh.le
    (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _))
  have hR : 0≤R := by dsimp only [R]; positivity
  have hstep (k : Fin N) :
      ‖u k.succ‖^2/2+‖u k.succ-u k.castSucc‖^2/2+(h*c/2)*‖w k‖^p.val ≤
      ‖u k.castSucc‖^2/2+h*(C*‖a k‖^p.val+Y*‖f k‖^p.conjugate) := by
    have ht := heq k (w k)
    rw [hd,← huw] at ht
    have hi : inner ℝ (u k.succ-u k.castSucc) (u k.succ) =
        (‖u k.succ‖^2-‖u k.castSucc‖^2+‖u k.succ-u k.castSucc‖^2)/2 := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq]
      have hs := norm_sub_sq_real (u k.succ) (u k.castSucc)
      have hs' := real_inner_comm (u k.castSucc) (u k.succ)
      linarith only [hs,hs']
    rw [hi] at ht
    have ht' := congrArg (fun r : ℝ => h*r) ht
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul] at ht'
    have hc' := mul_le_mul_of_nonneg_left
      (hcoerc n D (a k) (w k).gradientLp) hh.le
    rw [← PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient] at hc'
    have hb' : -f k (w k) ≤ ‖f k‖*‖w k‖ := (neg_le_abs _).trans ((f k).le_opNorm (w k))
    have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (c/2) ‖w k‖ ‖f k‖
      (Real.HolderConjugate.conjExponent p.one_lt) (by positivity) (norm_nonneg _) (norm_nonneg _)
    rw [mul_comm ‖w k‖] at hy
    change _ ≤ c/2*‖w k‖^p.val+Y*‖f k‖^p.conjugate at hy
    have hforce := mul_le_mul_of_nonneg_left (hb'.trans hy) hh.le
    linarith only [ht',hc',hforce]
  have hpre := PParabolic.Existence.Internal.Replacement.finite_energy_prefix (fun j => ‖u j‖^2/2)
    (fun k => ‖u k.succ-u k.castSucc‖^2/2)
    (fun k => (h*c/2)*‖w k‖^p.val)
    (fun k => h*(C*‖a k‖^p.val+Y*‖f k‖^p.conjugate)) hstep
  have hload (j : Fin (N+1)) :
      ‖u 0‖^2/2+(∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, h*(C*‖a k‖^p.val+Y*‖f k‖^p.conjugate)) ≤ L*R := by
    have hpref : (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, h*(C*‖a k‖^p.val+Y*‖f k‖^p.conjugate)) ≤
        h*C*(∑ k, ‖a k‖^p.val)+h*Y*(∑ k, ‖f k‖^p.conjugate) := by
      calc
        _ ≤ ∑ k : Fin N, h*(C*‖a k‖^p.val+Y*‖f k‖^p.conjugate) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by positivity)
        _ = _ := by
          simp_rw [mul_add,← mul_assoc]
          rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have hu0 := sq_nonneg ‖u 0‖
    dsimp only [L,R]
    nlinarith only [hpref,ha0,hf0,hu0,hC,hY]
  have hbnd (j : Fin (N+1)) := (hpre j).trans (hload j)
  have hmax (j : Fin (N+1)) : ‖u j‖^2 ≤ 2*L*R := by
    have hj : 0≤∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, ‖u k.succ-u k.castSucc‖^2/2 :=
      Finset.sum_nonneg (fun k _ => div_nonneg (sq_nonneg _) (by norm_num))
    have hv : 0≤∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, (h*c/2)*‖w k‖^p.val :=
      Finset.sum_nonneg (fun k _ => by positivity)
    linarith only [hbnd j,hj,hv]
  have hall := hbnd (Fin.last N)
  rw [PParabolic.Existence.Internal.Replacement.precedingCells_last] at hall
  simp only [← Finset.sum_div,← Finset.mul_sum] at hall
  have hj0 : 0≤∑ k : Fin N, ‖u k.succ-u k.castSucc‖^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hlast0 := sq_nonneg ‖u (Fin.last N)‖
  have hjump : (∑ k : Fin N, ‖u k.succ-u k.castSucc‖^2) ≤ 2*L*R := by
    nlinarith only [hall,hlast0,hw0,hc]
  have hgrad : h*(∑ k, ‖w k‖^p.val) ≤ 2*L*R/c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hall,hlast0,hj0]
  have htotal (j : Fin (N+1)) : ‖u j‖^2+(∑ k : Fin N, ‖u k.succ-u k.castSucc‖^2)+
      h*(∑ k, ‖w k‖^p.val) ≤ ((4+2/c)*L)*R := by
    have hh := add_le_add (add_le_add (hmax j) hjump) hgrad
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  refine ⟨?_,htotal,?_⟩
  · intro j
    exact (le_add_of_nonneg_right (add_nonneg hj0 hw0)).trans (by
      simpa only [R,add_assoc] using htotal j)
  · have hdnorm (k : Fin N) : ‖d k‖ ≤ (‖a k‖+‖w k‖)^(p.val-1)+‖f k‖ := by
      apply (d k).opNorm_le_bound (by positivity)
      intro v
      have ht := heq k v
      have habs : ‖d k v‖ ≤ ‖PParabolic.Existence.Internal.Replacement.fluxPairing p (a k+(w k).gradientLp) v.gradientLp‖+‖f k v‖ := by
        have he : d k v= -PParabolic.Existence.Internal.Replacement.fluxPairing p (a k+(w k).gradientLp) v.gradientLp-f k v := by linarith only [ht]
        rw [he]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
      have hflux := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p (a k+(w k).gradientLp) v.gradientLp
      rw [← PParabolic.Existence.Internal.Replacement.fluxPairing_apply,← PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient] at hflux
      have hnorm : ‖a k+(w k).gradientLp‖ ≤ ‖a k‖+‖w k‖ := by
        simpa only [← PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient] using norm_add_le (a k) (w k).gradientLp
      have hpwr := Real.rpow_le_rpow (norm_nonneg _) hnorm (sub_nonneg.mpr p.one_lt.le)
      have hfv := (f k).le_opNorm v
      have hfbound := mul_le_mul_of_nonneg_right hpwr (norm_nonneg v)
      simp only [Real.norm_eq_abs] at habs hfv ⊢
      linarith only [habs,hflux,hfv,hfbound]
    have hdpoint (k : Fin N) : ‖d k‖^p.conjugate ≤
        (E+1)*(‖a k‖^p.val+‖w k‖^p.val+‖f k‖^p.conjugate) := by
      have hn := hdnorm k
      have hshift : 0≤‖a k‖^(p.val-1) := Real.rpow_nonneg (norm_nonneg _) _
      have hbound : ‖d k‖ ≤ (‖a k‖+‖w k‖)^(p.val-1)+‖a k‖^(p.val-1)+‖f k‖ := by
        linarith only [hn,hshift]
      have hmono := Real.rpow_le_rpow (norm_nonneg (d k)) hbound p.dual.pos.le
      rw [PParabolic.Exponent.dual_val] at hmono
      have hp := hpower _ _ _ (norm_nonneg (a k)) (norm_nonneg (w k)) (norm_nonneg (f k))
      have hs : 0≤‖a k‖^p.val+‖w k‖^p.val+‖f k‖^p.conjugate := by positivity
      linarith only [hmono,hp,hs]
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hdpoint k)) hh.le
    have hs : h*(∑ k, ‖d k‖^p.conjugate) ≤
        h*((E+1)*(∑ k : Fin N, (‖a k‖^p.val+‖w k‖^p.val+‖f k‖^p.conjugate))) := by
      simpa only [← Finset.mul_sum] using hsum
    calc
      _ ≤ _ := hs
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib]; ring
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Original-data lifted families with the structural full-flux energy and dual estimates.
The constants are chosen before the lifting and its arbitrary H initial datum. -/
private theorem exists_lifted_discrete_energy_family
    (n : ℕ) (hn : 2≤n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    (a b : ℝ) (hab : a<b) :
    ∃ K E : ℝ, 0<K ∧ 0<E ∧ ∀ (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D),
    ∃ (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (A : (j : ℕ) → Fin (j+1) → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
    (∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j)) ∧
    (∀ j k v, d j k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹*
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) ∧
    (∀ j k v, f j k v=∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))*
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ j k, (fun x : D => A j k x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
      PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ) ∧
    (∀ j,
      let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)
      let R := ‖q‖^2+h*(∑ k, ‖A j k‖^p.val)+h*(∑ k, ‖f j k‖^p.conjugate)
      (∀ k, ‖u j k‖^2≤K*R) ∧
      (∀ k, ‖u j k‖^2+(∑ i : Fin (j+1), ‖u j i.succ-u j i.castSucc‖^2)+
        h*(∑ i, ‖w j i‖^p.val)≤K*R) ∧
      h*(∑ k, ‖d j k‖^p.conjugate)≤E*
        (h*(∑ k, ‖A j k‖^p.val)+h*(∑ k, ‖w j k‖^p.val)+h*(∑ k, ‖f j k‖^p.conjugate))) := by
  classical
  obtain ⟨K,E,hK,hE,hbudget⟩ := exists_fullFlux_finite_budget_constants p
  refine ⟨K,E,hK,hE,fun F q => ?_⟩
  obtain ⟨u,w,d,f,hchain,hd,hf,_,_,_⟩ :=
    exists_lifted_discrete_data n hn p hp D ho hb hl he a b hab F q
  choose A hA using (fun (j : ℕ) (k : Fin (j+1)) => PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
    (PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab (Nat.succ_pos j) F k p.q))
  refine ⟨u,w,d,f,A,hchain,hd,hf,hA,fun j => ?_⟩
  have hflux (k : Fin (j+1)) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      PParabolic.Existence.Internal.Replacement.fluxPairing p (A j k+(w j k).gradientLp) v.gradientLp =
      ∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x.val+
        PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ x)) (v.gradientLp x.val)
          ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
    rw [PParabolic.Existence.Internal.Replacement.fluxPairing_apply,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    have ha : (fun x : D => (A j k+(w j k).gradientLp) x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => A j k x.val+(w j k).gradientLp x.val) :=
      (ae_restrict_iff_subtype ho.measurableSet).mp (Lp.coeFn_add (A j k) (w j k).gradientLp)
    apply integral_congr_ae
    filter_upwards [ha,hA j k] with x hx hxA
    rw [hx,hxA,add_comm]
  have heq (k : Fin (j+1)) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      d j k v+PParabolic.Existence.Internal.Replacement.fluxPairing p (A j k+(w j k).gradientLp) v.gradientLp = -f j k v := by
    rw [hd,hflux,hf]
    exact (((hchain j).2 k).2 v).2.2
  have hbnd := hbudget n hn D ho hb he (j+1) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)) (u j) (w j) (A j) (d j) (f j)
    (fun k => ((hchain j).2 k).1) (hd j) heq
  simpa only [(hchain j).1] using hbnd
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- The literal positive-cell gradients have one bound independent of the mesh. -/
private theorem exists_uniform_liftingAverageGradient_bound
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hb : Bornology.IsBounded D)
    (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ G : ℝ, 0≤G ∧ ∀ (N : ℕ) (hN : 0<N) (k : Fin N) (x : D),
      ‖PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x‖ ≤ G := by
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ F.toFun z).comp
    (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp continuousOn_const
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    (hBc.mono F.contains).norm
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
  refine ⟨‖T‖*max C 0,mul_nonneg T.opNorm_nonneg (le_max_right _ _),fun N hN k x => ?_⟩
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
  let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hder := (PParabolic.Existence.Internal.Replacement.hasFDerivAt_lifting_integral F ν x).const_smul (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹
  have heq : PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x =
      T (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => B (x.val,t.val)) k) := by
    change T (fderiv ℝ (fun y : PParabolic.Space n => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (y,t.val)) k) x.val) = _
    have hd : fderiv ℝ (fun y : PParabolic.Space n => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (y,t.val)) k) x.val =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ • ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, B (x.val,t.val) ∂ν := hder.fderiv
    rw [hd]
    rfl
  rw [heq]
  apply (T.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ T.opNorm_nonneg
  apply PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le hab hN
  intro t
  exact (hC (mem_image_of_mem _ ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩)).trans
    (le_max_left _ _)

/-- One source-smooth time Lipschitz bound works for every original spatial point. -/
private theorem exists_uniform_lifting_time_lipschitz
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hb : Bornology.IsBounded D)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ C : ℝ≥0, ∀ x : D, LipschitzOnWith C (fun t : ℝ => F.toFun (x.val,t)) (Icc a b) := by
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ F.toFun z).comp
    (ContinuousLinearMap.inr ℝ (PParabolic.Space n) ℝ)
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp continuousOn_const
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    (hBc.mono F.contains).norm
  let K : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  refine ⟨K,fun x => ?_⟩
  apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun t => B (x.val,t))
  · intro t ht
    have hpt : (x.val,t) ∈ F.neighborhood := F.contains ⟨subset_closure x.property,ht⟩
    have hd := (F.smooth.differentiableOn (by norm_num)).differentiableAt (F.isOpen.mem_nhds hpt)
    exact (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x.val t)).hasFDerivWithinAt
  · intro t ht
    apply NNReal.coe_le_coe.mp
    change ‖B (x.val,t)‖≤max C 0
    exact (hC (mem_image_of_mem _ ⟨subset_closure x.property,ht⟩)).trans (le_max_left _ _)

/-- A literal cell mean stays within C h of either endpoint for a C-Lipschitz profile. -/
private theorem norm_uniformTimeAverage_sub_closed_endpoint_le
    {a b : ℝ} (hab : a<b) {N : ℕ} (hN : 0<N) {g : ℝ → ℝ} {C : ℝ≥0}
    (hg : LipschitzOnWith C g (Icc a b)) (k : Fin N) (s : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (hleft : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val≤s.val)
    (hright : s.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ).val) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val) k-g s.val‖ ≤
      (C:ℝ)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
  let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN
  have hmass : ν.real univ=PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hN k).le,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hc : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val) := by
    apply hg.continuousOn.comp_continuous continuous_subtype_val
    intro t
    exact ⟨t.property.1.le,t.property.2.le⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hg.continuousOn.norm
  have hfi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val) ν :=
    Integrable.mono' (integrable_const M) hc.aestronglyMeasurable
      (Eventually.of_forall (fun t => hM (mem_image_of_mem _ ⟨t.property.1.le,t.property.2.le⟩)))
  have heq : PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g t.val) k-g s.val =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ • ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (g t.val-g s.val) ∂ν := by
    rw [integral_sub hfi (integrable_const _),integral_const,hmass,smul_sub,
      smul_smul,inv_mul_cancel₀ hh.ne',one_smul]
    rfl
  have hbound : ∀ᵐ t ∂ν, ‖g t.val-g s.val‖≤(C:ℝ)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N := by
    filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ))] with t ht
    have hτ : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val<t.val ∧
        t.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ).val := ht
    have hlip := hg.dist_le_mul t.val ⟨t.property.1.le,t.property.2.le⟩ s.val s.property
    have hdist : dist t.val s.val≤PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N := by
      rw [Real.dist_eq,abs_le]
      have hlen := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab hN k
      constructor <;> linarith only [hτ.1,hτ.2,hleft,hright,hlen]
    have hlip' : ‖g t.val-g s.val‖≤(C:ℝ)*dist t.val s.val := by
      simpa only [dist_eq_norm] using hlip
    exact hlip'.trans (mul_le_mul_of_nonneg_left hdist C.coe_nonneg)
  rw [heq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hbnd := norm_integral_le_of_norm_le_const hbound
  rw [hmass] at hbnd
  calc
    _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹*((C:ℝ)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N) :=
      mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hh.le)
    _ = _ := by field_simp

/-- The literal lifted cell forcing has one bound for every mesh, including its first cell. -/
private theorem exists_uniform_lifting_cell_forcing_bound
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hb : Bornology.IsBounded D)
    (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ M : ℝ, 0≤M ∧ ∀ (N : ℕ) (hN : 0<N) (k : Fin N) (x : D),
      ‖(PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N‖≤M := by
  obtain ⟨C,hC⟩ := exists_uniform_lifting_time_lipschitz hb F
  refine ⟨2*(C:ℝ),by positivity,fun N hN k x => ?_⟩
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN
  have hcur := norm_uniformTimeAverage_sub_closed_endpoint_le hab hN (hC x) k
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) le_rfl (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hN k).le
  have hdiff : ‖PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x‖≤
      2*(C:ℝ)*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N := by
    by_cases hk : k=0
    · subst k
      simpa only [PParabolic.Existence.Internal.Replacement.liftingAverage,Fin.cases_succ,Fin.castSucc_zero,Fin.cases_zero,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero,PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using hcur.trans (by nlinarith only [C.coe_nonneg,hh])
    · let l : Fin N := ⟨k.val-1,by omega⟩
      have hl : l.succ=k.castSucc := by
        apply Fin.ext
        change k.val-1+1=k.val
        have hkval : k.val≠0 := by intro h; apply hk; exact Fin.ext h
        omega
      have hprev := norm_uniformTimeAverage_sub_closed_endpoint_le hab hN (hC x) l
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.succ) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hN l).le le_rfl
      have ht := norm_sub_le
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) k-
          F.toFun (x.val,(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val))
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) l-
          F.toFun (x.val,(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val))
      rw [hl] at hprev
      simp only [sub_sub_sub_cancel_right] at ht
      change ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) k-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x‖≤_
      rw [← hl]
      change ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) k-
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) l‖≤_
      linarith only [ht,hcur,hprev]
  rw [norm_div,Real.norm_of_nonneg hh.le]
  exact (div_le_iff₀ hh).mpr hdiff
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- The original smooth lifting produces actual chains with mesh-uniform energy and
original-dual derivative budgets. The original H initial knot is retained at every mesh. -/
private theorem exists_lifted_uniform_discrete_family
    (n : ℕ) (hn : 2≤n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    (a b : ℝ) (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ B : ℝ, 0<B ∧
    ∃ (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    (∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j)) ∧
    (∀ j k v, d j k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹*
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) ∧
    (∀ j k v, f j k v=∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))*
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ j, (∀ k, ‖u j k‖^2≤B) ∧
      (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2)+
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val)≤B ∧
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖d j k‖^p.conjugate)≤B) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨K,E,hK,hE,hproduce⟩ := exists_lifted_discrete_energy_family n hn p hp D ho hb hl he a b hab
  obtain ⟨u,w,d,f,A,hchain,hd,hf,hA,henergy⟩ := hproduce F q
  obtain ⟨G,hG,hGbound⟩ := exists_uniform_liftingAverageGradient_bound hb hab F
  obtain ⟨M,hM,hMbound⟩ := exists_uniform_lifting_cell_forcing_bound hb hab F
  let AG : ℝ := (measureUnivNNReal μ : ℝ)^p.q.toReal⁻¹*G
  let FM : ℝ := (measureUnivNNReal μ : ℝ)^(2:ℝ≥0∞).toReal⁻¹*M
  let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) he
  let FG := ‖Q‖*FM
  have hAG : 0≤AG := mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hG
  have hFM : 0≤FM := mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hM
  have hFG : 0≤FG := mul_nonneg Q.opNorm_nonneg hFM
  have hAbound (j : ℕ) (k : Fin (j+1)) : ‖A j k‖≤AG := by
    apply Lp.norm_le_of_ae_bound hG
    apply (ae_restrict_iff_subtype ho.measurableSet).mpr
    filter_upwards [hA j k] with x hx
    rw [hx]
    exact hGbound (j+1) (Nat.succ_pos j) k x
  have hfbound (j : ℕ) (k : Fin (j+1)) : ‖f j k‖≤FG := by
    obtain ⟨v,hv⟩ := PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
      (PParabolic.Existence.Internal.Replacement.memLp_lifting_cell_forcing ho hb hab (Nat.succ_pos j) F k)
    have hvbound : ‖v‖≤FM := by
      apply Lp.norm_le_of_ae_bound hM
      apply (ae_restrict_iff_subtype ho.measurableSet).mpr
      filter_upwards [hv] with x hx
      rw [hx]
      exact hMbound (j+1) (Nat.succ_pos j) k x
    have hfclass : f j k=PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual he v := by
      ext z
      rw [hf,PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply,L2.inner_def,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      simp only [RCLike.inner_apply,conj_trivial,hx]
      exact mul_comm _ _
    rw [hfclass]
    exact (PParabolic.FunctionSpaces.DirichletSpace.norm_hToDual_apply_le he v).trans
      (mul_le_mul_of_nonneg_left hvbound Q.opNorm_nonneg)
  have hAsum (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖A j k‖^p.val)≤(b-a)*AG^p.val := by
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hAbound j k) p.pos.le))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count (Nat.succ_pos j)] using hs
  have hFsum (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖f j k‖^p.conjugate)≤(b-a)*FG^p.conjugate := by
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hfbound j k) p.dual.pos.le))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
    simpa only [PParabolic.Exponent.dual_val,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count (Nat.succ_pos j)] using hs
  let R := ‖q‖^2+(b-a)*AG^p.val+(b-a)*FG^p.conjugate
  let U := K*R
  let T := E*((b-a)*AG^p.val+U+(b-a)*FG^p.conjugate)
  have hR : 0≤R := by dsimp only [R]; positivity
  have hU : 0≤U := mul_nonneg hK.le hR
  have hT : 0≤T := by dsimp only [T]; positivity
  refine ⟨U+T+1,by positivity,u,w,d,f,hchain,hd,hf,fun j => ?_⟩
  have hRj : ‖q‖^2+PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖A j k‖^p.val)+
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖f j k‖^p.conjugate)≤R := by
    dsimp only [R]
    linarith only [hAsum j,hFsum j]
  have hwhole (k : Fin ((j+1)+1)) : ‖u j k‖^2+(∑ i : Fin (j+1), ‖u j i.succ-u j i.castSucc‖^2)+
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ i, ‖w j i‖^p.val)≤U :=
    ((henergy j).2.1 k).trans (mul_le_mul_of_nonneg_left hRj hK.le)
  have hj0 : 0≤∑ i : Fin (j+1), ‖u j i.succ-u j i.castSucc‖^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hw0 : 0≤PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ i, ‖w j i‖^p.val) :=
    mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
      (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))
  have hVj : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ i, ‖w j i‖^p.val)≤U := by
    linarith only [hwhole 0,hj0,sq_nonneg ‖u j 0‖]
  have hDj : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖d j k‖^p.conjugate)≤T :=
    ((henergy j).2.2).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hAsum j) hVj) (hFsum j)) hE.le)
  refine ⟨fun k => ?_,?_,?_⟩
  · linarith only [hwhole k,hj0,hw0,hT]
  · linarith only [hwhole 0,sq_nonneg ‖u j 0‖,hT]
  · linarith only [hDj,hU]
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution Wiener.Replacement.Compactness

/-- Strong H compactness of the original positive-time steps with arbitrary H initial knots.
Only an auxiliary interpolant repeats the first V state; the original family is unchanged. -/
private theorem exists_strong_step_limit_with_H_initial
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) {a b : ℝ} (hab : a<b)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (huw : ∀ j k, u j k.succ=(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w j k)) he))
    (A B E J : ℝ)
    (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val) ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb he hab (Nat.succ_pos j)
      (u j) t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ B)
    (hH : ∀ j k, ‖u j k‖^2 ≤ E)
    (hJ : ∀ j, (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2) ≤ J) :
    ∃ (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      StrictMono σ ∧
      Tendsto (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w (σ j) k)) he)) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w (σ j) k)) he))))
        atTop (𝓝 U) := by
  let v : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun j => Fin.cases (w j 0) (w j)
  let z : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D := fun j k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v j k)) he)
  have hz (j : ℕ) (k : Fin ((j+1)+1)) :
      z j k=if k=0 then u j (0 : Fin (j+1)).succ else u j k := by
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa only [v,z,Fin.cases_zero,ite_true] using (huw j 0).symm
    · simpa only [v,z,Fin.cases_succ,Fin.succ_ne_zero,ite_false] using (huw j i).symm
  have hzs (j : ℕ) (k : Fin (j+1)) : z j k.succ=u j k.succ := by
    rw [hz,if_neg (Fin.succ_ne_zero _)]
  have hzc (j : ℕ) (k : Fin (j+1)) (hk : k≠0) : z j k.castSucc=u j k.castSucc := by
    rw [hz,if_neg]
    intro h
    apply hk
    apply Fin.ext
    exact congrArg (fun i : Fin ((j+1)+1) => i.val) h
  have hdpoint (j : ℕ) (k : Fin (j+1)) :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (z j) k‖ ≤
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j) k‖ := by
    by_cases hk : k=0
    · subst k
      have hz0 : z j (0 : Fin (j+1)).castSucc=u j (0 : Fin (j+1)).succ := by
        simp only [hz,Fin.castSucc_zero,ite_true]
      have hzero : PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (z j) 0=0 := by
        ext x
        rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply,hzs,hz0,sub_self,inner_zero_left,mul_zero]
        rfl
      rw [hzero,norm_zero]
      exact norm_nonneg _
    · have hsame : PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (z j) k=
          PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j) k := by
        ext x
        rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply,PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply,hzs,hzc j k hk]
      exact (congrArg norm hsame).le
  have hDbound (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb he hab (Nat.succ_pos j)
      (z j) t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ B := by
    change (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
      (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (z j)) t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ B
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hdpoint j k) p.dual.pos.le))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
    simp only [PParabolic.Exponent.dual_val] at hs
    exact hs.trans (by simpa only [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative,PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile] using! hD j)
  have hVbound (j : ℕ) : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos j) (v j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖^p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
      (2:ℝ)^(p.val-1)*(3*A) := by
    have ht := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial p hab (Nat.succ_pos j) (v j)
    have hfirst : ‖w j 0‖^p.val ≤ ∑ k, ‖w j k‖^p.val :=
      Finset.single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ 0)
    simp only [v,Fin.cases_zero,Fin.cases_succ] at ht
    apply ht.trans
    have hfirst' := mul_le_mul_of_nonneg_left hfirst (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
    have hwhole : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(‖w j 0‖^p.val+2*(∑ k, ‖w j k‖^p.val)) ≤ 3*A := by
      linarith only [hfirst',hV j]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hwhole
      (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (p.val-1))
  let Hhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos j) (z j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hzH (j : ℕ) (k : Fin ((j+1)+1)) : ‖z j k‖^2 ≤ E := by
    rw [hz]
    split_ifs <;> exact hH j _
  have hbound (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖Hhat j t‖ ≤ Real.sqrt E :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hab (Nat.succ_pos j) (z j)
      (fun k => Real.le_sqrt_of_sq_le (hzH j k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hshare (j : ℕ) : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap he
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos j) (v j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Hhat j :=
    Eventually.of_forall (fun t => PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap he)
      hab (Nat.succ_pos j) (v j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hmod := PParabolic.Existence.Internal.Evolution.uniform_affineTimeTranslation_H_modulus hn p ho hb he hab v
    ((2:ℝ)^(p.val-1)*(3*A)) B hVbound hDbound
  have htot := PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_timeLp he hab
    (fun j (t : PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos j) (v j) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (fun j => PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos j) (v j) p.q)
    ((2:ℝ)^(p.val-1)*(3*A)) hVbound Hhat
    (fun j => (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos j) (z j) p.q).aestronglyMeasurable)
    hbound hshare hmod
  obtain ⟨U,_,σ,hσ,hlim⟩ := htot.closure.isCompact_of_isClosed isClosed_closure |>.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  have hjump (j : ℕ) : (∑ k : Fin (j+1), ‖z j k.succ-z j k.castSucc‖^2) ≤ J := by
    apply (Finset.sum_le_sum (fun k _ => ?_)).trans (hJ j)
    by_cases hk : k=0
    · subst k
      simp only [hzs,hz,Fin.castSucc_zero,ite_true,sub_self,norm_zero,zero_pow (by decide : 2≠0)]
      exact sq_nonneg _
    · rw [hzs,hzc j k hk]
  have hgap := PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero hab z E J hzH hjump p.val p.one_lt.le
  have hdist : Tendsto (fun j => dist
      ((PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos j) (z j) p.q).toLp (Hhat j))
      (PParabolic.Existence.Internal.Replacement.Compactness.stepH he hab (Nat.succ_pos j) (w j) p.q)) atTop (𝓝 0) := by
    have hfin (j : ℕ) := (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hab (Nat.succ_pos j) (z j) p.q).eLpNorm_ne_top
    have ht := (ENNReal.tendsto_toReal_zero_iff hfin).mpr hgap
    convert ht using 1
    funext j
    rw [dist_eq_norm,PParabolic.Existence.Internal.Replacement.Compactness.stepH,← MemLp.toLp_sub,Lp.norm_toLp]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    exact Eventually.of_forall (fun t => by
      dsimp only [Hhat,PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile]
      simp only [Pi.sub_apply,PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,hzs,huw])
  exact ⟨σ,U,hσ,hlim.congr_dist (hdist.comp hσ.tendsto_atTop)⟩
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution Wiener.Replacement.Compactness

/-- The original smooth data produce one shared strong H/weak V subsequence of the
actual lifted chains, with uniform energy and original-dual derivative bounds. -/
private theorem exists_lifted_strong_weak_family
    (n : ℕ) (hn : 2≤n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    (a b : ℝ) (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ B : ℝ, 0<B ∧
    ∃ (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
    StrictMono σ ∧
    (∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j)) ∧
    (∀ j k v, d j k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹*
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) ∧
    (∀ j k v, f j k v=∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))*
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ j, (∀ k, ‖u j k‖^2≤B) ∧
      (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2)+
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val)≤B ∧
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖d j k‖^p.conjugate)≤B) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j))) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t-U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he)=U t) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) p.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j))))) atTop (𝓝 (L z))) := by
  obtain ⟨B,hB,u,w,d,f,hchain,hd,hf,hbudget⟩ :=
    exists_lifted_uniform_discrete_family n hn p hp D ho hb hl he a b hab F q
  have huv (j : ℕ) (k : Fin (j+1)) := ((hchain j).2 k).1
  have hslopes (j : ℕ) : d j=PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j) := by
    funext k
    ext v
    rw [hd,PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply]
  have hV (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val)≤B := by
    have hj0 : 0≤∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    linarith only [(hbudget j).2.1,hj0]
  have hJ (j : ℕ) : (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2)≤B := by
    have hv0 : 0≤PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val) :=
      mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
        (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _))
    linarith only [(hbudget j).2.1,hv0]
  have hD (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb he hab (Nat.succ_pos j)
      (u j) t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤B := by
    change (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
      (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j)) t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤B
    rw [← hslopes,PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact (hbudget j).2.2
  obtain ⟨φ,U,hφ,hlim⟩ := exists_strong_step_limit_with_H_initial hn p ho hb he hab
    u w huv B B B B hV hD (fun j => (hbudget j).1) hJ
  have hVint (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) t‖^p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤B := by rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]; exact hV j
  obtain ⟨z,ψ,hψ,hweak⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound a b
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (φ j)) (w (φ j)))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (φ j)) (w (φ j)) p.q)
    ⟨B,fun j => hVint (φ j)⟩
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hlimσ := hlim.comp hψ.tendsto_atTop
  let JL := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) he).compLpL
    p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  have hJz : JL z=U := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hweak (L.comp JL)
    have hs := (L.continuous.tendsto U).comp hlimσ
    change Tendsto (fun j => L (JL (PParabolic.Existence.Internal.Replacement.Compactness.stepV hab (Nat.succ_pos (σ j)) (w (σ j)))))
      atTop (𝓝 (L (JL z))) at hw
    simp only [JL,PParabolic.Existence.Internal.Replacement.Compactness.map_stepV] at hw
    exact tendsto_nhds_unique hw hs
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he)=U t := by
    have h := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap he).coeFn_compLpL z
    rw [hJz] at h
    exact h.symm
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ U).mp hlimσ
  have hraw : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t-U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := by
    convert hnorm using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [(PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
      (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w (σ j) k)) he)) p.q).coeFn_toLp] with t ht
    simp only [Pi.sub_apply]
    change _=PParabolic.Existence.Internal.Replacement.Compactness.stepH he hab (Nat.succ_pos (σ j)) (w (σ j)) p.q t-U t
    dsimp only [PParabolic.Existence.Internal.Replacement.Compactness.stepH]
    rw [ht]
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,huv]
  refine ⟨B,hB,u,w,d,f,σ,U,z,hσ,hchain,hd,hf,hbudget,?_,hraw,hshare,hweak⟩
  intro j
  rw [hslopes]
  exact PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb he hab (Nat.succ_pos j) (u j)
end Wiener.Replacement

namespace Wiener.Evolution

/-- Literal right-continuous cell means converge at every interior continuity point. -/
private theorem tendsto_uniformTimeAverageProfile_at_continuity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a<b) (f : PParabolic.FunctionSpaces.Evolution.Time a b → E)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (t : PParabolic.FunctionSpaces.Evolution.Time a b) (ht : ContinuousAt f t) :
    Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos j) f t) atTop (𝓝 (f t)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp ht (ε/2) (half_pos hε)
  have hsmall := (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ a b).eventually_lt_const hδ
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hsmall
  refine ⟨J,fun j hj => ?_⟩
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) t
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.succ)
  let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hcell := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab (Nat.succ_pos j) t
  have hlen := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab (Nat.succ_pos j) k
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)
  have hbound : ∀ᵐ s ∂ν, ‖f t-f s‖≤ε/2 := by
    filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.succ))]
      with s hs
    have hscell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.castSucc).val<s.val ∧
      s.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.succ).val := hs
    have htcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.castSucc).val<t.val ∧
      t.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos j) k.succ).val := hcell
    have hd : dist s t<δ := by
      rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
      constructor <;> linarith only [hscell.1,hscell.2,htcell.1,htcell.2,hlen,hJ j hj]
    have he := hnear hd
    exact (by simpa only [dist_eq_norm,norm_sub_rev] using he.le)
  have hmass : ν.real univ=PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab (Nat.succ_pos j) k).le,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hint : (∫ s, ‖f t-f s‖ ∂ν)≤ε/2*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1) := by
    have hi := integral_mono_ae (((integrable_const _).sub hf.integrableOn).norm)
      (integrable_const (ε/2)) hbound
    change (∫ s, ‖f t-f s‖ ∂ν)≤∫ s, (ε/2) ∂ν at hi
    rw [integral_const,hmass,smul_eq_mul,mul_comm] at hi
    exact hi
  have he := PParabolic.FunctionSpaces.Internal.Evolution.norm_sub_uniformTimeAverage_le hab (Nat.succ_pos j) hf k t
  have hu : ‖f t-PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.succ_pos j) f k‖≤ε/2 := by
    apply he.trans
    calc
      _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹*(ε/2*PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)
      _ = _ := by field_simp
  exact (by simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile,PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,dist_eq_norm,norm_sub_rev,k]
    using hu.trans_lt (half_lt_self hε))

end Wiener.Evolution

namespace Wiener

/-- Bounded pointwise convergence on a finite measure gives the actual finite Lp limit. -/
theorem _root_.PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent) (f : ℕ → α → E)
    (hmeas : ∀ j, AEStronglyMeasurable (f j) μ) (C : ℝ) (_hC : 0≤C)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖≤C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) p.q μ) atTop (𝓝 0) := by
  have hmem (j : ℕ) : MemLp (f j) p.q μ := MemLp.of_bound (hmeas j) C (hbound j)
  have hpower (j : ℕ) : AEStronglyMeasurable (fun x => ‖f j x‖^p.val) μ :=
    (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable (hmeas j).norm
  have hibound : ∀ j, ∀ᵐ x ∂μ, ‖‖f j x‖^p.val‖≤C^p.val := by
    intro j
    filter_upwards [hbound j] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx p.pos.le
  have hipoint : ∀ᵐ x ∂μ, Tendsto (fun j => ‖f j x‖^p.val) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hlim] with x hx
    simpa only [norm_zero,Real.zero_rpow p.pos.ne'] using
      hx.norm.rpow_const (Or.inr p.pos.le)
  have hi := tendsto_integral_of_dominated_convergence (fun _ => C^p.val) hpower
    (integrable_const _) hibound hipoint
  simp only [integral_zero] at hi
  have hr := hi.rpow_const (Or.inr (inv_nonneg.mpr p.pos.le))
  simp only [Real.zero_rpow (inv_ne_zero p.pos.ne')] at hr
  have he (j : ℕ) : eLpNorm (f j) p.q μ =
      ENNReal.ofReal ((∫ x, ‖f j x‖^p.val ∂μ)^p.val⁻¹) := by
    simpa only [PParabolic.Exponent.q,ENNReal.toReal_ofReal p.pos.le,one_div] using
      (hmem j).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top
  simp_rw [he]
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hr
end Wiener

namespace Wiener.Replacement
open Wiener.Evolution

/-- Finite raw spatial Lp coefficients give a jointly measurable literal cell field. -/
private theorem memLp_raw_uniform_cell_field
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [SFinite μ] {r : ℝ≥0∞} {a b : ℝ} (hab : a<b)
    {N : ℕ} (hN : 0<N) (f : Fin N → α → E) (hf : ∀ k, MemLp (f k) r μ) :
    MemLp (fun y : α × PParabolic.FunctionSpaces.Evolution.Time a b => f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN y.2) y.1)
      r (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  classical
  have he : (fun y : α × PParabolic.FunctionSpaces.Evolution.Time a b => f (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN y.2) y.1) =
      fun y => ∑ k : Fin N, {z : α × PParabolic.FunctionSpaces.Evolution.Time a b | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN z.2=k}.indicator
        (fun z => f k z.1) y := by
    funext y
    simp only [Set.indicator_apply,Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN y.2)]
    · exact (if_pos rfl).symm
    · intro k _ hk
      exact if_neg (Ne.symm hk)
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [he]
  exact memLp_finsetSum _ (fun k _ => ((hf k).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).indicator
    (((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hab hN k).preimage measurable_snd).nullMeasurableSet))

/-- The literal source average-gradient steps converge strongly to the original lifting gradient. -/
private theorem tendsto_liftingAverageGradient_strong
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) {a b : ℝ} (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Tendsto (fun j => eLpNorm (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2-
      PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      atTop (𝓝 0) := by
  let μ := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let : IsFiniteMeasure μ := ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := by
    dsimp only [PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure]; infer_instance
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ F.toFun z).comp
    (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp continuousOn_const
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    (hBc.mono F.contains).norm
  have hBbound (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : ‖B (x.val,t.val)‖≤max C 0 :=
    (hC (mem_image_of_mem _ ⟨subset_closure x.property,t.property⟩)).trans (le_max_left _ _)
  have hgradient (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.Existence.Internal.Replacement.liftingGradient F x t=T (B (x.val,t.val)) := by
    have hpt : (x.val,t.val) ∈ F.neighborhood := F.contains ⟨subset_closure x.property,t.property⟩
    have hd := (F.smooth.differentiableOn (by norm_num)).differentiableAt (F.isOpen.mem_nhds hpt)
    have hs : HasFDerivAt (fun y : PParabolic.Space n => F.toFun (y,t.val)) (B (x.val,t.val)) x.val :=
      hd.hasFDerivAt.comp x.val (hasFDerivAt_prodMk_left x.val t.val)
    change T (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y,t.val)) x.val)=T (B (x.val,t.val))
    rw [hs.fderiv]
  have hclosed : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.ClosedTime a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 y.2) := by
    have hc : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.ClosedTime a b => B (y.1.val,y.2.val)) := by
      apply hBc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      intro y
      exact F.contains ⟨subset_closure y.1.property,y.2.property⟩
    simpa only [hgradient,Function.comp_def] using! T.continuous.comp hc
  let M := ‖T‖*max C 0
  have hM : 0≤M := mul_nonneg T.opNorm_nonneg (le_max_right _ _)
  have hbound (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : ‖PParabolic.Existence.Internal.Replacement.liftingGradient F x t‖≤M := by
    rw [hgradient]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBbound x t) T.opNorm_nonneg)
  have htime (x : D) : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    hclosed.comp (continuous_const.prodMk (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b))
  have htimeint (x : D) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Integrable.mono' (integrable_const M) (htime x).aestronglyMeasurable
      (Eventually.of_forall (fun t => hbound x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  have havg (N : ℕ) (hN : 0<N) (k : Fin N) (x : D) :
      PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) k := by
    let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
    let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
    have hc : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => B (x.val,t.val)) := by
      apply hBc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      intro t
      exact F.contains ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩
    have hi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => B (x.val,t.val)) ν :=
      Integrable.mono' (integrable_const (max C 0)) hc.aestronglyMeasurable
        (Eventually.of_forall (fun t => hBbound x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    have hd := (PParabolic.Existence.Internal.Replacement.hasFDerivAt_lifting_integral F ν x).const_smul (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹
    have hdf : fderiv ℝ (fun y : PParabolic.Space n => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (y,t.val)) k) x.val =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ • ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, B (x.val,t.val) ∂ν := hd.fderiv
    change T (fderiv ℝ (fun y : PParabolic.Space n => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (y,t.val)) k) x.val)=_
    rw [hdf,T.map_smul]
    change _=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ • ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ∂ν
    simp only [hgradient,PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val]
    rw [T.integral_comp_comm hi]
  let A := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
    (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
  let G := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)
  have hAmem (j : ℕ) : MemLp (A j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) :=
    memLp_raw_uniform_cell_field hab (Nat.succ_pos j)
      (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ)
      (fun k => PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab (Nat.succ_pos j) F k p.q)
  have hGc : Continuous G := hclosed.comp (continuous_fst.prodMk
    ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b).comp continuous_snd))
  obtain ⟨K,hK,hKbound⟩ := exists_uniform_liftingAverageGradient_bound hb hab F
  have hdiffmeas (j : ℕ) : AEStronglyMeasurable (fun y => A j y-G y)
      (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := (hAmem j).aestronglyMeasurable.sub hGc.aestronglyMeasurable
  have hdiffbound (j : ℕ) : ∀ᵐ y ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b, ‖A j y-G y‖≤K+M :=
    Eventually.of_forall (fun y => (norm_sub_le _ _).trans (add_le_add
      (hKbound (j+1) (Nat.succ_pos j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) y.2) y.1)
      (hbound y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))))
  have hlim : ∀ᵐ y ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b, Tendsto (fun j => A j y-G y) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro y
    have h := tendsto_uniformTimeAverageProfile_at_continuity hab
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (htimeint y.1) y.2 (htime y.1).continuousAt
    have he (j : ℕ) : A j y=PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.succ_pos j)
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) y.2 :=
      havg (j+1) (Nat.succ_pos j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) y.2) y.1
    simp_rw [he]
    simpa only [G,sub_self] using h.sub_const (G y)
  exact PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p (fun j y => A j y-G y)
    hdiffmeas (K+M) (add_nonneg hK hM) hdiffbound hlim
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

private def sourceIntervalAverage {a b : ℝ} (hab : a<b) {N : ℕ} (hN : 0<N)
    (g : ℝ → ℝ) : Fin (N+1) → ℝ :=
  Fin.cases (g a) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ *
    ∫ s in (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val..(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ).val, g s)

private theorem liftingAverage_eq_sourceIntervalAverage
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (hab : a<b) {N : ℕ} (hN : 0<N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (x : D) (i : Fin (N+1)) :
    PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F i x = sourceIntervalAverage hab hN
      (fun s => F.toFun (x.val,s)) i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · simp only [PParabolic.Existence.Internal.Replacement.liftingAverage, Fin.cases_succ, sourceIntervalAverage, Fin.cases_succ,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage]
    have hI := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hN k).le
      (fun s : ℝ => F.toFun (x.val,s))
    rw [hI, smul_eq_mul]

private theorem sourceIntervalDifference_eq_forwardMean
    {a b : ℝ} (hab : a<b) {N : ℕ} (hN : 0<N) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc a b)) (k l : Fin N) (hl : l.succ=k.castSucc) :
    (sourceIntervalAverage hab hN g k.succ -
      sourceIntervalAverage hab hN g k.castSucc) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N =
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ * ∫ s in
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.castSucc).val..(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.succ).val,
        (g (s+PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)-g s)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N := by
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
  let u := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.castSucc
  let m := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.succ
  let v := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ
  have hL : m.val-u.val=h := by
    simpa only [h,m,u] using PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab hN l
  have hR : v.val-m.val=h := by
    have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab hN k
    rw [← hl] at hh
    simpa only [h,m,v] using hh
  have hu : u.val+h=m.val := by linarith
  have hv : m.val+h=v.val := by linarith
  have hu0 : u.val≤m.val := by linarith [hL,PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN]
  have hm0 : m.val≤v.val := by linarith [hR,PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN]
  have hcontUM : ContinuousOn g (Icc u.val m.val) :=
    hg.mono (Icc_subset_Icc u.property.1 m.property.2)
  have hcontMV : ContinuousOn g (Icc m.val v.val) :=
    hg.mono (Icc_subset_Icc m.property.1 v.property.2)
  have hintUM : IntervalIntegrable g volume u.val m.val :=
    hcontUM.intervalIntegrable_of_Icc hu0
  have hintMV : IntervalIntegrable g volume m.val v.val :=
    hcontMV.intervalIntegrable_of_Icc hm0
  have hintShift : IntervalIntegrable (fun s => g (s+h)) volume u.val m.val := by
    have hh := hintMV.comp_add_right h
    have hu' : m.val-h=u.val := by linarith
    have hm' : v.val-h=m.val := by linarith
    simp only [hu',hm'] at hh
    exact hh
  have hshift : (∫ s in u.val..m.val, g (s+h)) = ∫ s in m.val..v.val, g s := by
    rw [intervalIntegral.integral_comp_add_right]
    simp only [hu,hv]
  have hcur : sourceIntervalAverage hab hN g k.succ = h⁻¹ * ∫ s in m.val..v.val, g s := by
    simp only [sourceIntervalAverage, Fin.cases_succ, h, m, v, hl]
  have hprev : sourceIntervalAverage hab hN g k.castSucc =
      h⁻¹ * ∫ s in u.val..m.val, g s := by
    rw [← hl]
    simp only [sourceIntervalAverage, Fin.cases_succ, h, u, m]
  rw [hcur,hprev,hshift.symm]
  rw [← mul_sub]
  rw [← intervalIntegral.integral_sub hintShift hintUM]
  rw [intervalIntegral.integral_div]
  field_simp
  ring


private theorem tendsto_sourceIntervalDifference_at_derivative
    {a b : ℝ} (hab : a<b) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (d : ℝ) (hd : HasDerivAt g d t.val) :
    Tendsto (fun j =>
      let hN : 0 < j+1 := Nat.succ_pos j
      let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t
      (sourceIntervalAverage hab hN g k.succ -
        sourceIntervalAverage hab hN g k.castSucc) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))
      atTop (𝓝 d) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hremEvent := hd.isLittleO.bound (show 0 < ε/8 by positivity)
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp hremEvent
  let η := min (δ/4) ((t.val-a)/2)
  have hη : 0<η := lt_min (by positivity) (by linarith only [t.property.1])
  have hsmall := (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ a b).eventually_lt_const hη
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hsmall
  refine ⟨J,fun j hj => ?_⟩
  let N := j+1
  have hN : 0<N := Nat.succ_pos j
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
  have hh : 0<h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN
  have hhδ : h<δ/4 := (hJ j hj).trans_le (min_le_left _ _)
  have hht : h<(t.val-a)/2 := (hJ j hj).trans_le (min_le_right _ _)
  have hcell := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab hN t
  have hk : k≠0 := by
    intro hkzero
    have hstep : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN (0 : Fin N).succ).val-a=h := by
      have hh' := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab hN (0 : Fin N)
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero, Fin.castSucc_zero, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val, h] using hh'
    have hidx : PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t=0 := by simpa only [k] using hkzero
    have hzero := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hab hN t 0).mp hidx
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero, Fin.castSucc_zero, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] at hzero
    have : t.val-a≤h := by rw [← hstep]; linarith [hzero.2]
    linarith
  let l : Fin N := ⟨k.val-1, by
    have hkval : k.val≠0 := by intro hz; apply hk; exact Fin.ext hz
    omega⟩
  have hl : l.succ=k.castSucc := by
    apply Fin.ext
    change l.val+1=k.val
    simp only [l]
    have hkval : k.val≠0 := by intro hz; apply hk; exact Fin.ext hz
    omega
  let u := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.castSucc
  let m := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN l.succ
  let v := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ
  have hL : m.val-u.val=h := by
    simpa only [h,m,u] using PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab hN l
  have hR : v.val-m.val=h := by
    have hh' := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab hN k
    rw [← hl] at hh'
    simpa only [h,m,v] using hh'
  have hcell' : m.val<t.val ∧ t.val≤v.val := by
    change (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc).val<t.val ∧
      t.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ).val at hcell
    rw [← hl] at hcell
    simpa only [m,v] using hcell
  have hu0 : u.val≤m.val := by linarith [hL,hh]
  have hrem (s : ℝ) (hs : s∈Icc u.val m.val) :
      |g s-g t.val-(s-t.val)*d|≤(ε/8)*|s-t.val| := by
    have hdist : |s-t.val|≤2*h := by
      rw [abs_le]
      constructor <;> linarith [hs.1,hs.2,hL,hR,hcell'.1,hcell'.2]
    have hnear : dist s t.val<δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hdist (by linarith [hhδ])
    have hh' := hδbound (y := s) hnear
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hh'
  have hremShift (s : ℝ) (hs : s∈Icc u.val m.val) :
      |g (s+h)-g t.val-((s+h)-t.val)*d|≤(ε/8)*|s+h-t.val| := by
    have hdist : |s+h-t.val|≤h := by
      rw [abs_le]
      constructor <;> linarith [hs.1,hs.2,hL,hR,hcell'.1,hcell'.2]
    have hnear : dist (s+h) t.val<δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hdist (by linarith [hhδ])
    have hh' := hδbound (y := s+h) hnear
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hh'
  let q : ℝ → ℝ := fun s => (g (s+h)-g s)/h
  have hqbound (s : ℝ) (hs : s∈Icc u.val m.val) : |q s-d|≤ε/2 := by
    have hiden : g (s+h)-g s-h*d =
        (g (s+h)-g t.val-((s+h)-t.val)*d)-
          (g s-g t.val-(s-t.val)*d) := by ring
    have hdist : |s+h-t.val|+|s-t.val|≤3*h := by
      have hfirst : |s+h-t.val|≤h := by
        rw [abs_le]
        constructor <;> linarith [hs.1,hs.2,hL,hR,hcell'.1,hcell'.2]
      have hsecond : |s-t.val|≤2*h := by
        rw [abs_le]
        constructor <;> linarith [hs.1,hs.2,hL,hR,hcell'.1,hcell'.2]
      linarith
    have hnum : |g (s+h)-g s-h*d|≤(ε/8)*(3*h) := by
      calc
        _ = |(g (s+h)-g t.val-((s+h)-t.val)*d)-
              (g s-g t.val-(s-t.val)*d)| := by rw [hiden]
        _ ≤ |g (s+h)-g t.val-((s+h)-t.val)*d|+
              |g s-g t.val-(s-t.val)*d| := abs_sub _ _
        _ ≤ (ε/8)*|s+h-t.val|+(ε/8)*|s-t.val| := add_le_add (hremShift s hs) (hrem s hs)
        _ ≤ (ε/8)*(3*h) := by nlinarith [hε.le, hdist]
    have hquot : q s-d=(g (s+h)-g s-h*d)/h := by
      dsimp [q]
      field_simp
    rw [hquot, abs_div, abs_of_pos hh]
    have hnum' : |g (s+h)-g s-h*d|≤(ε/2)*h := by nlinarith [hnum,hε]
    have hle := (div_le_iff₀ hh).2 hnum'
    nlinarith [hle,hε]
  have hmean := sourceIntervalDifference_eq_forwardMean hab hN g hg k l hl
  have hcontUM : ContinuousOn g (Icc u.val m.val) :=
    hg.mono (Icc_subset_Icc u.property.1 m.property.2)
  have hcontMV : ContinuousOn g (Icc m.val v.val) :=
    hg.mono (Icc_subset_Icc m.property.1 v.property.2)
  have hintUM : IntervalIntegrable g volume u.val m.val :=
    hcontUM.intervalIntegrable_of_Icc hu0
  have hintMV : IntervalIntegrable g volume m.val v.val :=
    hcontMV.intervalIntegrable_of_Icc (by linarith [hR,hh])
  have hintShift : IntervalIntegrable (fun s => g (s+h)) volume u.val m.val := by
    have ht := hintMV.comp_add_right h
    have hu' : m.val-h=u.val := by linarith [hL]
    have hm' : v.val-h=m.val := by linarith [hR]
    simp only [hu',hm'] at ht
    exact ht
  have hqInt : IntervalIntegrable q volume u.val m.val := by
    dsimp [q]
    exact IntervalIntegrable.div_const (IntervalIntegrable.sub hintShift hintUM) h
  have hnormInt : |∫ s in u.val..m.val, q s-d|≤(ε/2)*h := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => q s-d) (a := u.val) (b := m.val) (C := ε/2)
      (fun s hs => by
        have hs'' : s∈Ioc u.val m.val := by
          simpa only [uIoc_of_le hu0] using hs
        have hs' : s∈Icc u.val m.val := ⟨hs''.1.le,hs''.2⟩
        simpa only [Real.norm_eq_abs] using hqbound s hs')
    have habs : |m.val-u.val|=h := by
      calc
        |m.val-u.val|=|h| := by rw [hL]
        _ = h := abs_of_pos hh
    simpa only [Real.norm_eq_abs,habs] using hbound
  have hmeanSub' : h⁻¹ * (∫ s in u.val..m.val, q s) - d =
      h⁻¹ * ∫ s in u.val..m.val, (q s-d) := by
    rw [intervalIntegral.integral_sub hqInt intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul,hL]
    field_simp
  have hsmallMean : |h⁻¹ * (∫ s in u.val..m.val, q s) - d|≤ε/2 := by
    rw [hmeanSub', abs_mul, abs_of_nonneg (inv_nonneg.mpr hh.le)]
    calc
      h⁻¹ * |∫ s in u.val..m.val, (q s-d)| ≤ h⁻¹*((ε/2)*h) :=
        mul_le_mul_of_nonneg_left hnormInt (inv_nonneg.mpr hh.le)
      _ = ε/2 := by field_simp
  have hnearMean : |h⁻¹ * (∫ s in u.val..m.val, q s) - d|<ε :=
    hsmallMean.trans_lt (by linarith)
  have heq : (sourceIntervalAverage hab hN g k.succ -
      sourceIntervalAverage hab hN g k.castSucc)/h = h⁻¹ * (∫ s in u.val..m.val, q s) := by
    simpa only [h,q] using hmean
  have hgoal : |((sourceIntervalAverage hab hN g k.succ -
      sourceIntervalAverage hab hN g k.castSucc)/h)-d|<ε := by
    rw [heq]
    exact hnearMean
  have hgoal' : dist ((sourceIntervalAverage hab hN g k.succ -
      sourceIntervalAverage hab hN g k.castSucc)/h) d<ε := by
    simpa only [Real.dist_eq] using hgoal
  simpa only [N,h,k] using hgoal'

end Wiener.Replacement


namespace Wiener.Replacement
open Wiener.Evolution

/-- The actual source StrongFamily subsequence has pointwise convergent scalar
cell forcing quotients at every source point and every interior time. The
indices u,w,d,f,σ,U,z are the coupled outputs of
`exists_lifted_strong_weak_family`; the conclusion uses that same σ. -/
private theorem tendsto_liftedStrongWeakFamily_forcing_pointwise
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (_d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (_hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (_hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (_hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (_hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z)))
    (x : D) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    Tendsto (fun j =>
      (PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ x -
       PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).castSucc x) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1)) atTop
      (𝓝 (PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) := by
  let g : ℝ → ℝ := fun s => F.toFun (x.val,s)
  have hg : ContinuousOn g (Icc a b) := by
    apply F.smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    intro s hs
    exact F.contains ⟨subset_closure x.property,hs⟩
  have hpt : (x.val,t.val) ∈ F.neighborhood :=
    F.contains ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩
  have hwhole : DifferentiableAt ℝ F.toFun (x.val,t.val) :=
    (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds hpt)
  have hcurve : DifferentiableAt ℝ (fun s : ℝ => (x.val,s)) t.val := by fun_prop
  have hslice : DifferentiableAt ℝ g t.val := by
    exact hwhole.comp t.val hcurve
  have hderiv : HasDerivAt g (PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) t.val := by
    simpa only [g, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hslice.hasDerivAt
  have hbase := tendsto_sourceIntervalDifference_at_derivative hab g hg t
    (PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hderiv
  have hseq := hbase.comp hσ.tendsto_atTop
  apply hseq.congr'
  filter_upwards [] with j
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t
  have h₁ := liftingAverage_eq_sourceIntervalAverage hab
    (Nat.succ_pos (σ j)) F x k.succ
  have h₀ := liftingAverage_eq_sourceIntervalAverage hab
    (Nat.succ_pos (σ j)) F x k.castSucc
  change (sourceIntervalAverage hab (Nat.succ_pos (σ j)) g k.succ -
    sourceIntervalAverage hab (Nat.succ_pos (σ j)) g k.castSucc) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1) =
    (PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F k.succ x -
      PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1)
  rw [← h₁,← h₀]


/-- The scalar source forcing densities converge strongly on the exact lifted
space-time carrier along the same StrongFamily subsequence. The uniform bound
covers the first cell; bounded pointwise convergence therefore includes its
vanishing-measure contribution. -/
private theorem tendsto_liftedStrongWeakFamily_forcing_density_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (_d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (_hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (_hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (_hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (_hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) :
    Tendsto (fun j => eLpNorm (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b =>
      (PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2).succ y.1 -
       PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2).castSucc y.1) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1) - PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
      p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hMbound⟩ := exists_uniform_lifting_cell_forcing_bound hb hab F
  obtain ⟨C,hC⟩ := exists_uniform_lifting_time_lipschitz hb F
  let μ := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let ν := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
  let : IsFiniteMeasure μ := by
    constructor
    change PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho Set.univ < ⊤
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top
  let : IsFiniteMeasure ν := by
    dsimp [ν,PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure]
    infer_instance
  let cell (N : ℕ) (hN : 0<N) (k : Fin N) : D → ℝ := fun x =>
    (PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
  let A (j : ℕ) : D × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun y =>
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (cell (σ j+1) (Nat.succ_pos (σ j))) y.2 y.1
  let G (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) : ℝ := PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)
  have hcellMem (N : ℕ) (hN : 0<N) (k : Fin N) : MemLp (cell N hN k) p.q μ := by
    have hc : Continuous (cell N hN k) := by
      dsimp [cell]
      exact ((PParabolic.Existence.Internal.Replacement.continuous_liftingAverage hb hab hN F k.succ).sub
        (PParabolic.Existence.Internal.Replacement.continuous_liftingAverage hb hab hN F k.castSucc)).div_const (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)
    exact MemLp.of_bound hc.aestronglyMeasurable M
      (Eventually.of_forall (fun x => hMbound N hN k x))
  have hAmem (j : ℕ) : MemLp (A j) p.q ν := by
    let N := σ j+1
    have hN : 0<N := Nat.succ_pos (σ j)
    have hh := memLp_raw_uniform_cell_field hab hN (cell N hN)
      (fun k => hcellMem N hN k)
    simpa only [A,PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,N,ν,PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure,μ] using hh
  let B : PParabolic.Space n × ℝ → ℝ := fun y => fderiv ℝ F.toFun y ((0 : PParabolic.Space n), (1 : ℝ))
  have hBc : ContinuousOn B F.neighborhood := by
    exact (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_apply
      (continuousOn_const)
  have hBprod : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => B (y.1.val,y.2.val)) := by
    apply hBc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    intro y
    exact F.contains ⟨subset_closure y.1.property,⟨y.2.property.1.le,y.2.property.2.le⟩⟩
  have hderivEq (x : D) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = B (x.val,t.val) := by
    have hpt : (x.val,t.val) ∈ F.neighborhood :=
      F.contains ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩
    have hwhole : DifferentiableAt ℝ F.toFun (x.val,t.val) :=
      (F.smooth.differentiableOn (by norm_num)).differentiableAt
        (F.isOpen.mem_nhds hpt)
    have hcurve : HasDerivAt (fun s : ℝ => (x.val,s)) ((0 : PParabolic.Space n),(1 : ℝ)) t.val := by
      simpa using HasDerivAt.prodMk (hasDerivAt_const t.val x.val) (hasDerivAt_id t.val)
    have hcomp := hwhole.hasFDerivAt.comp_hasDerivAt_of_eq t.val hcurve rfl
    change HasDerivAt (fun s : ℝ => F.toFun (x.val,s))
      (fderiv ℝ F.toFun (x.val,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) t.val at hcomp
    simpa only [PParabolic.Existence.Internal.Replacement.liftingTimeDerivative,PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val,B] using hcomp.deriv
  have hGcont : Continuous G := by
    have hEq : G = fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => B (y.1.val,y.2.val) := by
      funext y
      exact hderivEq y.1 y.2
    rw [hEq]
    exact hBprod
  have hGbound (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) : ‖G y‖ ≤ (C : ℝ) := by
    change ‖deriv (fun s : ℝ => F.toFun (y.1.val,s)) y.2.val‖ ≤ (C : ℝ)
    have hIoo : Set.Ioo a b ∈ 𝓝 y.2.val := isOpen_Ioo.mem_nhds ⟨y.2.property.1,y.2.property.2⟩
    have hIcc : Set.Icc a b ∈ 𝓝 y.2.val :=
      Filter.mem_of_superset hIoo (fun _ ht => ⟨ht.1.le,ht.2.le⟩)
    exact norm_deriv_le_of_lipschitzOn hIcc (hC y.1)
  have hdiffmeas (j : ℕ) : AEStronglyMeasurable (fun y => A j y-G y) ν :=
    (hAmem j).aestronglyMeasurable.sub hGcont.aestronglyMeasurable
  have hdiffbound (j : ℕ) : ∀ᵐ y ∂ν, ‖A j y-G y‖≤M+C := by
    apply Eventually.of_forall
    intro y
    have hA : ‖A j y‖≤M := by
      dsimp [A,PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,cell]
      exact hMbound (σ j+1) (Nat.succ_pos (σ j))
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2) y.1
    exact (norm_sub_le _ _).trans (add_le_add hA (hGbound y))
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun j => A j y-G y) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro y
    have hp := tendsto_liftedStrongWeakFamily_forcing_pointwise hn p ho hb he hab F q
      u w _d f σ U z hσ _hchain _hforcing _hstrong _hshare _hweak y.1 y.2
    simpa only [A,PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile,cell,G,sub_self] using hp.sub_const (G y)
  exact PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p (fun j y => A j y-G y)
    hdiffmeas (M+C) (add_nonneg hM (by exact_mod_cast C.2)) hdiffbound hlim

/-- The exceptional first cell has vanishing scalar forcing defect in the exact
space-time eLp norm. This includes the half-average defect at the initial knot:
the support shrinks while the full density defect is uniformly controlled. -/
private theorem tendsto_liftedStrongWeakFamily_firstCell_forcing_defect
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (_d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (_hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (_hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (_hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (_hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) :
    Tendsto (fun j => eLpNorm
      ({y : D × PParabolic.FunctionSpaces.Evolution.Time a b | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2 = 0}.indicator
        (fun y =>
          (PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2).succ y.1 -
           PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2).castSucc y.1) /
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1) -
          PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)))
      p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0) := by
  have hwhole := tendsto_liftedStrongWeakFamily_forcing_density_strong hn p ho hb he
    hab F q u w _d f σ U z hσ _hchain _hforcing _hstrong _hshare _hweak
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwhole
    (fun _ => by simp) (fun j => ?_)
  exact eLpNorm_indicator_le (s := {y : D × PParabolic.FunctionSpaces.Evolution.Time a b |
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2 = 0})
    (f := fun y =>
      (PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2).succ y.1 -
       PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) y.2).castSucc y.1) /
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1) -
      PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
    (((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber
      hab (Nat.succ_pos (σ j)) 0).preimage measurable_snd).nullMeasurableSet)

/-- Literal average gradients converge strongly on the exact lifted product
carrier along the same σ and arrays supplied by the source StrongFamily. -/
private theorem tendsto_liftedStrongWeakFamily_gradient_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (_d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (_hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (_hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (_hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (_hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) :
    Tendsto (fun j => eLpNorm (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2 -
      PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      atTop (𝓝 0) := by
  have h := tendsto_liftingAverageGradient_strong ho hb p hab F
  exact h.comp hσ.tendsto_atTop

/-- Every source affine path has the original initial trace q. This records the
trace at the discrete level on the same family and subsequence data. -/
private theorem liftedStrongWeakFamily_affine_initial_trace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (_d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (_hσ : StrictMono σ)
    (hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (_hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (_hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (_hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) (j : ℕ) :
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j) (PParabolic.FunctionSpaces.Evolution.initialTime hab) = q := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_initial, (hchain j).1]

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- The literal forcing duals converge in the original Banach-valued time Lp
space, along the same subsequence and profiles returned by the source family. -/
private theorem exists_liftedStrongWeakFamily_forcing_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) :
    ∃ g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      Tendsto (fun j => eLpNorm (fun t =>
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) t - g t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x : D => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
        g t v = ∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := ⟨by
    change PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho univ < ⊤
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  obtain ⟨M,hM,hMbound⟩ := exists_uniform_lifting_cell_forcing_bound hb hab F
  obtain ⟨C,hC⟩ := exists_uniform_lifting_time_lipschitz hb F
  let B : PParabolic.Space n × ℝ → ℝ := fun y => fderiv ℝ F.toFun y ((0 : PParabolic.Space n),(1 : ℝ))
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_apply continuousOn_const
  have hderivEq (x : D) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = B (x.val,t.val) := by
    have hpt : (x.val,t.val) ∈ F.neighborhood :=
      F.contains ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩
    have hwhole : DifferentiableAt ℝ F.toFun (x.val,t.val) :=
      (F.smooth.differentiableOn (by norm_num)).differentiableAt (F.isOpen.mem_nhds hpt)
    have hcurve : HasDerivAt (fun s : ℝ => (x.val,s)) ((0 : PParabolic.Space n),(1 : ℝ)) t.val := by
      simpa using HasDerivAt.prodMk (hasDerivAt_const t.val x.val) (hasDerivAt_id t.val)
    have hcomp := hwhole.hasFDerivAt.comp_hasDerivAt_of_eq t.val hcurve rfl
    change HasDerivAt (fun s : ℝ => F.toFun (x.val,s))
      (fderiv ℝ F.toFun (x.val,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) t.val at hcomp
    simpa only [PParabolic.Existence.Internal.Replacement.liftingTimeDerivative,PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val,B] using hcomp.deriv
  have hDcont (t : PParabolic.FunctionSpaces.Evolution.Time a b) : Continuous (fun x : D =>
      PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    have hc : Continuous (fun x : D => B (x.val,t.val)) := by
      apply hBc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      intro x
      exact F.contains ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩
    exact hc.congr (fun x => (hderivEq x t).symm)
  have hDbound (x : D) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ (C : ℝ) := by
    have hIoo : Ioo a b ∈ 𝓝 t.val := isOpen_Ioo.mem_nhds t.property
    have hIcc : Icc a b ∈ 𝓝 t.val :=
      Filter.mem_of_superset hIoo (fun _ ht => ⟨ht.1.le,ht.2.le⟩)
    exact norm_deriv_le_of_lipschitzOn hIcc (hC x)
  have hDmem (t : PParabolic.FunctionSpaces.Evolution.Time a b) : MemLp (fun x : D =>
      PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 2 ν :=
    MemLp.of_bound (hDcont t).aestronglyMeasurable C
      (Eventually.of_forall (fun x => hDbound x t))
  choose H hH using (fun t => PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho (hDmem t))
  choose A hA using (fun (j : ℕ) (k : Fin (j+1)) =>
    PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
      (PParabolic.Existence.Internal.Replacement.memLp_lifting_cell_forcing ho hb hab (Nat.succ_pos j) F k))
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) he
  have hdual (j : ℕ) (k : Fin (j+1)) : f j k = J (A j k) := by
    ext v
    rw [hforcing,PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply,L2.inner_def,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    apply integral_congr_ae
    filter_upwards [hA j k] with x hx
    simp only [RCLike.inner_apply,conj_trivial,hx]
    exact mul_comm _ _
  let S : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hS : 0 ≤ S := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hAnorm (j : ℕ) (k : Fin (j+1)) : ‖A j k‖ ≤ S*M := by
    apply Lp.norm_le_of_ae_bound hM
    apply (ae_restrict_iff_subtype ho.measurableSet).mpr
    filter_upwards [hA j k] with x hx
    rw [hx]
    exact hMbound (j+1) (Nat.succ_pos j) k x
  have hHnorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖H t‖ ≤ S*C := by
    apply Lp.norm_le_of_ae_bound (show 0 ≤ (C : ℝ) from C.2)
    apply (ae_restrict_iff_subtype ho.measurableSet).mpr
    filter_upwards [hH t] with x hx
    rw [hx]
    exact hDbound x t
  let two : PParabolic.Exponent := ⟨2,by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two,PParabolic.Exponent.q]
  have hHlim (t : PParabolic.FunctionSpaces.Evolution.Time a b) : Tendsto (fun j =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (A (σ j)) t) atTop (𝓝 (H t)) := by
    let K (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t
    let R (j : ℕ) : PParabolic.Space n → ℝ := fun x => A (σ j) (K j) x - H t x
    have hmeas (j : ℕ) : AEStronglyMeasurable (R j) μ :=
      (Lp.memLp (A (σ j) (K j))).aestronglyMeasurable.sub (Lp.memLp (H t)).aestronglyMeasurable
    have hbound (j : ℕ) : ∀ᵐ x ∂μ, ‖R j x‖ ≤ M+C := by
      apply (ae_restrict_iff_subtype ho.measurableSet).mpr
      filter_upwards [hA (σ j) (K j),hH t] with x hx hxt
      change ‖A (σ j) (K j) x.val-H t x.val‖ ≤ _
      rw [hx,hxt]
      exact (norm_sub_le _ _).trans
        (add_le_add (hMbound (σ j+1) (Nat.succ_pos (σ j)) (K j) x) (hDbound x t))
    have hpoint : ∀ᵐ x ∂μ, Tendsto (fun j => R j x) atTop (𝓝 0) := by
      apply (ae_restrict_iff_subtype ho.measurableSet).mpr
      filter_upwards [ae_all_iff.2 (fun j => hA (σ j) (K j)),hH t] with x hx hxt
      have hp := tendsto_liftedStrongWeakFamily_forcing_pointwise hn p ho hb he hab F q
        u w d f σ U z hσ hchain hforcing hstrong hshare hweak x t
      have heq (j : ℕ) : R j x.val =
          (PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F (K j).succ x -
           PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos (σ j)) F (K j).castSucc x) /
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1)-PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
        dsimp only [R]
        rw [hx j,hxt]
      simp_rw [heq]
      simpa only [K,sub_self] using hp.sub_const (PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hs := PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero two R hmeas (M+C)
      (add_nonneg hM C.2) hbound hpoint
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (H t)).mpr
    rw [htwo] at hs
    exact hs
  let g₀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := J (H t)
  have hfprof (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j) t =
        J (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (A j) t) := by
    exact hdual j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) t)
  have hgpoint (t : PParabolic.FunctionSpaces.Evolution.Time a b) : Tendsto (fun j =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) t) atTop (𝓝 (g₀ t)) := by
    simp_rw [hfprof]
    exact (J.continuous.tendsto (H t)).comp (hHlim t)
  have hgmeas : AEStronglyMeasurable g₀ (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) p.dual.q).aestronglyMeasurable)
      (Eventually.of_forall hgpoint)
  have hgnorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖g₀ t‖ ≤ ‖J‖*(S*C) :=
    (J.le_opNorm (H t)).trans (mul_le_mul_of_nonneg_left (hHnorm t) J.opNorm_nonneg)
  have hfnorm (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j) t‖ ≤ ‖J‖*(S*M) := by
    rw [hfprof]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hAnorm j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) t)) J.opNorm_nonneg)
  have hgm : MemLp g₀ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.of_bound hgmeas
    (‖J‖*(S*C)) (Eventually.of_forall hgnorm)
  let g := hgm.toLp g₀
  have hdiff := PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p.dual
    (fun j t => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) t-g₀ t)
    (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) p.dual.q).aestronglyMeasurable.sub hgmeas)
    (‖J‖*(S*M)+‖J‖*(S*C))
    (add_nonneg (mul_nonneg J.opNorm_nonneg (mul_nonneg hS hM))
      (mul_nonneg J.opNorm_nonneg (mul_nonneg hS C.2)))
    (fun j => Eventually.of_forall (fun t => (norm_sub_le _ _).trans
      (add_le_add (hfnorm (σ j) t) (hgnorm t))))
    (Eventually.of_forall (fun t => by simpa only [sub_self] using (hgpoint t).sub_const (g₀ t)))
  refine ⟨g,?_,?_⟩
  · apply hdiff.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [hgm.coeFn_toLp] with t ht
    rw [show g t = g₀ t from ht]
  · filter_upwards [hgm.coeFn_toLp] with t ht
    intro v
    have hi := (PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff ho _).mp
      ((Lp.memLp (H t)).integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))))
    have hEq : (fun x : D => H t x.val * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) =ᵐ[ν]
        (fun x => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) :=
      (hH t).mul EventuallyEq.rfl
    refine ⟨hi.congr hEq,?_⟩
    rw [show g t = g₀ t from ht]
    change J (H t) v = _
    rw [PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply,L2.inner_def,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    apply integral_congr_ae
    filter_upwards [hH t] with x hx
    simp only [RCLike.inner_apply,conj_trivial,hx]
    exact mul_comm _ _

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution Wiener.Replacement.Compactness

/-- The source spatial subtype product preserves precisely the original cylinder measure. -/
private theorem liftingSpaceTime_measurePreserving
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) :
    MeasurePreserving (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => (y.1.val,y.2))
      (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  have hsub : MeasurePreserving (Subtype.val : D → PParabolic.Space n)
      (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe ho.measurableSet volume⟩
  exact hsub.prod (MeasurePreserving.id (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))

/-- A physical gradient isometry on the exact source subtype product, with
literal sections and step representatives. -/
private theorem exists_liftedSpaceTime_gradient_map
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) :
    ∃ T : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →ₗᵢ[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      (∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x : D => T v (x,t)) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => (v t).gradientLp x.val)) ∧
      (∀ (hab : a < b) (N : ℕ) (hN : 0 < N) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        T ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN w p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN w)) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b]
          fun y => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN w y.2).gradientLp y.1.val) := by
  classical
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  have hmp := liftingSpaceTime_measurePreserving ho hb a b
  let R : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => (y.1.val,y.2)) hmp
  obtain ⟨G,hGsec,hGstep⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_gradient_map
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := a) (T := b)
  refine ⟨R.comp G,?_,?_⟩
  · intro v
    have hR := Lp.coeFn_compMeasurePreserving (G v) hmp
    have ht := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        (ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)).quasiMeasurePreserving.ae hR)
    filter_upwards [hGsec v,ht] with t hgt hrt
    have hx : ∀ᵐ x : D ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho,
        G v (x.val,t) = (v t).gradientLp x.val :=
      (ae_restrict_iff_subtype ho.measurableSet).mp hgt
    filter_upwards [hrt,hx] with x hr hg
    exact hr.trans hg
  · intro hab N hN w
    change R (G (PParabolic.Existence.Internal.Replacement.Compactness.stepV hab hN w)) =ᵐ[_] _
    rw [hGstep]
    have hR := Lp.coeFn_compMeasurePreserving (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hab hN w) hmp
    have hraw := hmp.quasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hab hN w).coeFn_toLp
    filter_upwards [hR,hraw] with y hr hg
    exact hr.trans hg

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Smoothness on the original closed cylinder gives genuine Lp membership of
its literal spatial gradient on the exact subtype product measure. -/
private theorem memLp_liftingGradient_product
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
      p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := by
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := by
    dsimp only [PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure]
    infer_instance
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ F.toFun z).comp
    (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp continuousOn_const
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    (hBc.mono F.contains).norm
  have hBbound (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : ‖B (x.val,t.val)‖≤max C 0 :=
    (hC (mem_image_of_mem _ ⟨subset_closure x.property,t.property⟩)).trans (le_max_left _ _)
  have hgradient (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.Existence.Internal.Replacement.liftingGradient F x t=T (B (x.val,t.val)) := by
    have hpt : (x.val,t.val) ∈ F.neighborhood := F.contains ⟨subset_closure x.property,t.property⟩
    have hd := (F.smooth.differentiableOn (by norm_num)).differentiableAt (F.isOpen.mem_nhds hpt)
    have hs : HasFDerivAt (fun y : PParabolic.Space n => F.toFun (y,t.val)) (B (x.val,t.val)) x.val :=
      hd.hasFDerivAt.comp x.val (hasFDerivAt_prodMk_left x.val t.val)
    change T (fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y,t.val)) x.val)=T (B (x.val,t.val))
    rw [hs.fderiv]
  have hclosed : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.ClosedTime a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 y.2) := by
    have hc : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.ClosedTime a b => B (y.1.val,y.2.val)) := by
      apply hBc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      intro y
      exact F.contains ⟨subset_closure y.1.property,y.2.property⟩
    simpa only [hgradient,Function.comp_def] using! T.continuous.comp hc
  let M := ‖T‖*max C 0
  have hM : 0≤M := mul_nonneg T.opNorm_nonneg (le_max_right _ _)
  have hbound (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : ‖PParabolic.Existence.Internal.Replacement.liftingGradient F x t‖≤M := by
    rw [hgradient]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBbound x t) T.opNorm_nonneg)
  have hc : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) :=
    hclosed.comp (continuous_fst.prodMk ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b).comp continuous_snd))
  exact MemLp.of_bound hc.aestronglyMeasurable M
    (Eventually.of_forall (fun y => hbound y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)))

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution Wiener.Replacement.Compactness

/-- One refinement of the source StrongFamily has weak full gradients and full
physical flux on the exact source carrier, retaining its strong Banach forcing
limit and the same original H and V profiles. -/
private theorem exists_liftedStrongWeakFamily_full_flux_refinement
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (B : ℝ) (_hB : 0 < B)
    (hbudget : ∀ j, (∀ k, ‖u j k‖^2 ≤ B) ∧
      (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val) ≤ B ∧
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖d j k‖^p.conjugate) ≤ B)
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) :
    ∃ (τ : ℕ → ℕ) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
    StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j)
    let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
    let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
      (Vbar j y.2).gradientLp y.1.val + Abar j y
    (∀ j, MemLp (Abar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x : D => (z t).gradientLp x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
      (fun x => G (x,t))) ∧
    (∃ hP : ∀ j, MemLp (Pbar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∃ S : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
        S =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b]
          (fun y => G y + PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∧
        ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
          Tendsto (fun j => L ((hP (σ (τ j))).toLp (Pbar (σ (τ j))))) atTop (𝓝 (L S))) ∧
    (∃ hflux : ∀ j, MemLp (fun y => PParabolic.Equation.pFlux p (Pbar j y))
        p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
        Tendsto (fun j => L ((hflux (σ (τ j))).toLp
          (fun y => PParabolic.Equation.pFlux p (Pbar (σ (τ j)) y)))) atTop (𝓝 (L Xi))) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (f (σ (τ j))) t-g t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      g t v = ∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    Tendsto (fun j => eLpNorm (fun y =>
      Abar (σ (τ j)) y-PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
      p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (fun k => u (σ (τ j)) k.succ) t-U t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ (τ j)))
        (w (σ (τ j))) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (w (σ (τ j))))))
        atTop (𝓝 (L z))) := by
  classical
  let μ := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  let : IsFiniteMeasure μ := by dsimp only [μ,PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure]; infer_instance
  let : IsSeparable μ := inferInstance
  let V := fun j => PParabolic.Existence.Internal.Replacement.Compactness.stepV hab (Nat.succ_pos j) (w j)
  let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
    (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
  let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val+Abar j y
  have hAmem (j : ℕ) : MemLp (Abar j) p.q μ :=
    memLp_raw_uniform_cell_field hab (Nat.succ_pos j)
      (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ)
      (fun k => PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab (Nat.succ_pos j) F k p.q)
  let Ac := fun j => (hAmem j).toLp (Abar j)
  let a₀ := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)
  have ha₀ : MemLp a₀ p.q μ := memLp_liftingGradient_product ho hb p F
  let A₀ := ha₀.toLp a₀
  obtain ⟨T,hTsec,hTstep⟩ := exists_liftedSpaceTime_gradient_map hn p ho hb a b
  let G := T z
  let P := fun j => T (V j)+Ac j
  have hPae (j : ℕ) : P j =ᵐ[μ] Pbar j := by
    filter_upwards [Lp.coeFn_add (T (V j)) (Ac j),
      hTstep hab (j+1) (Nat.succ_pos j) (w j),(hAmem j).coeFn_toLp] with y hp hg ha
    exact hp.trans (congrArg₂ (·+·) hg ha)
  have hP (j : ℕ) : MemLp (Pbar j) p.q μ := (Lp.memLp (P j)).ae_eq (hPae j)
  have hPclass (j : ℕ) : (hP j).toLp (Pbar j) = P j :=
    Lp.ext ((hP j).coeFn_toLp.trans (hPae j).symm)
  have hflux (j : ℕ) : MemLp (fun y => PParabolic.Equation.pFlux p (Pbar j y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p (hP j)
  have hfluxclass (j : ℕ) : (hflux j).toLp (fun y => PParabolic.Equation.pFlux p (Pbar j y)) = PParabolic.Equation.Internal.pFluxLp p (P j) := by
    apply Lp.ext
    filter_upwards [(hflux j).coeFn_toLp,PParabolic.Equation.Internal.coeFn_pFluxLp p (P j),hPae j] with y h1 h2 h3
    exact h1.trans ((congrArg (PParabolic.Equation.pFlux p) h3).symm.trans h2.symm)
  have hVint (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) t‖^p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ B := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    have hj0 : 0 ≤ ∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    linarith only [(hbudget j).2.1,hj0]
  have hVnorm (j : ℕ) : ‖V j‖ ≤ B^p.val⁻¹ :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound a b _
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (w j) p.q) B (hVint j)
  obtain ⟨K,hK,hKbound⟩ := exists_uniform_liftingAverageGradient_bound hb hab F
  let R := (measureUnivNNReal μ : ℝ)^p.q.toReal⁻¹*K
  have hAnorm (j : ℕ) : ‖Ac j‖ ≤ R := by
    apply Lp.norm_le_of_ae_bound hK
    filter_upwards [(hAmem j).coeFn_toLp] with y hy
    rw [hy]
    exact hKbound (j+1) (Nat.succ_pos j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) y.2) y.1
  have hPnorm (j : ℕ) : ‖P j‖ ≤ B^p.val⁻¹+R := by
    calc
      _ ≤ ‖T (V j)‖+‖Ac j‖ := norm_add_le _ _
      _ ≤ B^p.val⁻¹+R := by rw [T.norm_map]; exact add_le_add (hVnorm j) (hAnorm j)
  have hFluxNorm (j : ℕ) : ‖PParabolic.Equation.Internal.pFluxLp p (P j)‖ ≤ (B^p.val⁻¹+R)^(p.val-1) := by
    rw [show ‖PParabolic.Equation.Internal.pFluxLp p (P j)‖ = ‖P j‖^(p.val-1) from PParabolic.Existence.Internal.norm_pFlux_toLp p (P j)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hPnorm j) (sub_pos.mpr p.one_lt).le
  obtain ⟨Xi,τ,hτ,hXi⟩ := PParabolic.FunctionSpaces.Internal.FiniteTargetLp.exists_weak_subsequence p.dual
    (fun j => PParabolic.Equation.Internal.pFluxLp p (P (σ j)))
    ⟨(B^p.val⁻¹+R)^(p.val-1),fun j => hFluxNorm (σ j)⟩
  have hAraw := tendsto_liftedStrongWeakFamily_gradient_strong hn p ho hb he hab F q
    u w d f σ U z hσ hchain hforcing hstrong hshare hweak
  have hAlim : Tendsto (fun j => Ac (σ j)) atTop (𝓝 A₀) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => Abar (σ j))
      (fun j => hAmem (σ j)) a₀ ha₀).mpr hAraw
  let S := G+A₀
  have hPlim (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ)) :
      Tendsto (fun j => L (P (σ j))) atTop (𝓝 (L S)) := by
    have hw := hweak (L.comp T.toContinuousLinearMap)
    change Tendsto (fun j => L (T (V (σ j)))) atTop (𝓝 (L G)) at hw
    have ha := (L.continuous.tendsto A₀).comp hAlim
    change Tendsto (fun j => L (Ac (σ j))) atTop (𝓝 (L A₀)) at ha
    simpa only [P,S,map_add] using hw.add ha
  obtain ⟨g,hgstrong,hgrep⟩ := exists_liftedStrongWeakFamily_forcing_strong hn p ho hb he hab F q
    u w d f σ U z hσ hchain hforcing hstrong hshare hweak
  refine ⟨τ,G,Xi,g,hτ,hσ.comp hτ,hAmem,?_,?_,?_,hgstrong.comp hτ.tendsto_atTop,
    hgrep,hAraw.comp hτ.tendsto_atTop,hstrong.comp hτ.tendsto_atTop,?_⟩
  · filter_upwards [hTsec z] with t ht
    exact ht.symm
  · refine ⟨hP,S,?_,fun L => ?_⟩
    · filter_upwards [Lp.coeFn_add G A₀,ha₀.coeFn_toLp] with y hs ha
      exact hs.trans (congrArg (G y+·) ha)
    · exact ((hPlim L).comp hτ.tendsto_atTop).congr'
        (Eventually.of_forall (fun j => (congrArg L (hPclass (σ (τ j)))).symm))
  · refine ⟨hflux,fun L => ?_⟩
    exact (hXi L).congr'
      (Eventually.of_forall (fun j => (congrArg L (hfluxclass (σ (τ j)))).symm))
  · intro L
    exact (hweak L).comp hτ.tendsto_atTop

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Assuming the derivative statement `hweak`, initial convergence `hinitial`,
strong convergence `hstrong`, and dual convergence `hdual`, the lifted affine
paths have initial trace `q₀`, with arbitrary mesh counts. -/
private theorem initial_trace_of_lifted_affine_limits
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (u : (j : ℕ) → Fin (N j+1) → PParabolic.FunctionSpaces.ValueLp D) (q₀ : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hinitial : Tendsto (fun j => u j 0) atTop (𝓝 q₀))
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (u j)) t-U.interior t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb hp hbt (hN j) (u j)
        p.dual.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hN j) (u j))))
          atTop (𝓝 (L (hd.toLp d)))) :
    U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = q₀ := by
  have hclosed : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (u j)))
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hstrong.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (u j)),
      PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p U] with t hu hU
    exact congrArg₂ (·-·) hu.symm hU.symm
  change ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
    Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hN j) (u j)))
    atTop (𝓝 (L (hd.toLp d))) at hdual
  apply PParabolic.FunctionSpaces.DirichletSpace.hToDual_injective (hn := hn) (ho := ho) (hb := hb) hp
  apply ContinuousLinearMap.ext
  intro v
  let φ := PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest b T
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := PParabolic.FunctionSpaces.Internal.Evolution.contDiff_initialTraceTest b T
  let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)
  let A : PParabolic.FunctionSpaces.Evolution.HPath D b T → ℝ := fun W =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior W t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let B : (PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) → ℝ := fun e =>
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hA (W : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional p L (deriv φ) (hφ.continuous_deriv (by simp))
        (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W) = A W := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W] with t ht
    rw [ht]
    rfl
  have hB (j : ℕ) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional p.dual (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hN j) (u j)) =
      B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hN j) (u j)) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp_coeFn hp hbt (hN j) (u j)]
      with t ht
    rw [ht]
    rfl
  have hAU : Tendsto (fun j => A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (u j)))
      atTop (𝓝 (A U)) := by
    rw [← hA U]
    exact (((PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p L (deriv φ)
      (hφ.continuous_deriv (by simp))).continuous.tendsto (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p U)).comp
        hclosed).congr (fun j => hA _)
  have hBU := hdual (PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional (b := b) (T := T) p.dual
    (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous)
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeLpTestFunctional_toLp] at hBU
  simp only [hB] at hBU
  have hq := (L.continuous.tendsto q₀).comp hinitial
  have hfinite (j : ℕ) :
      A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (u j)) +
        B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (hN j) (u j)) =
      -L (u j 0) := by
    have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_affinePath_mul_deriv_boundary hn p ho hb hp hbt
      (hN j) (u j) v φ hφ
    simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hbt, mul_zero,
      mul_one, zero_sub] at he
    change A (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (u j)) =
      -L (u j 0) - B (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt
        (hN j) (u j)) at he
    linarith only [he]
  have hsum : A U + B d = -L q₀ := tendsto_nhds_unique (hAU.add hBU)
    (hq.neg.congr (fun j => (hfinite j).symm))
  have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_inner_HPath_mul_deriv_boundary hp hbt U
    (hd.integrable p.dual.q_one_lt.le) hweak v hφ
  simp only [φ, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_terminal, PParabolic.FunctionSpaces.Internal.Evolution.initialTraceTest_initial hbt, mul_zero,
    mul_one, zero_sub] at he
  change A U = -L (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) - B d at he
  change L (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = L q₀
  linarith only [hsum, he]

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution Wiener.Replacement.Compactness

/-- The actual affine derivatives and strong step limit produce a continuous
energy path, its original initial trace, and a common measurable good-time set.
Every index is a refinement of the supplied source StrongFamily subsequence. -/
private theorem exists_liftedStrongWeakFamily_energy_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hσ : StrictMono σ)
    (hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (haction : ∀ j k v, d j k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹ *
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)))
    (B : ℝ) (_hB : 0 < B)
    (hbudget : ∀ j, (∀ k, ‖u j k‖^2 ≤ B) ∧
      (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val) ≤ B ∧
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖d j k‖^p.conjugate) ≤ B)
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t - U t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = U t)
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)))))
        atTop (𝓝 (L z))) :
    ∃ (τ : ℕ → ℕ) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
      (e : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (E : Set (PParabolic.FunctionSpaces.Evolution.Time a b)),
    StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = W.interior t) ∧
    W (PParabolic.FunctionSpaces.Evolution.initialTime hab)=q ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he W (fun t => e t) ∧
    Integrable (fun t => e t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (1/2 : ℝ)*‖W t‖^2-(1/2 : ℝ)*‖W s‖^2 =
        ∫ r, e r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (fun k => u (σ (τ j)) k.succ) t-W.interior t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos (σ (τ j))) (u (σ (τ j)))) t-W.interior t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ (τ j)))
        (d (σ (τ j))) p.dual.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (d (σ (τ j))))))
        atTop (𝓝 (L e))) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ (τ j)))
        (w (σ (τ j))) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (w (σ (τ j))))))
        atTop (𝓝 (L z))) ∧
    MeasurableSet E ∧ PParabolic.FunctionSpaces.Evolution.timeMeasure a b Eᶜ = 0 ∧
    ∀ t ∈ E, Tendsto (fun j =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ (τ j))) (fun k => u (σ (τ j)) k.succ) t)
        atTop (𝓝 (W.interior t)) := by
  classical
  let Hbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ)
  let Hhat : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D a b := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j)
  let dbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j)
  have hBar (j : ℕ) : MemLp (Hbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ) p.q
  have hHat (j : ℕ) : MemLp (Hhat j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.FunctionSpaces.Evolution.HPath.memLp_interior (Hhat j) p.q
  have hD (j : ℕ) : MemLp (dbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (d j) p.dual.q
  let bar := fun j => (hBar j).toLp (Hbar j)
  let hat := fun j => (hHat j).toLp (Hhat j).interior
  have hbarlim : Tendsto (fun j => bar (σ j)) atTop (𝓝 U) := by
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => Hbar (σ j))
      (fun j => hBar (σ j)) (fun t => U t) (Lp.memLp U)).mpr hstrong
    simpa only [Lp.toLp_coeFn] using hl
  have hJ (j : ℕ) : (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2) ≤ B := by
    have hv0 : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val) :=
      mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos j)).le
        (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _))
    linarith only [(hbudget j).2.1,hv0]
  have hgap := PParabolic.Existence.Internal.Evolution.tendsto_eLpNorm_affineProfile_sub_step_zero hab u B B
    (fun j => (hbudget j).1) hJ p.val p.one_lt.le
  have hgapDist : Tendsto (fun j => dist (bar j) (hat j)) atTop (𝓝 0) := by
    have hfin (j : ℕ) := (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hab (Nat.succ_pos j) (u j) p.q).eLpNorm_ne_top
    have hr := (ENNReal.tendsto_toReal_zero_iff hfin).mpr hgap
    convert hr using 1
    funext j
    rw [dist_comm,dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp]
    rfl
  have hhatlim : Tendsto (fun j => hat (σ j)) atTop (𝓝 U) :=
    hbarlim.congr_dist (hgapDist.comp hσ.tendsto_atTop)
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖U t‖ ≤ Real.sqrt B :=
    PParabolic.FunctionSpaces.Internal.Evolution.ae_norm_le_of_tendsto_timeLp p (fun j => Hbar (σ j))
      (fun j => (hBar (σ j)).aestronglyMeasurable)
      (fun j t => Real.le_sqrt_of_sq_le ((hbudget (σ j)).1
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ)) U hbarlim
  have hDint (j : ℕ) : (∫ t, ‖dbar j t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ B := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact (hbudget j).2.2
  obtain ⟨e,ρ,hρ,heweak⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_stepDual_weak_subsequence hab
    (fun j => σ j+1) (fun j => Nat.succ_pos (σ j)) (fun j => d (σ j)) B
    (fun j => hDint (σ j))
  have hslopes (j : ℕ) : d j=PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j) := by
    funext k
    ext v
    rw [haction,PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply]
  have hdraw (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb he hab (Nat.succ_pos j) (u j)=dbar j := by
    dsimp only [PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative,dbar]
    rw [← hslopes j]
  have hfinite (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he (Hhat j) (dbar j) := by
    rw [← hdraw j]
    exact PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb he hab (Nat.succ_pos j) (u j)
  obtain ⟨_hH,W,⟨hWshare,hpair,hWderiv,henergy⟩,_hWuniq⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_energy_path_of_strong_weak_limits he hab
      (fun j => Hhat (σ (ρ j))) (fun j => dbar (σ (ρ j)))
      (fun j => hHat (σ (ρ j))) (fun j => hD (σ (ρ j))) U e z
      (hhatlim.comp hρ.tendsto_atTop) heweak (fun j => hfinite (σ (ρ j))) hshare
      (Real.sqrt B) hbound
  have hshareEq : (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U t) := hshare
  have hUW : (fun t => U t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] W.interior := hshareEq.symm.trans hWshare
  have hstepW : Tendsto (fun j => eLpNorm (fun t => Hbar (σ (ρ j)) t-W.interior t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := by
    apply (hstrong.comp hρ.tendsto_atTop).congr'
    filter_upwards [] with j
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hUW)
  have hhatW : Tendsto (fun j => eLpNorm (fun t => (Hhat (σ (ρ j))).interior t-W.interior t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := by
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ U).mp (hhatlim.comp hρ.tendsto_atTop)
    apply hl.congr'
    filter_upwards [] with j
    exact eLpNorm_congr_ae ((hHat (σ (ρ j))).coeFn_toLp.sub hUW)
  have hcanonical (j : ℕ) :
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb he hab (Nat.succ_pos j) (u j) p.dual.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb he hab (Nat.succ_pos j) (u j)) =
          (hD j).toLp (dbar j) := by
    apply Lp.ext
    filter_upwards [(PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb he hab (Nat.succ_pos j)
      (u j) p.dual.q).coeFn_toLp,(hD j).coeFn_toLp] with t ha hd
    rw [ha,hd,hdraw j]
  have hinitseq : Tendsto (fun j => u (σ (ρ j)) 0) atTop (𝓝 q) :=
    tendsto_const_nhds.congr (fun j => (hchain (σ (ρ j))).1.symm)
  have hinit : W (PParabolic.FunctionSpaces.Evolution.initialTime hab)=q := by
    refine initial_trace_of_lifted_affine_limits he hab
      (fun j => σ (ρ j)+1) (fun j => Nat.succ_pos (σ (ρ j))) (fun j => u (σ (ρ j))) q W
      (Lp.memLp e) hWderiv hinitseq hhatW ?_
    intro L
    rw [Lp.toLp_coeFn]
    exact (heweak L).congr' (Eventually.of_forall
      (fun j => (congrArg L (hcanonical (σ (ρ j)))).symm))
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (show p.q ≠ 0 from (ENNReal.ofReal_pos.mpr p.pos).ne') ENNReal.ofReal_ne_top
    hstepW
  obtain ⟨η,hη,hηpoint⟩ := hmeasure.exists_seq_tendsto_ae
  obtain ⟨N,hNsub,hNmeas,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hηpoint)
  refine ⟨ρ ∘ η,W,e,Nᶜ,hρ.comp hη,hσ.comp (hρ.comp hη),hWshare,hinit,hWderiv,hpair,henergy,
    hstepW.comp hη.tendsto_atTop,hhatW.comp hη.tendsto_atTop,?_,?_,hNmeas.compl,?_,?_⟩
  · intro L
    exact (heweak L).comp hη.tendsto_atTop
  · intro L
    exact (hweak L).comp (hρ.comp hη).tendsto_atTop
  · simpa only [compl_compl] using hNzero
  · intro t ht
    by_contra hn
    exact ht (hNsub hn)

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution

/-- Restriction to the full source subtype product is an isometric carrier
identification; extension outside that domain changes no spatial mass. -/
private theorem exists_liftingSpaceTimeLp_equiv
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (p : PParabolic.Exponent) (a b : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ R : Lp E p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ≃ₗᵢ[ℝ]
        Lp E p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∀ f, R f =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b]
        fun y => f (y.1.val,y.2) := by
  classical
  let j : D × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b := fun y => (y.1.val,y.2)
  have hmp := liftingSpaceTime_measurePreserving ho hb a b
  have hem : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe ho.measurableSet).prodMap MeasurableEmbedding.id
  let R : Lp E p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) →ₗᵢ[ℝ]
      Lp E p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := Lp.compMeasurePreservingₗᵢ ℝ j hmp
  have hsurj : Function.Surjective R := by
    intro f
    let ext : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → E := Function.extend j (fun y => f y) (fun _ => 0)
    have hext (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) : ext (j y)=f y :=
      hem.injective.extend_apply (fun y => f y) (fun _ => 0) y
    have hm : MemLp ext p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
      rw [← hmp.map_eq]
      apply hem.memLp_map_measure_iff.mpr
      simpa only [Function.comp_def,hext] using Lp.memLp f
    refine ⟨hm.toLp ext,?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hm.toLp ext) hmp,
      hmp.quasiMeasurePreserving.ae hm.coeFn_toLp] with y hr hf
    exact hr.trans (hf.trans (hext y))
  refine ⟨LinearIsometryEquiv.ofSurjective R hsurj,fun f => ?_⟩
  exact Lp.coeFn_compMeasurePreserving f hmp

/-- The density operator on the exact source product has one common full-measure
set for every original `V` test. -/
private theorem exists_liftedSpaceTime_fluxToDual
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) :
    ∃ A : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      ∀ X, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x : D => inner ℝ (X (x,t)) (v.gradientLp x.val))
          (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
        A X t v = ∫ x : D, inner ℝ (X (x,t)) (v.gradientLp x.val)
          ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  obtain ⟨R,hR⟩ := exists_liftingSpaceTimeLp_equiv ho hb p.dual a b (E := PParabolic.HilbertVec n)
  obtain ⟨AF,AR,_hAF,_hAR,hmaps⟩ := PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := a) (T := b)
  let A := AF.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨A,fun X => ?_⟩
  have hRx : X =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b] fun y => R.symm X (y.1.val,y.2) := by
    simpa only [R.apply_symm_apply] using hR (R.symm X)
  have hsec := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)).quasiMeasurePreserving.ae hRx)
  filter_upwards [(hmaps (R.symm X) 0).2,hsec] with t ht hs
  intro v
  have hEq : (fun x : D => inner ℝ (R.symm X (x.val,t)) (v.gradientLp x.val))
      =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => inner ℝ (X (x,t)) (v.gradientLp x.val)) := by
    filter_upwards [hs] with x hx
    change X (x,t) = R.symm X (x.val,t) at hx
    rw [hx]
  refine ⟨((PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff ho _).mp (ht v).1).congr hEq,?_⟩
  change AF (R.symm X) t v = _
  rw [(ht v).2.2.1,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
  exact integral_congr_ae hEq

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution

/-- The original finite all-V equations pass to the extracted full flux,
strong forcing, and weak affine derivative on one and the same index map. -/
private theorem lifted_equation_of_common_limits
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (_hσ : StrictMono σ)
    (hchain : ∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j))
    (haction : ∀ j k v, d j k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹ *
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)))
    (hforcing : ∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)
    (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (e g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hflux : ∀ j, MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Equation.pFlux p
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
          (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2))
        p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hfluxweak : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
      Tendsto (fun j => L ((hflux (σ j)).toLp (fun y => PParabolic.Equation.pFlux p
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) y.2).gradientLp y.1.val +
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
            (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2))))
        atTop (𝓝 (L Xi)))
    (hdualweak : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (d (σ j)) p.dual.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (d (σ j))))) atTop (𝓝 (L e)))
    (hforcingstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) t-g t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => inner ℝ (Xi (x,t)) (v.gradientLp x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      e t v + (∫ x : D, inner ℝ (Xi (x,t)) (v.gradientLp x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -g t v := by
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  let μ := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
  let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val +
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
  let X := fun j => (hflux j).toLp (fun y => PParabolic.Equation.pFlux p (Pbar j y))
  let ds := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j)
  let fs := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j)
  have hd (j : ℕ) : MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (d j) p.dual.q
  have hf (j : ℕ) : MemLp (fs j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (f j) p.dual.q
  let Dc := fun j => (hd j).toLp (ds j)
  let Fc := fun j => (hf j).toLp (fs j)
  obtain ⟨A,hA⟩ := exists_liftedSpaceTime_fluxToDual hn p ho hb a b
  have hXsec (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x : D ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho,
      X j (x,t)=PParabolic.Equation.pFlux p (Pbar j (x,t)) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)).quasiMeasurePreserving.ae
        (hflux j).coeFn_toLp)
  have hfinite (j : ℕ) : Dc j + Fc j = -A (X j) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Dc j) (Fc j),Lp.coeFn_neg (A (X j)),
      (hd j).coeFn_toLp,(hf j).coeFn_toLp,hA (X j),hXsec j]
      with t hsum hneg hdt hft hat hxt
    ext v
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos j) t
    have hdisc : ds j t v + (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (Pbar j (x,t))) (v.gradientLp x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -fs j t v := by
      change d j k v + _ = -f j k v
      rw [haction,hforcing]
      exact (((hchain j).2 k).2 v).2.2
    have hInt : A (X j) t v = ∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (Pbar j (x,t))) (v.gradientLp x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
      rw [(hat v).2]
      apply integral_congr_ae
      filter_upwards [hxt] with x hx
      change X j (x,t)=PParabolic.Equation.pFlux p (Pbar j (x,t)) at hx
      rw [hx]
    have hs : (Dc j+Fc j) t v=ds j t v+fs j t v := by
      rw [hsum]
      change (Dc j t+Fc j t) v = _
      rw [show Dc j t = ds j t from hdt,show Fc j t = fs j t from hft]
      rfl
    have hn : (-A (X j)) t v= -(A (X j) t v) := by rw [hneg]; rfl
    rw [hs,hn,hInt]
    linarith only [hdisc]
  have hFlim : Tendsto (fun j => Fc (σ j)) atTop (𝓝 g) := by
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => fs (σ j))
      (fun j => hf (σ j)) (fun t => g t) (Lp.memLp g)).mpr hforcingstrong
    simpa only [Lp.toLp_coeFn] using hl
  have hclass : e+g = -A Xi := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hl := (hdualweak L).add ((L.continuous.tendsto g).comp hFlim)
    have hr := (hfluxweak (L.comp A)).neg
    have hsum (j : ℕ) : L (Dc (σ j))+L (Fc (σ j)) = -L (A (X (σ j))) := by
      rw [← map_add,hfinite,map_neg]
    have heq := tendsto_nhds_unique hl (hr.congr (fun j => (hsum j).symm))
    simpa only [map_add,map_neg,ContinuousLinearMap.comp_apply] using heq
  have hae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, e t+g t= -(A Xi t) := by
    filter_upwards [Lp.coeFn_add e g,Lp.coeFn_neg (A Xi)] with t hsum hneg
    have h := congrArg (fun q : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) => q t) hclass
    rw [hsum,hneg] at h
    exact h
  filter_upwards [hae,hA Xi] with t ht hAt
  intro v
  have hv := congrArg (fun L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb => L v) ht
  change e t v+g t v= -(A Xi t v) at hv
  rw [(hAt v).2] at hv
  exact ⟨(hAt v).1,by linarith only [hv]⟩

end Wiener.Replacement
namespace Wiener.Replacement

/-- Assuming the strong-weak convergence alternative `hc`, the pairings converge
on any fixed measurable restriction, using the actual representatives. -/
private theorem tendsto_setIntegral_dual_pairings
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (μ : Measure α) (p : PParabolic.Exponent) (s : Set α)
    (u : ℕ → Lp X p.q μ) (u₀ : Lp X p.q μ)
    (f : ℕ → Lp (StrongDual ℝ X) p.dual.q μ) (f₀ : Lp (StrongDual ℝ X) p.dual.q μ)
    (hc : (Tendsto u atTop (𝓝 u₀) ∧
      ∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q μ),
        Tendsto (fun j => L (f j)) atTop (𝓝 (L f₀))) ∨
      ((∀ L : StrongDual ℝ (Lp X p.q μ), Tendsto (fun j => L (u j)) atTop (𝓝 (L u₀))) ∧
        Tendsto f atTop (𝓝 f₀))) :
    Tendsto (fun j => ∫ x in s, f j x (u j x) ∂μ) atTop
      (𝓝 (∫ x in s, f₀ x (u₀ x) ∂μ)) := by
  let := p.holder_conjugate
  let Rv : Lp X p.q μ →L[ℝ] Lp X p.q (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  let Rf : Lp (StrongDual ℝ X) p.dual.q μ →L[ℝ] Lp (StrongDual ℝ X) p.dual.q (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  have heq (v : Lp X p.q μ) (g : Lp (StrongDual ℝ X) p.dual.q μ) :
      (∫ x, Rf g x (Rv v x) ∂μ.restrict s) = ∫ x in s, g x (v x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v,
      Lp.coeFn_LpToLpOfMeasureLeSMul _ _ g] with x hv hg
    rw [hv,hg]
  have hrestricted : (Tendsto (fun j => Rv (u j)) atTop (𝓝 (Rv u₀)) ∧
      ∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (μ.restrict s)),
        Tendsto (fun j => L (Rf (f j))) atTop (𝓝 (L (Rf f₀)))) ∨
      ((∀ L : StrongDual ℝ (Lp X p.q (μ.restrict s)),
        Tendsto (fun j => L (Rv (u j))) atTop (𝓝 (L (Rv u₀)))) ∧
      Tendsto (fun j => Rf (f j)) atTop (𝓝 (Rf f₀))) := by
    rcases hc with ⟨hu,hf⟩ | ⟨hu,hf⟩
    · exact Or.inl ⟨(Rv.continuous.tendsto u₀).comp hu,fun L => hf (L.comp Rf)⟩
    · exact Or.inr ⟨fun L => hu (L.comp Rv),(Rf.continuous.tendsto f₀).comp hf⟩
  have hl := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings (μ.restrict s) p.q p.dual.q
    (fun j => Rv (u j)) (Rv u₀) (fun j => Rf (f j)) (Rf f₀) hrestricted
  rw [heq] at hl
  exact hl.congr (fun j => heq (u j) (f j))

/-- If the full fluxes converge weakly as in `hX` and the liftings converge
strongly as in `hA`, their inner pairings converge on a fixed cylinder. -/
private theorem tendsto_setIntegral_inner_weak_strong
    {α : Type*} [MeasurableSpace α] {n : ℕ} (μ : Measure α) (p : PParabolic.Exponent) (s : Set α)
    (X : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ) (X₀ : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (A : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (A₀ : Lp (PParabolic.HilbertVec n) p.q μ)
    (hX : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (X j)) atTop (𝓝 (L X₀)))
    (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun j => ∫ x in s, inner ℝ (X j x) (A j x) ∂μ) atTop
      (𝓝 (∫ x in s, inner ℝ (X₀ x) (A₀ x) ∂μ)) := by
  let J := (innerSL ℝ (E := PParabolic.HilbertVec n)).compLpL p.dual.q μ
  have hJ (v : Lp (PParabolic.HilbertVec n) p.dual.q μ) :
      J v =ᵐ[μ] fun x => innerSL ℝ (v x) :=
    (innerSL ℝ).coeFn_compLpL v
  have heq (v : Lp (PParabolic.HilbertVec n) p.dual.q μ) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
      (∫ x in s, J v x (a x) ∂μ) = ∫ x in s, inner ℝ (v x) (a x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hJ v)] with x hx
    rw [hx]
    rfl
  have hl := tendsto_setIntegral_dual_pairings μ p s A A₀ (fun j => J (X j)) (J X₀)
    (Or.inl ⟨hA,fun L => hX (L.comp J)⟩)
  rw [heq] at hl
  exact hl.congr (fun j => heq (X j) (A j))

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution

/-- The source forcing and added full-flux lifting pairings pass on every fixed
shortened interval, using the same extracted subsequence and source fields. -/
private theorem lifted_endpoint_pairings_of_common_limits
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (_hσ : StrictMono σ)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hweakV : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) p.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j))))) atTop (𝓝 (L z)))
    (hgstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) t-g t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (hA : ∀ j, MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
      (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2)
        p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hflux : ∀ j, MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Equation.pFlux p
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
          (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2))
        p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hfluxweak : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
      Tendsto (fun j => L ((hflux (σ j)).toLp (fun y => PParabolic.Equation.pFlux p
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) y.2).gradientLp y.1.val +
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
            (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2))))
        atTop (𝓝 (L Xi)))
    (hAstrong : Tendsto (fun j => eLpNorm (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2-
      PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      Tendsto (fun j => ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val},
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) r
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
        (𝓝 (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      Tendsto (fun j => ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
        inner ℝ (PParabolic.Equation.pFlux p
          ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) y.2).gradientLp y.1.val+
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
              (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2))
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
            (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) atTop
        (𝓝 (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (Xi y) (PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) := by
  let V := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (w j) p.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j))
  let Fc := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (f j) p.dual.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j))
  let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
    (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
  let Ac := fun j => (hA j).toLp (Abar j)
  let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val+Abar j y
  let X := fun j => (hflux j).toLp (fun y => PParabolic.Equation.pFlux p (Pbar j y))
  let a₀ := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)
  have ha₀ := memLp_liftingGradient_product ho hb p F
  let A₀ := ha₀.toLp a₀
  have hFlim : Tendsto (fun j => Fc (σ j)) atTop (𝓝 g) := by
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)))
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) p.dual.q)
      (fun t => g t) (Lp.memLp g)).mpr hgstrong
    simpa only [Lp.toLp_coeFn] using hl
  have hAlim : Tendsto (fun j => Ac (σ j)) atTop (𝓝 A₀) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => Abar (σ j)) (fun j => hA (σ j)) a₀ ha₀).mpr hAstrong
  intro t
  constructor
  · have hl := tendsto_setIntegral_dual_pairings (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}
      (fun j => V (σ j)) z (fun j => Fc (σ j)) g (Or.inr ⟨hweakV,hFlim⟩)
    apply hl.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
      (f (σ j)) p.dual.q).coeFn_toLp,
      ae_restrict_of_ae (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).coeFn_toLp] with r hf hv
    exact congrArg₂ (fun (L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) => L v) hf hv
  · have hl := tendsto_setIntegral_inner_weak_strong (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) p
      {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val} (fun j => X (σ j)) Xi (fun j => Ac (σ j)) A₀ hfluxweak hAlim
    have heq : (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (A₀ y)
        ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) =
        ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (a₀ y)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ha₀.coeFn_toLp] with y hy
      exact congrArg (inner ℝ (Xi y)) hy
    rw [heq] at hl
    apply hl.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hflux (σ j)).coeFn_toLp,
      ae_restrict_of_ae (hA (σ j)).coeFn_toLp] with y hx ha
    exact congrArg₂ (inner ℝ) hx ha

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Original smooth lifting and H datum produce the common full-gradient,
full-flux, forcing, continuous energy path, initial trace and linear equation.
The same final subsequence and good-time set occur in every output. -/
private theorem exists_lifted_euler_limit_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1)<p.val ∧ p.val<2) ∨ 2<p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
    (a b : ℝ) (hab : a<b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ B : ℝ, 0<B ∧
    ∃ (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (σ : ℕ → ℕ) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
      (Z : Lp ℝ 2 (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (e g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (E : Set (PParabolic.FunctionSpaces.Evolution.Time a b)),
    StrictMono σ ∧
    (∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j)) ∧
    (∀ j k v, d j k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))⁻¹*
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) ∧
    (∀ j k v, f j k v=∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1))*
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ j, (∀ k, ‖u j k‖^2≤B) ∧
      (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2)+
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖w j k‖^p.val)≤B ∧
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)*(∑ k, ‖d j k‖^p.conjugate)≤B) ∧
    let Hbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j)
    let dbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j)
    let fbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j)
    let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
      (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
    let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => (Vbar j y.2).gradientLp y.1.val+Abar j y
    (∀ j, MemLp (Abar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he)=W.interior t ∧
      (fun x : D => W.interior t x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => Z (x,t)) ∧
      (fun x : D => (z t).gradientLp x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => G (x,t))) ∧
    (∃ hP : ∀ j, MemLp (Pbar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∃ S : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
        S =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b]
          (fun y => G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∧
        ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
          Tendsto (fun j => L ((hP (σ j)).toLp (Pbar (σ j)))) atTop (𝓝 (L S))) ∧
    (∃ hflux : ∀ j, MemLp (fun y => PParabolic.Equation.pFlux p (Pbar j y)) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
        Tendsto (fun j => L ((hflux (σ j)).toLp (fun y => PParabolic.Equation.pFlux p (Pbar (σ j) y))))
          atTop (𝓝 (L Xi))) ∧
    Tendsto (fun j => eLpNorm (fun t => fbar (σ j) t-g t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun y => Abar (σ j) y-PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
      p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      g t v=∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => inner ℝ (Xi (x,t)) (v.gradientLp x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      e t v+(∫ x : D, inner ℝ (Xi (x,t)) (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -g t v) ∧
    W (PParabolic.FunctionSpaces.Evolution.initialTime hab)=q ∧ PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he W (fun t => e t) ∧
    Integrable (fun t => e t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val≤t.val →
      (1/2 : ℝ)*‖W t‖^2-(1/2 : ℝ)*‖W s‖^2=∫ r, e r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    Tendsto (fun j => eLpNorm (fun t => Hbar (σ j) t-W.interior t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Evolution.HPath.interior (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos (σ j)) (u (σ j))) t-W.interior t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (d (σ j)) p.dual.q).toLp
        (dbar (σ j)))) atTop (𝓝 (L e))) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) p.q).toLp
        (Vbar (σ j)))) atTop (𝓝 (L z))) ∧
    MeasurableSet E ∧ PParabolic.FunctionSpaces.Evolution.timeMeasure a b Eᶜ=0 ∧
    (∀ t ∈ E, Tendsto (fun j => Hbar (σ j) t) atTop (𝓝 (W.interior t))) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      Tendsto (fun j => ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val},
        fbar (σ j) r (Vbar (σ j) r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
        (𝓝 (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      Tendsto (fun j => ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
        inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Abar (σ j) y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) atTop
        (𝓝 (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (Xi y) (PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))) := by
  classical
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  obtain ⟨B,hB,u,w,d,f,σ,U,z,hσ,hchain,hd,hf,hbudget,_hfinite,hstrong,hshare,hweak⟩ :=
    exists_lifted_strong_weak_family n hn p hp D ho hb hl he a b hab F q
  obtain ⟨ρ,G,Xi,g,hρ,hσρ,hAmem,hGsec,⟨hP,S,hS,hPweak⟩,⟨hflux,hfluxweak⟩,
    hgstrong,hgrep,hAstrong,hstrongρ,hweakρ⟩ :=
    exists_liftedStrongWeakFamily_full_flux_refinement hn p ho hb he hab F q
      u w d f σ U z hσ hchain hf B hB hbudget hstrong hshare hweak
  obtain ⟨η,W,e,E,hη,hκ,hWshare,hinit,hder,hpair,henergy,hstep,haff,heweak,hVweak,hEm,hE0,hEpoint⟩ :=
    exists_liftedStrongWeakFamily_energy_path hn p ho hb he hab F q u w d (σ ∘ ρ) U z
      hσρ hchain hd B hB hbudget hstrongρ hshare hweakρ
  let κ := (σ ∘ ρ) ∘ η
  have hfluxκ (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))) :=
    (hfluxweak L).comp hη.tendsto_atTop
  have hgκ := hgstrong.comp hη.tendsto_atTop
  have heq := lifted_equation_of_common_limits hn p ho hb he hab F q u w d f κ hκ
    hchain hd hf Xi e g hflux hfluxκ heweak hgκ
  obtain ⟨Zraw,_Grep,hrep,hZraw,_hGraw⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives W (fun t => z t) (Lp.memLp z)
  have hmp := liftingSpaceTime_measurePreserving ho hb a b
  have hZmem := hZraw.comp_measurePreserving hmp
  let Z := hZmem.toLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => Zraw (y.1.val,y.2))
  have hZsec := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)).quasiMeasurePreserving.ae
      hZmem.coeFn_toLp)
  have hep := lifted_endpoint_pairings_of_common_limits hn p ho hb hab F w f κ hκ z g Xi
    hVweak hgκ hAmem hflux hfluxκ (hAstrong.comp hη.tendsto_atTop)
  refine ⟨B,hB,u,w,d,f,κ,W,Z,z,G,Xi,e,g,E,hκ,hchain,hd,hf,hbudget,hAmem,?_,?_,?_,
    hgκ,hAstrong.comp hη.tendsto_atTop,hgrep,heq,hinit,hder,hpair,henergy,hstep,haff,heweak,hVweak,hEm,hE0,hEpoint,hep⟩
  · filter_upwards [hWshare,hGsec,hrep.2.2,hZsec] with t hw hg hz hZ
    refine ⟨hw,?_,hg⟩
    have hzD := (ae_restrict_iff_subtype ho.measurableSet).mp hz.1
    filter_upwards [hzD,hZ] with x hx hzx
    change Z (x,t)=Zraw (x.val,t) at hzx
    exact hx.symm.trans hzx.symm
  · exact ⟨hP,S,hS,fun L => (hPweak L).comp hη.tendsto_atTop⟩
  · exact ⟨hflux,hfluxκ⟩

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution

/-- Any two smooth-lifted energy solutions `h₁` and `h₂` with the same data
coincide, by the raw difference energy identity and pointwise full-flux
monotonicity. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution.eq
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) {a b : ℝ} (hab : a<b)
    {F : PParabolic.Existence.Replacement.SmoothLifting D a b} {q : PParabolic.FunctionSpaces.ValueLp D} {W₁ W₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b}
    (h₁ : PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W₁)
    (h₂ : PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W₂) : W₁=W₂ := by
  obtain ⟨w₁,e₁,f₁,hw₁,he₁,_hf₁,hshare₁,hder₁,hinit₁,hforce₁,heq₁⟩ := h₁
  obtain ⟨w₂,e₂,f₂,hw₂,he₂,_hf₂,hshare₂,hder₂,hinit₂,hforce₂,heq₂⟩ := h₂
  have hshare : (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w₁ t-w₂ t)) he)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (W₁-W₂).interior := by
    filter_upwards [hshare₁,hshare₂] with t h₁ h₂
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub,h₁,h₂]
    rfl
  have hder := hder₁.sub he hder₂ he₁ he₂
  obtain ⟨hpair,henergy⟩ := PParabolic.Existence.Internal.Evolution.raw_energy_identity_of_distributional_derivative he hab
    (hw₁.sub hw₂) (he₁.sub he₂) hshare hder
  have hnonpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (e₁ t-e₂ t) (w₁ t-w₂ t)≤0 := by
    filter_upwards [hforce₁,hforce₂,heq₁,heq₂] with t hf₁ hf₂ hq₁ hq₂
    let v := w₁ t-w₂ t
    have hvg : (fun x : D => v.gradientLp x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => (w₁ t).gradientLp x.val-(w₂ t).gradientLp x.val) := by
      have hraw : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (w₁ t).gradientLp x-(w₂ t).gradientLp x) := by
        rw [show v.gradientLp=(w₁ t).gradientLp-(w₂ t).gradientLp from
          PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub _ _]
        exact Lp.coeFn_sub _ _
      exact (ae_restrict_iff_subtype ho.measurableSet).mp hraw
    have hmono : 0 ≤
        (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w₁ t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) -
        (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w₂ t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
      rw [← integral_sub (hq₁ v).1 (hq₂ v).1]
      apply integral_nonneg_of_ae
      filter_upwards [hvg] with x hx
      rw [← inner_sub_left,hx]
      have hm := PParabolic.Equation.Internal.pFlux_monotone p
        ((w₁ t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        ((w₂ t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      simpa only [add_sub_add_right_eq_sub,Pi.zero_apply] using hm
    have hfEq : f₁ t v=f₂ t v := (hf₁ v).2.trans (hf₂ v).2.symm
    have h1 := (hq₁ v).2
    have h2 := (hq₂ v).2
    change e₁ t v-e₂ t v≤0
    linarith only [h1,h2,hfEq,hmono]
  have hi : (W₁-W₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab)=0 := by
    change W₁ (PParabolic.FunctionSpaces.Evolution.initialTime hab)-W₂ (PParabolic.FunctionSpaces.Evolution.initialTime hab)=0
    rw [hinit₁,hinit₂,sub_self]
  apply sub_eq_zero.mp
  apply ContinuousMap.ext
  intro t
  have he := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hab) t t.property.1
  rw [hi,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero,sub_zero] at he
  have hI : (∫ r, (e₁ r-e₂ r) (w₁ r-w₂ r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t)≤0 := by
    change (∫ r in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t, (e₁ r-e₂ r) (w₁ r-w₂ r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤0
    exact integral_nonpos_of_ae (ae_restrict_of_ae hnonpos)
  have hs : ‖(W₁-W₂) t‖^2≤0 :=
    nonpos_of_mul_nonpos_right (he.le.trans hI) (by norm_num : (0:ℝ)<1/2)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution

/-- Testing the actual lifted chain by its own V state gives the exact source
identity with the original forcing dual and nonnegative H increment. -/
private theorem lifted_chain_tested_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) {a b : ℝ} (hab : a<b)
    {N : ℕ} (hN : 0<N) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : Fin N → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hc : PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab hN F q u w)
    (hf : ∀ k v, f k v=∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)*
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) (k : Fin N) :
    (‖u k.succ‖^2-‖u k.castSucc‖^2+‖u k.succ-u k.castSucc‖^2)/2 +
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(∫ x : D, inner ℝ
        (PParabolic.Equation.pFlux p ((w k).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x))
          ((w k).gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*f k (w k) := by
  have ht := (((hc.2 k).2 (w k)).2.2)
  rw [← hf k (w k),← (hc.2 k).1] at ht
  have hi : inner ℝ (u k.succ-u k.castSucc) (u k.succ) =
      (‖u k.succ‖^2-‖u k.castSucc‖^2+‖u k.succ-u k.castSucc‖^2)/2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    have hs := norm_sub_sq_real (u k.succ) (u k.castSucc)
    have hc := real_inner_comm (u k.castSucc) (u k.succ)
    linarith only [hs,hc]
  rw [hi] at ht
  have hm := congrArg (fun r : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*r) ht
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN).ne',one_mul] at hm
  linarith only [hm]

/-- Every full-measure set in the actual open time interval has a strictly
increasing sequence tending to the original terminal time. -/
private theorem exists_increasing_lifted_good_times
    {a b : ℝ} (hab : a<b) (E : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) (hfull : PParabolic.FunctionSpaces.Evolution.timeMeasure a b Eᶜ=0) :
    ∃ tj : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b, StrictMono (fun j => (tj j).val) ∧
      Tendsto (fun j => (tj j).val) atTop (𝓝 b) ∧ ∀ j, tj j∈E := by
  let : Measure.IsOpenPosMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hd : Dense E := Measure.dense_of_ae (show ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t∈E from hfull)
  have hex (l : ℝ) (hl : l<b) : ∃ t∈E, l<(t : PParabolic.FunctionSpaces.Evolution.Time a b).val := by
    obtain ⟨v,hv,hvb⟩ := exists_between (max_lt hab hl)
    obtain ⟨t,htE,ht⟩ := hd.exists_mem_open
      (isOpen_lt continuous_const continuous_subtype_val)
      ⟨⟨v,(le_max_left a l).trans_lt hv,hvb⟩,(le_max_right a l).trans_lt hv⟩
    exact ⟨t,htE,ht⟩
  have hnon : (Subtype.val '' E).Nonempty := by
    obtain ⟨t,ht,_⟩ := hex a hab
    exact ⟨t.val,t,ht,rfl⟩
  have hlub : IsLUB (Subtype.val '' E) b := by
    constructor
    · rintro _ ⟨t,_,rfl⟩
      exact t.property.2.le
    · intro l hl
      by_contra h
      obtain ⟨t,ht,hlt⟩ := hex l (lt_of_not_ge h)
      exact (not_lt_of_ge (hl ⟨t,ht,rfl⟩)) hlt
  obtain ⟨v,hmono,_hv,hlim,hv⟩ := hlub.exists_seq_strictMono_tendsto_of_notMem
    (by rintro ⟨t,_,ht⟩; exact t.property.2.ne ht) hnon
  choose tj htj hval using hv
  exact ⟨tj,by simpa only [hval] using hmono,by simpa only [hval] using hlim,htj⟩

end Wiener.Replacement
namespace Wiener.Replacement

/-- Assuming weak convergence of the gradients `hweak`, weak convergence of the
fluxes `hflux`, and the shortened limsup bound `hdiag`, Minty's argument
identifies the flux on the fixed restriction. -/
private theorem shortened_minty_of_common_raw_limits
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}
    (p : PParabolic.Exponent) (s : Set α) (v : ℕ → α → PParabolic.HilbertVec n)
    (hv : ∀ j, MemLp (v j) p.q μ)
    (hf : ∀ j, MemLp (fun x => PParabolic.Equation.pFlux p (v j x)) p.dual.q μ)
    (σ : ℕ → ℕ) (S : Lp (PParabolic.HilbertVec n) p.q μ) (Xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hweak : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L ((hv (σ j)).toLp (v (σ j)))) atTop (𝓝 (L S)))
    (hflux : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L ((hf (σ j)).toLp (fun x => PParabolic.Equation.pFlux p (v (σ j) x)))) atTop (𝓝 (L Xi)))
    (hdiag : ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop,
      (∫ x in s, inner ℝ (PParabolic.Equation.pFlux p (v (σ j) x)) (v (σ j) x) ∂μ) ≤
        (∫ x in s, inner ℝ (Xi x) (S x) ∂μ)+ε) :
    Xi =ᵐ[μ.restrict s] fun x => PParabolic.Equation.pFlux p (S x) := by
  let R : Lp (PParabolic.HilbertVec n) p.q μ →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  let Q : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ] Lp (PParabolic.HilbertVec n) p.dual.q (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := s)))
  let P := fun j => R ((hv (σ j)).toLp (v (σ j)))
  have hP (j : ℕ) : P j =ᵐ[μ.restrict s] v (σ j) :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ ((hv (σ j)).toLp (v (σ j)))).trans
      (ae_restrict_of_ae (hv (σ j)).coeFn_toLp)
  have hS : R S =ᵐ[μ.restrict s] S := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ S
  have hXi : Q Xi =ᵐ[μ.restrict s] Xi := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ Xi
  have hFclass (j : ℕ) : PParabolic.Equation.Internal.pFluxLp p (P j)=Q ((hf (σ j)).toLp (fun x => PParabolic.Equation.pFlux p (v (σ j) x))) := by
    apply Lp.ext
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (P j),hP j,
      Lp.coeFn_LpToLpOfMeasureLeSMul _ _ ((hf (σ j)).toLp (fun x => PParabolic.Equation.pFlux p (v (σ j) x))),
      ae_restrict_of_ae (hf (σ j)).coeFn_toLp] with x hp hv hq hf
    exact hp.trans ((congrArg (PParabolic.Equation.pFlux p) hv).trans (hf.symm.trans hq.symm))
  have hw (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (μ.restrict s))) := hweak (L.comp R)
  have hfw (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (μ.restrict s))) :
      Tendsto (fun j => L (PParabolic.Equation.Internal.pFluxLp p (P j))) atTop (𝓝 (L (Q Xi))) := by
    simp_rw [hFclass]
    exact hflux (L.comp Q)
  have hd : ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (P j x)) (P j x) ∂μ.restrict s) ≤
        (∫ x, inner ℝ (Q Xi x) (R S x) ∂μ.restrict s)+ε := by
    intro ε hε
    filter_upwards [hdiag ε hε] with j hj
    have hleft : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (P j x)) (P j x) ∂μ.restrict s)=
        ∫ x in s, inner ℝ (PParabolic.Equation.pFlux p (v (σ j) x)) (v (σ j) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hP j] with x hx
      rw [hx]
    have hright : (∫ x, inner ℝ (Q Xi x) (R S x) ∂μ.restrict s)=
        ∫ x in s, inner ℝ (Xi x) (S x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hXi,hS] with x hx hs
      exact congrArg₂ (inner ℝ) hx hs
    rw [hleft,hright]
    exact hj
  obtain ⟨_hvi,hid⟩ := PParabolic.Equation.Internal.minty_identification p P (R S) (Q Xi) hw hfw hd
  filter_upwards [hid,hS,hXi] with x hid hs hx
  exact hx.symm.trans (hid.trans (congrArg (PParabolic.Equation.pFlux p) hs))

end Wiener.Replacement
namespace Wiener.Replacement
open Wiener.Evolution

/-- The common good-time H convergence gives the exact raw scalar product
convergence in measure, with the same Z representative supplied by the core. -/
private theorem lifted_scalar_measure_convergence
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a<b)
    (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D) (σ : ℕ → ℕ)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a b) (Z : Lp ℝ 2 (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (E : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) (hE : PParabolic.FunctionSpaces.Evolution.timeMeasure a b Eᶜ=0)
    (hpoint : ∀ t∈E, Tendsto (fun j =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) t)
        atTop (𝓝 (W.interior t)))
    (K : ℝ) (hbound : ∀ j k, ‖u j k‖^2≤K)
    (hZsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x : D => W.interior t x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
      (fun x => Z (x,t))) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun j => PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
      {y | ε < |PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
        (fun k => u (σ j) k.succ) y.2 y.1.val-Z y|}) atTop (𝓝 0) := by
  let ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let μ := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
  let : IsFiniteMeasure ν := ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  let Hbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ)
  let R := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => Hbar (σ j) y.2 y.1.val-Z y
  have hmp := liftingSpaceTime_measurePreserving ho hb a b
  have hamb (j : ℕ) : MemLp (PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile hab (Nat.succ_pos j) (u j)) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    PParabolic.Existence.Internal.Evolution.memLp_eulerHStepProductProfile (n := n) (D := D) (hb := hb) hab (Nat.succ_pos j) (u j)
  have hraw (j : ℕ) : MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => Hbar j y.2 y.1.val) 2 μ :=
    by
      simpa only [Function.comp_def, PParabolic.Existence.Internal.Evolution.eulerHStepProductProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile,
        Hbar, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile] using (hamb j).comp_measurePreserving hmp
  have hR (j : ℕ) : MemLp (R j) 2 μ := (hraw (σ j)).sub (Lp.memLp Z)
  have hm (j : ℕ) : AEStronglyMeasurable (fun t => ‖Hbar (σ j) t-W.interior t‖^2)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := (continuous_pow 2).comp_aestronglyMeasurable
    (((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (fun k => u (σ j) k.succ) 2).aestronglyMeasurable.sub
      (PParabolic.FunctionSpaces.Evolution.HPath.memLp_interior W 2).aestronglyMeasurable).norm)
  have hcap (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖‖Hbar (σ j) t-W.interior t‖^2‖≤(Real.sqrt K+‖W‖)^2 := by
    apply Eventually.of_forall
    intro t
    have hH : ‖Hbar (σ j) t‖≤Real.sqrt K :=
      Real.le_sqrt_of_sq_le (hbound (σ j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ)
    have hW : ‖W.interior t‖≤‖W‖ := W.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hs := (norm_sub_le (Hbar (σ j) t) (W.interior t)).trans (add_le_add hH hW)
    have hsq : ‖Hbar (σ j) t-W.interior t‖^2≤(Real.sqrt K+‖W‖)^2 := by
      nlinarith only [hs,norm_nonneg (Hbar (σ j) t-W.interior t),Real.sqrt_nonneg K,norm_nonneg W]
    simpa only [norm_pow,norm_norm] using hsq
  have hp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, Tendsto (fun j => ‖Hbar (σ j) t-W.interior t‖^2) atTop (𝓝 0) := by
    filter_upwards [show ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t∈E from hE] with t ht
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : 2≠0)] using
      (((hpoint t ht).sub_const (W.interior t)).norm.pow 2)
  have htime := tendsto_integral_of_dominated_convergence
    (fun _ : PParabolic.FunctionSpaces.Evolution.Time a b => (Real.sqrt K+‖W‖)^2) hm (integrable_const _) hcap hp
  simp only [integral_zero] at htime
  have heq (j : ℕ) : (∫ y, ‖R j y‖^2 ∂μ)=
      ∫ t, ‖Hbar (σ j) t-W.interior t‖^2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    have hi : Integrable (fun y => ‖R j y‖^2) μ := by
      simpa using (hR j).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞)≠0)
    rw [show μ=ν.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) from rfl,integral_prod_symm _ hi]
    apply integral_congr_ae
    filter_upwards [hZsec] with t ht
    have hsub := (ae_restrict_iff_subtype ho.measurableSet).mp
      (Lp.coeFn_sub (Hbar (σ j) t) (W.interior t))
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    apply integral_congr_ae
    filter_upwards [hsub,ht] with x hx hz
    change (Hbar (σ j) t-W.interior t) x.val=Hbar (σ j) t x.val-W.interior t x.val at hx
    rw [hz] at hx
    simp only [RCLike.inner_apply,conj_trivial,hx,R,Real.norm_eq_abs,sq_abs]
    ring
  have hprod : Tendsto (fun j => ∫ y, ‖R j y‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [heq] using htime
  have hn (j : ℕ) : eLpNorm (R j) 2 μ = ENNReal.ofReal
      ((∫ y, ‖R j y‖^2 ∂μ)^(1/2 : ℝ)) := by
    simpa using (hR j).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞)≠0)
      (by norm_num : (2 : ℝ≥0∞)≠⊤)
  have hLp : Tendsto (fun j => eLpNorm (R j) 2 μ) atTop (𝓝 0) := by
    have hr := hprod.rpow_const (Or.inr (by norm_num : (0:ℝ)≤1/2))
    simp only [Real.zero_rpow (by norm_num : (1/2 : ℝ)≠0)] at hr
    simpa only [hn,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp hr
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (by norm_num : (2 : ℝ≥0∞)≠0) (by norm_num : (2 : ℝ≥0∞)≠⊤)
    hLp
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoInMeasure_iff_norm.mp hmeasure) ε hε) (fun _ => zero_le) (fun j => ?_)
  apply measure_mono
  intro y hy
  change ε≤‖Hbar (σ j) y.2 y.1.val-Z y‖
  change ε < |Hbar (σ j) y.2 y.1.val-Z y| at hy
  exact le_of_lt (by simpa only [Real.norm_eq_abs] using hy)

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Exact real power of the source eLp seminorm for a genuine Lp field. -/
private theorem integral_norm_rpow_eq_eLpNorm_toReal
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (p : PParabolic.Exponent) {f : α → E} (hf : MemLp f p.q μ) :
    (∫ x, ‖f x‖^p.val ∂μ) = (eLpNorm f p.q μ).toReal^p.val := by
  have he := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (q := p.q) ENNReal.ofReal_ne_top (hf.toLp f)
  rw [PParabolic.Exponent.q_toReal, Lp.norm_toLp] at he
  rw [← he]
  exact integral_congr_ae (hf.coeFn_toLp.mono (fun x hx => by rw [hx])) |>.symm

/-- The literal product and dual-time eLp powers are the source finite-chain
loads, so the structural constant is uniform over all liftings and data. -/
private theorem exists_lifted_chain_energy_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0<C ∧
    ∀ (n : ℕ) (hn : 2≤n) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
      (hb : Bornology.IsBounded D) (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val)
      (a b : ℝ) (hab : a<b) (N : ℕ) (hN : 0<N)
      (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
      (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : Fin N → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab hN F q u w →
      (∀ k v, d k v=(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹*inner ℝ (u k.succ-u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) →
      (∀ k v, f k v=∫ x : D,
        ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)*
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) →
      ∀ k, ‖u k‖^2+(∑ i : Fin N, ‖u i.succ-u i.castSucc‖^2)+
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(∑ i, ‖w i‖^p.val) ≤ C*(‖q‖^2+
          (eLpNorm (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN
            (fun i => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F i.succ y.1) y.2)
              p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)).toReal^p.val+
          (eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal^p.conjugate+1) := by
  classical
  obtain ⟨C,Cd,hC,_hCd,hconstants⟩ := exists_fullFlux_finite_budget_constants p
  refine ⟨C,hC,?_⟩
  intro n hn D ho hb he a b hab N hN F q u w d f hchain hd hf k
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  choose A hA using (fun i : Fin N => PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
    (PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab hN F i p.q))
  have hflux (i : Fin N) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      PParabolic.Existence.Internal.Replacement.fluxPairing p (A i+(w i).gradientLp) v.gradientLp =
      ∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w i).gradientLp x.val+
        PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F i.succ x)) (v.gradientLp x.val)
          ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho := by
    rw [PParabolic.Existence.Internal.Replacement.fluxPairing_apply,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    have ha : (fun x : D => (A i+(w i).gradientLp) x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => A i x.val+(w i).gradientLp x.val) :=
      (ae_restrict_iff_subtype ho.measurableSet).mp (Lp.coeFn_add (A i) (w i).gradientLp)
    apply integral_congr_ae
    filter_upwards [ha,hA i] with x hx hxA
    rw [hx,hxA,add_comm]
  have heq (i : Fin N) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      d i v+PParabolic.Existence.Internal.Replacement.fluxPairing p (A i+(w i).gradientLp) v.gradientLp = -f i v := by
    rw [hd,hflux,hf]
    exact ((hchain.2 i).2 v).2.2
  have hbnd := (hconstants n hn D ho hb he N (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN) u w A d f (fun i => (hchain.2 i).1) hd heq).2.1 k
  rw [hchain.1] at hbnd
  let Abar := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN
    (fun i => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F i.succ y.1) y.2
  have hAmem : MemLp Abar p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) :=
    memLp_raw_uniform_cell_field hab hN
      (fun i => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F i.succ)
      (fun i => PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab hN F i p.q)
  have ha : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(∑ i, ‖A i‖^p.val) =
      (eLpNorm Abar p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)).toReal^p.val := by
    rw [← integral_norm_rpow_eq_eLpNorm_toReal p hAmem]
    rw [PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure,integral_prod_symm _
      (by simpa only [PParabolic.Exponent.q_toReal,PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure] using
        hAmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top)]
    have hsection (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
        (∫ x : D, ‖Abar (x,t)‖^p.val ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)=
          ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN A t‖^p.val := by
      have hi := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (q := p.q) ENNReal.ofReal_ne_top
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN A t)
      rw [PParabolic.Exponent.q_toReal] at hi
      rw [← hi,← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
      apply integral_congr_ae
      filter_upwards [hA (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t)] with x hx
      change ‖PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t).succ x‖^p.val=
        ‖A (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t) x.val‖^p.val
      rw [hx]
    simp_rw [hsection]
    exact (PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hN A p.val).symm
  have hforce : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(∑ i, ‖f i‖^p.conjugate)=
      (eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal^p.conjugate := by
    change PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(∑ i, ‖f i‖^p.dual.val)=
      (eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal^p.dual.val
    rw [← integral_norm_rpow_eq_eLpNorm_toReal p.dual
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab hN f p.dual.q),PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
  rw [ha,hforce] at hbnd
  exact hbnd.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- The common pre-Minty equation and the same rough-gradient sections turn
the continuous energy path into the physical shortened-cylinder energy identity. -/
private theorem lifted_physical_prefix_energy
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {a b : ℝ} (hab : a<b)
    (q : PParabolic.FunctionSpaces.ValueLp D) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (e g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x : D => (z t).gradientLp x.val)
      =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => G (x,t)))
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => inner ℝ (Xi (x,t)) (v.gradientLp x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      e t v+(∫ x : D, inner ℝ (Xi (x,t)) (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -g t v)
    (hinit : W (PParabolic.FunctionSpaces.Evolution.initialTime hab)=q)
    (hpair : Integrable (fun t => e t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (henergy : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val≤t.val →
      (1/2 : ℝ)*‖W t‖^2-(1/2 : ℝ)*‖W s‖^2=∫ r, e r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖W.interior t‖^2/2+
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (G y)
        ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)=
      ‖q‖^2/2-∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let := p.holder_conjugate
  let ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let μ := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
  let : IsFiniteMeasure ν := ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  let J := (innerSL ℝ (E := PParabolic.HilbertVec n)).compLpL p.dual.q μ
  have hJ : J Xi =ᵐ[μ] fun y => innerSL ℝ (Xi y) := (innerSL ℝ).coeFn_compLpL Xi
  have hint : Integrable (fun y => inner ℝ (Xi y) (G y)) μ := by
    have hi := (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing μ p.q p.dual.q G (J Xi)).1
    apply hi.congr
    filter_upwards [hJ] with y hy
    rw [hy]
    rfl
  have hgint := (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.q p.dual.q z g).1
  have hsint : Integrable (fun r => ∫ x : D, inner ℝ (Xi (x,r)) (G (x,r)) ∂ν) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hint.integral_prod_right
  have hpde : ∀ᵐ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, e r (z r)+
      (∫ x : D, inner ℝ (Xi (x,r)) (G (x,r)) ∂ν) = -g r (z r) := by
    filter_upwards [hG,heq] with r hr he
    have hi := (he (z r)).2
    have hequal : (∫ x : D, inner ℝ (Xi (x,r)) ((z r).gradientLp x.val) ∂ν)=
        ∫ x : D, inner ℝ (Xi (x,r)) (G (x,r)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hr] with x hx
      rw [hx]
    rw [hequal] at hi
    exact hi
  intro t
  let s : Set (PParabolic.FunctionSpaces.Evolution.Time a b) := {r | r.val<t.val}
  have hs : MeasurableSet s := measurableSet_lt measurable_subtype_coe measurable_const
  have hslice : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] s := by
    filter_upwards [show ∀ᵐ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, r≠t from ae_iff.mpr (by simp only [not_not,ofPred_eq_eq_singleton]; rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply a b _ (measurableSet_singleton t)]; simp only [image_singleton,measure_singleton])] with r hr
    have hne : r.val≠t.val := fun h => hr (Subtype.ext h)
    change (a<r.val ∧ r.val≤t.val) ↔ r.val<t.val
    exact ⟨fun h => lt_of_le_of_ne h.2 hne,fun h => ⟨r.property.1,h.le⟩⟩
  have hprod : (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (G y) ∂μ)=
      ∫ r in s, (∫ x : D, inner ℝ (Xi (x,r)) (G (x,r)) ∂ν) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    have hmeasure : μ.restrict {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}=ν.prod ((PParabolic.FunctionSpaces.Evolution.timeMeasure a b).restrict s) := by
      calc
        _ = (ν.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).restrict (univ ×ˢ s) := by
          congr 1
          ext y
          simp only [mem_ofPred_eq,mem_prod,mem_univ,true_and,s]
        _ = (ν.restrict univ).prod ((PParabolic.FunctionSpaces.Evolution.timeMeasure a b).restrict s) := (Measure.prod_restrict _ _).symm
        _ = _ := by rw [Measure.restrict_univ]
    rw [hmeasure]
    exact integral_prod_symm _ (by simpa only [hmeasure] using
      (hint.restrict (s := {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val})))
  have hi := integral_congr_ae (ae_restrict_of_ae hpde :
    (fun r => e r (z r)+(∫ x : D, inner ℝ (Xi (x,r)) (G (x,r)) ∂ν))
      =ᵐ[(PParabolic.FunctionSpaces.Evolution.timeMeasure a b).restrict s] (fun r => -g r (z r)))
  rw [integral_add hpair.integrableOn hsint.integrableOn,integral_neg] at hi
  have he := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) t.property.1.le
  rw [hinit] at he
  change (1/2 : ℝ)*‖W.interior t‖^2-(1/2 : ℝ)*‖q‖^2=
    ∫ r in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), e r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b at he
  rw [setIntegral_congr_set hslice] at he
  rw [hprod]
  change ‖W.interior t‖^2/2+_ = ‖q‖^2/2-_ 
  linarith only [hi,he]

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Strong Lp convergence restricts strongly to zero on pointwise vanishing
measurable tails. This is used for both actual forcing and lifting tails. -/
private theorem tendsto_indicator_eLpNorm_zero
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    (μ : Measure α) (p : PParabolic.Exponent) (f : ℕ → α → X) (f₀ : α → X)
    (hf : ∀ j, MemLp (f j) p.q μ) (hf₀ : MemLp f₀ p.q μ)
    (hconv : Tendsto (fun j => eLpNorm (fun x => f j x-f₀ x) p.q μ) atTop (𝓝 0))
    (s : ℕ → Set α) (hs : ∀ j, MeasurableSet (s j))
    (hvan : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x∉s j) :
    Tendsto (fun j => eLpNorm ((s j).indicator (f j)) p.q μ) atTop (𝓝 0) := by
  have hp0 : p.q≠0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hpt : p.q≠⊤ := ENNReal.ofReal_ne_top
  have hm (j : ℕ) : AEStronglyMeasurable (fun x => ‖(s j).indicator f₀ x‖^p.val) μ :=
    (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
      (hf₀.aestronglyMeasurable.indicator (hs j)).norm
  have hb (j : ℕ) : ∀ᵐ x ∂μ, ‖‖(s j).indicator f₀ x‖^p.val‖≤‖f₀ x‖^p.val := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self _ _) p.pos.le
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => ‖(s j).indicator f₀ x‖^p.val) atTop (𝓝 0) := by
    filter_upwards [hvan] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with j hj
    simp only [indicator_of_notMem hj,norm_zero,Real.zero_rpow p.pos.ne']
  have hint : Integrable (fun x => ‖f₀ x‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hf₀.integrable_norm_rpow hp0 hpt
  have hi := tendsto_integral_of_dominated_convergence (fun x => ‖f₀ x‖^p.val) hm hint hb hlim
  simp only [integral_zero] at hi
  have hfix : Tendsto (fun j => eLpNorm ((s j).indicator f₀) p.q μ) atTop (𝓝 0) := by
    have hr := hi.rpow_const (Or.inr (inv_nonneg.mpr p.pos.le))
    rw [Real.zero_rpow (inv_ne_zero p.pos.ne')] at hr
    have he (j : ℕ) : eLpNorm ((s j).indicator f₀) p.q μ=ENNReal.ofReal
        ((∫ x, ‖(s j).indicator f₀ x‖^p.val ∂μ)^p.val⁻¹) := by
      simpa only [PParabolic.Exponent.q_toReal,one_div] using (hf₀.indicator (hs j).nullMeasurableSet).eLpNorm_eq_integral_rpow_norm hp0 hpt
    simpa only [he,Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  have hsum : Tendsto (fun j => eLpNorm (fun x => f j x-f₀ x) p.q μ+
      eLpNorm ((s j).indicator f₀) p.q μ) atTop (𝓝 0) := by
    simpa only [zero_add] using hconv.add hfix
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro j
  have he : (s j).indicator (f j)=(fun x => (s j).indicator (fun y => f j y-f₀ y) x+
      (s j).indicator f₀ x) := by
    funext x
    by_cases hx : x∈s j
    · simp only [indicator_of_mem hx,sub_add_cancel]
    · simp only [indicator_of_notMem hx,zero_add]
  change eLpNorm ((s j).indicator (f j)) p.q μ ≤ _
  rw [he]
  exact (eLpNorm_add_le (Fact.out : 1≤p.q)).trans
      (add_le_add (eLpNorm_indicator_le _ (hs j).nullMeasurableSet) le_rfl)

/-- On common moving tails, a strongly convergent forcing pairs to zero
against the same weakly convergent V family. -/
private theorem tendsto_tail_dual_pairings
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (μ : Measure α) (p : PParabolic.Exponent)
    (u : ℕ → Lp X p.q μ) (u₀ : Lp X p.q μ)
    (f : ℕ → Lp (StrongDual ℝ X) p.dual.q μ) (f₀ : Lp (StrongDual ℝ X) p.dual.q μ)
    (hw : ∀ L : StrongDual ℝ (Lp X p.q μ), Tendsto (fun j => L (u j)) atTop (𝓝 (L u₀)))
    (hc : Tendsto f atTop (𝓝 f₀)) (s : ℕ → Set α) (hs : ∀ j, MeasurableSet (s j))
    (hvan : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x∉s j) :
    Tendsto (fun j => ∫ x in s j, f j x (u j x) ∂μ) atTop (𝓝 0) := by
  let := p.holder_conjugate
  let g := fun j => ((Lp.memLp (f j)).indicator (hs j).nullMeasurableSet).toLp ((s j).indicator (f j))
  have hl := tendsto_indicator_eLpNorm_zero μ p.dual (fun j => f j) f₀
    (fun j => Lp.memLp (f j)) (Lp.memLp f₀)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ f₀).mp hc) s hs hvan
  have hclass : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
    simpa only [g,Lp.norm_toLp,Function.comp_def,ENNReal.toReal_zero] using hr
  have hp := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings μ p.q p.dual.q
    u u₀ g 0 (Or.inr ⟨hw,hclass⟩)
  have he (j : ℕ) : (∫ x, g j x (u j x) ∂μ)=∫ x in s j, f j x (u j x) ∂μ := by
    rw [← integral_indicator (hs j)]
    apply integral_congr_ae
    filter_upwards [((Lp.memLp (f j)).indicator (hs j).nullMeasurableSet).coeFn_toLp] with x hx
    rw [hx]
    by_cases hxs : x∈s j
    · simp only [indicator_of_mem hxs]
    · simpa only [indicator_of_notMem hxs] using
        (show (0 : StrongDual ℝ X) (u j x)=0 from rfl)
  have hz : (∫ x, (0 : Lp (StrongDual ℝ X) p.dual.q μ) x (u₀ x) ∂μ)=0 := by
    calc
      _ = ∫ _x : α, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero (E := StrongDual ℝ X) (p := p.dual.q) (μ := μ)] with x hx
        rw [hx]
        rfl
      _ = 0 := integral_zero _ _
  rw [hz] at hp
  simpa only [he] using hp

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Full-flux weak convergence pairs to zero with the same strong lifting
family restricted to shrinking measurable tails. -/
private theorem tendsto_tail_inner_pairings
    {α : Type*} [MeasurableSpace α] {n : ℕ} (μ : Measure α) (p : PParabolic.Exponent)
    (X : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ) (X₀ : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (A : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (A₀ : Lp (PParabolic.HilbertVec n) p.q μ)
    (hw : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (X j)) atTop (𝓝 (L X₀)))
    (hc : Tendsto A atTop (𝓝 A₀)) (s : ℕ → Set α) (hs : ∀ j, MeasurableSet (s j))
    (hvan : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x∉s j) :
    Tendsto (fun j => ∫ x in s j, inner ℝ (X j x) (A j x) ∂μ) atTop (𝓝 0) := by
  let g := fun j => ((Lp.memLp (A j)).indicator (hs j).nullMeasurableSet).toLp ((s j).indicator (A j))
  have hl := tendsto_indicator_eLpNorm_zero μ p (fun j => A j) A₀
    (fun j => Lp.memLp (A j)) (Lp.memLp A₀)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ A₀).mp hc) s hs hvan
  have hclass : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
    simpa only [g,Lp.norm_toLp,Function.comp_def,ENNReal.toReal_zero] using hr
  have hp := tendsto_setIntegral_inner_weak_strong μ p univ X X₀ g 0 hw hclass
  simp only [setIntegral_univ] at hp
  have he (j : ℕ) : (∫ x, inner ℝ (X j x) (g j x) ∂μ)=
      ∫ x in s j, inner ℝ (X j x) (A j x) ∂μ := by
    rw [← integral_indicator (hs j)]
    apply integral_congr_ae
    filter_upwards [((Lp.memLp (A j)).indicator (hs j).nullMeasurableSet).coeFn_toLp] with x hx
    rw [hx]
    by_cases hxs : x∈s j
    · simp only [indicator_of_mem hxs]
    · simp only [indicator_of_notMem hxs,inner_zero_right]
  have hz : (∫ x, inner ℝ (X₀ x) ((0 : Lp (PParabolic.HilbertVec n) p.q μ) x) ∂μ)=0 := by
    calc
      _ = ∫ _x : α, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero (E := PParabolic.HilbertVec n) (p := p.q) (μ := μ)] with x hx
        rw [hx]
        exact inner_zero_right _
      _ = 0 := integral_zero _ _
  rw [hz] at hp
  simpa only [he] using hp

/-- Every actual right-cell tail eventually avoids each fixed source time,
including the lower endpoint of the moving tail. -/
private theorem uniformCell_tail_eventually_empty
    {a b : ℝ} (hab : a<b) (σ : ℕ → ℕ) (hσ : StrictMono σ) (t r : PParabolic.FunctionSpaces.Evolution.Time a b) :
    ∀ᶠ j in atTop, ¬(t.val<r.val ∧ r.val≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val) := by
  by_cases htr : t.val<r.val
  · have hmesh := (PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ a b).comp hσ.tendsto_atTop
    filter_upwards [hmesh.eventually (gt_mem_nhds (sub_pos.mpr htr))] with j hj
    change PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j+1)<r.val-t.val at hj
    intro hr
    have hm := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab (Nat.succ_pos (σ j)) t
    have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hab (Nat.succ_pos (σ j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t)
    linarith only [hr.2,hm.1,hh,hj]
  · exact Eventually.of_forall (fun _ hr => htr hr.1)

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Both literal source shrinking tails on the same common subsequence. -/
private theorem lifted_shrinking_tail_pairings
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hweakV : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) p.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j))))) atTop (𝓝 (L z)))
    (hgstrong : Tendsto (fun j => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) t-g t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0))
    (hA : ∀ j, MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
      (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2)
        p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hflux : ∀ j, MemLp (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Equation.pFlux p
      ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
          (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2))
        p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
    (hfluxweak : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
      Tendsto (fun j => L ((hflux (σ j)).toLp (fun y => PParabolic.Equation.pFlux p
        ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) y.2).gradientLp y.1.val +
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
            (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2))))
        atTop (𝓝 (L Xi)))
    (hAstrong : Tendsto (fun j => eLpNorm (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2-
      PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      let s := fun j => {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧ r.val≤
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val}
      Tendsto (fun j => ∫ r in s j,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) r
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2∈s j},
        inner ℝ (PParabolic.Equation.pFlux p
          ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (w (σ j)) y.2).gradientLp y.1.val+
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
              (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2))
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j))
            (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos (σ j)) F k.succ y.1) y.2)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) atTop (𝓝 0) := by
  let V := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (w j) p.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j))
  let Fc := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (f j) p.dual.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j))
  let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
    (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
  let Ac := fun j => (hA j).toLp (Abar j)
  let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j) y.2).gradientLp y.1.val+Abar j y
  let X := fun j => (hflux j).toLp (fun y => PParabolic.Equation.pFlux p (Pbar j y))
  let a₀ := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)
  have ha₀ := memLp_liftingGradient_product ho hb p F
  let A₀ := ha₀.toLp a₀
  have hFlim : Tendsto (fun j => Fc (σ j)) atTop (𝓝 g) := by
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)))
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j)) (f (σ j)) p.dual.q)
      (fun t => g t) (Lp.memLp g)).mpr hgstrong
    simpa only [Lp.toLp_coeFn] using hl
  have hAlim : Tendsto (fun j => Ac (σ j)) atTop (𝓝 A₀) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => Abar (σ j)) (fun j => hA (σ j)) a₀ ha₀).mpr hAstrong
  intro t
  let s := fun j => {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧ r.val≤
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val}
  have hs (j : ℕ) : MeasurableSet (s j) :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have hvan : ∀ᵐ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᶠ j in atTop, r∉s j :=
    Eventually.of_forall (uniformCell_tail_eventually_empty hab σ hσ t)
  constructor
  · have hl := tendsto_tail_dual_pairings (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p
      (fun j => V (σ j)) z (fun j => Fc (σ j)) g hweakV hFlim s hs hvan
    apply hl.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
      (f (σ j)) p.dual.q).coeFn_toLp,
      ae_restrict_of_ae (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos (σ j))
        (w (σ j)) p.q).coeFn_toLp] with r hf hv
    exact congrArg₂ (fun (L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) => L v) hf hv
  · let S := fun j => {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2∈s j}
    have hS (j : ℕ) : MeasurableSet (S j) := (hs j).preimage measurable_snd
    have hvanS : ∀ᵐ y ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b, ∀ᶠ j in atTop, y∉S j :=
      Eventually.of_forall (fun y => uniformCell_tail_eventually_empty hab σ hσ t y.2)
    have hl := tendsto_tail_inner_pairings (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) p
      (fun j => X (σ j)) Xi (fun j => Ac (σ j)) A₀ hfluxweak hAlim S hS hvanS
    apply hl.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hflux (σ j)).coeFn_toLp,
      ae_restrict_of_ae (hA (σ j)).coeFn_toLp] with y hx ha
    exact congrArg₂ (inner ℝ) hx ha

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

private theorem uniformCellIndex_le_iff_upper_time {b T : ℝ} (hbt : b<T) {K : ℕ} (hK : 0<K)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (k : Fin K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t ≤ k ↔ t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := by
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
  have hpos : 0 < Nat.ceil ((t.val-b)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) :=
    Nat.ceil_pos.mpr (div_pos (sub_pos.mpr t.property.1) hh)
  simp only [Fin.le_def,PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_val,PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  constructor
  · intro hi
    have hc : Nat.ceil ((t.val-b)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ≤ k.val+1 := by omega
    have hd := (div_le_iff₀ hh).mp (Nat.ceil_le.mp hc)
    push_cast at hd
    linarith only [hd]
  · intro ht
    have hc : Nat.ceil ((t.val-b)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) ≤ k.val+1 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ hh).mpr
      push_cast
      linarith only [ht]
    omega

private theorem integral_uniformStepProfile_prefix {b T : ℝ} (hbt : b<T) {K : ℕ} (hK : 0<K)
    (a : Fin K → ℝ) (k : Fin K) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T in {t | t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val},
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ i ∈ Finset.Iic k, a i := by
  classical
  let S : Set (PParabolic.FunctionSpaces.Evolution.Time b T) := {t | t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val}
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  have heq : S.indicator (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a) =
      fun t => ∑ i ∈ Finset.Iic k, ({t | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t=i}).indicator (fun _ => a i) t := by
    funext t
    by_cases hx : PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t ≤ k
    · have hmem : t ∈ S := (uniformCellIndex_le_iff_upper_time hbt hK t k).mp hx
      rw [indicator_of_mem hmem]
      rw [Finset.sum_eq_single (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t)]
      · exact (indicator_of_mem (show t ∈ {q : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK q=PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t} from rfl) _).symm
      · intro i _ hi
        exact indicator_of_notMem (show t ∉ {q : PParabolic.FunctionSpaces.Evolution.Time b T | PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK q=i} from Ne.symm hi) _
      · intro hnot
        exact (hnot (Finset.mem_Iic.mpr hx)).elim
    · have hnot : t ∉ S := fun hs => hx ((uniformCellIndex_le_iff_upper_time hbt hK t k).mpr hs)
      rw [indicator_of_notMem hnot]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      apply indicator_of_notMem
      intro he
      exact hx (he ▸ Finset.mem_Iic.mp hi)
  change (∫ t in S, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK a t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator hS,heq,integral_finsetSum]
  · simp only [integral_indicator_const _ (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK _),
      smul_eq_mul,PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_real_uniformCellIndex_fiber,Finset.mul_sum]
  · intro i _
    exact (integrable_const (a i)).indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hK i)


/-- Fubini on a literal time restriction of the complete lifting product. -/
private theorem lifting_setIntegral_snd
    {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (s : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) (f : D × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (hf : Integrable f (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) :
    (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2∈s}, f y ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)=
      ∫ t in s, (∫ x : D, f (x,t) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let : IsFiniteMeasure ν := ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  have hm : (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b).restrict {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2∈s}=
      ν.prod ((PParabolic.FunctionSpaces.Evolution.timeMeasure a b).restrict s) := by
    calc
      _ = (ν.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).restrict (univ ×ˢ s) := by
        congr 1
        ext y
        simp only [mem_ofPred_eq,mem_prod,mem_univ,true_and]
      _ = (ν.restrict univ).prod ((PParabolic.FunctionSpaces.Evolution.timeMeasure a b).restrict s) := (Measure.prod_restrict _ _).symm
      _ = _ := by rw [Measure.restrict_univ]
  rw [hm]
  exact integral_prod_symm _ (by simpa only [hm] using (hf.restrict (s := {y | y.2∈s})))

/-- The whole cell prefix is the shortened prefix plus its genuine shrinking
tail; its sole omitted time singleton has zero source measure. -/
private theorem setIntegral_time_prefix_split
    {a b : ℝ} (t : PParabolic.FunctionSpaces.Evolution.Time a b) (c : ℝ) (htc : t.val≤c)
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c}, f r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=
      (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, f r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
      ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧ r.val≤c}, f r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  let A : Set (PParabolic.FunctionSpaces.Evolution.Time a b) := {r | r.val<t.val}
  let B : Set (PParabolic.FunctionSpaces.Evolution.Time a b) := {r | t.val<r.val ∧ r.val≤c}
  have hA : MeasurableSet A := measurableSet_lt measurable_subtype_coe measurable_const
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun r ha hb => (not_lt_of_ge ha.le) hb.1)
  have hz : (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) {t}=0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply a b _ (measurableSet_singleton t)]
    simp only [image_singleton,measure_singleton]
  have he : ({r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c} : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (A∪B : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) := by
    filter_upwards [show ∀ᵐ r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, r≠t from ae_iff.mpr
      (by simpa only [not_not,ofPred_eq_eq_singleton] using hz)] with r hr
    have hne : r.val≠t.val := fun h => hr (Subtype.ext h)
    change r.val≤c ↔ r.val<t.val ∨ (t.val<r.val ∧ r.val≤c)
    constructor
    · intro hrc
      rcases lt_or_gt_of_ne hne with hrt|htr
      · exact Or.inl hrt
      · exact Or.inr ⟨htr,hrc⟩
    · rintro (hrt|⟨_,hrc⟩)
      · exact hrt.le.trans htc
      · exact hrc
  rw [setIntegral_congr_set he,setIntegral_union hd hB hf.integrableOn hf.integrableOn]

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

/-- Sum the actual tested lifted equations through the right cell endpoint,
add the lifting cross term, and shorten only the nonnegative FULL energy. -/
private theorem lifted_chain_shortened_energy_upper
    {n : ℕ} (hn : 2≤n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2)<p.val) {a b : ℝ} (hab : a<b)
    {N : ℕ} (hN : 0<N) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (f : Fin N → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hc : PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab hN F q u w)
    (hf : ∀ k v, f k v=∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)*
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) :
    let Vbar := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN w
    let fbar := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN f
    let Abar := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN
      (fun i => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F i.succ y.1) y.2
    let Pbar := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => (Vbar y.2).gradientLp y.1.val+Abar y
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      let c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t).succ).val
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Pbar y)
        ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) ≤
      ‖q‖^2/2-‖u (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t).succ‖^2/2-
        ((∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, fbar r (Vbar r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
          ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧ r.val≤c}, fbar r (Vbar r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
        ((∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Abar y)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)+
          ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | t.val<y.2.val ∧ y.2.val≤c},
            inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Abar y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := by
  classical
  dsimp only
  let ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho
  let μ := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
  let : IsFiniteMeasure ν := ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  let Ai := fun i : Fin N => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F i.succ
  let Pi := fun i : Fin N => fun x : D => (w i).gradientLp x.val+Ai i x
  let Abar := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => Ai (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN y.2) y.1
  let Pbar := fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => Pi (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN y.2) y.1
  let aa := fun i : Fin N => ∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (Pi i x)) (Pi i x) ∂ν
  let cc := fun i : Fin N => ∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (Pi i x)) (Ai i x) ∂ν
  let ff := fun i : Fin N => f i (w i)
  have hsub : MeasurePreserving (Subtype.val : D → PParabolic.Space n) ν (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe ho.measurableSet volume⟩
  have hAi (i : Fin N) : MemLp (Ai i) p.q ν :=
    PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab hN F i p.q
  have hGi (i : Fin N) : MemLp (fun x : D => (w i).gradientLp x.val) p.q ν := by
    simpa only [Function.comp_def] using (Lp.memLp (w i).gradientLp).comp_measurePreserving hsub
  have hPi (i : Fin N) : MemLp (Pi i) p.q ν := (hGi i).add (hAi i)
  have hP : MemLp Pbar p.q μ := memLp_raw_uniform_cell_field hab hN Pi hPi
  have hA : MemLp Abar p.q μ := memLp_raw_uniform_cell_field hab hN Ai hAi
  have hfull : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Pbar y)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hP hP
  have hcross : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Abar y)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hP hA
  have haa (i : Fin N) : 0≤aa i := integral_nonneg (fun x => by
    rw [PParabolic.Existence.Internal.inner_pFlux_self]
    exact Real.rpow_nonneg (norm_nonneg _) _)
  have hsplit (i : Fin N) : aa i=
      (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (Pi i x)) ((w i).gradientLp x.val) ∂ν)+cc i := by
    change (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (Pi i x)) ((w i).gradientLp x.val+Ai i x) ∂ν)=_
    simp_rw [inner_add_right]
    exact integral_add (PParabolic.Equation.Internal.integrable_pFlux_inner p (hPi i) (hGi i))
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (hPi i) (hAi i))
  have hstep (i : Fin N) : (‖u i.succ‖^2-‖u i.castSucc‖^2)/2+
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*aa i ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(-ff i+cc i) := by
    have ht := lifted_chain_tested_identity hn p ho hb he hab hN F q u w f hc hf i
    rw [hsplit]
    change _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N*(-f i (w i)+cc i)
    have hj := sq_nonneg ‖u i.succ-u i.castSucc‖
    linarith only [ht,hj]
  intro t
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN t
  let c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ).val
  have htc : t.val≤c := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hab hN t).2
  have hsum := Finset.sum_le_sum (s := Finset.Iic k) (fun i _ => hstep i)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at hsum
  have htel := Fin.sum_Iic_sub k (fun i => ‖u i‖^2)
  rw [hc.1] at htel
  have hprefix : ‖u k.succ‖^2/2+
      (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN aa r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤
      ‖q‖^2/2+(∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c},
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN (fun i => -ff i+cc i) r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    rw [integral_uniformStepProfile_prefix,integral_uniformStepProfile_prefix,Finset.sum_add_distrib]
    linarith only [hsum,htel]
  have hshort : (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN aa r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤
      ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN aa r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_mono_measure (Measure.restrict_mono (fun r hr => (show r.val < t.val from hr).le.trans htc) le_rfl)
    · exact Eventually.of_forall (fun r => haa (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hN r))
    · exact (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hab hN aa).restrict
  have hload : (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c},
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN (fun i => -ff i+cc i) r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=
      -(∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN ff r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
        ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN cc r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    change (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c},
      -PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN ff r+PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN cc r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)=_
    simpa only [_root_.Pi.neg_apply,integral_neg] using
      integral_add ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hab hN ff).neg.restrict
        (s := {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val≤c})) (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hab hN cc).integrableOn
  rw [hload,setIntegral_time_prefix_split t c htc _ (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hab hN ff),
    setIntegral_time_prefix_split t c htc _ (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hab hN cc)] at hprefix
  have heq (s : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) :
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2∈s}, inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Pbar y) ∂μ)=
        ∫ r in s, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN aa r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
    lifting_setIntegral_snd ho hb s _ hfull
  have hceq (s : Set (PParabolic.FunctionSpaces.Evolution.Time a b)) :
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2∈s}, inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Abar y) ∂μ)=
        ∫ r in s, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN cc r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
    lifting_setIntegral_snd ho hb s _ hcross
  change (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Pbar y) ∂μ)≤
    ‖q‖^2/2-‖u k.succ‖^2/2-
      ((∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN ff r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
        ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧ r.val≤c}, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hN ff r ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
      ((∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Abar y) ∂μ)+
        ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | t.val<y.2.val ∧ y.2.val≤c},
          inner ℝ (PParabolic.Equation.pFlux p (Pbar y)) (Abar y) ∂μ)
  have heqshort := heq {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}
  have hcshort := hceq {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}
  have hctail := hceq {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧ r.val≤c}
  simp only [mem_ofPred_eq] at heqshort hcshort hctail
  rw [heqshort,hcshort,hctail]
  linarith only [hprefix,hshort]

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution

theorem _root_.PParabolic.Existence.Internal.Replacement.exists_lifted_euler_limits
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (a b : ℝ) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D),
    ∃ B : ℝ, 0 < B ∧
    ∃ (u : (j : ℕ) → Fin ((j+1)+1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (d f : (j : ℕ) → Fin (j+1) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (σ : ℕ → ℕ), StrictMono σ ∧
    ∃ (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
      (Z : Lp ℝ 2 (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (Xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))
      (g : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (E : Set (PParabolic.FunctionSpaces.Evolution.Time a b)),
    let h := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)
    let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j)
    let Hbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ)
    let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j)
    let dbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j)
    let fbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j)
    let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
        (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
    let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) =>
      (Vbar j y.2).gradientLp y.1.val + Abar j y
    (∀ j, PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j)) ∧
    (∀ j k v, d j k v = (h j)⁻¹ *
      inner ℝ (u j k.succ-u j k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) ∧
    (∀ j k v, f j k v = ∫ x : D,
      ((PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab (Nat.succ_pos j) F k.castSucc x) / h j) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    (∀ j k, (‖u j k.succ‖^2-‖u j k.castSucc‖^2 +
      ‖u j k.succ-u j k.castSucc‖^2)/2 + h j *
      (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w j k).gradientLp x.val +
        PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ x))
          ((w j k).gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = -h j * f j k (w j k)) ∧
    (∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he (Uhat j) (dbar j)) ∧
    (∀ j, MemLp (Vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (dbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (fbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (Abar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) ∧
      MemLp (Pbar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) ∧
      MemLp (fun y => PParabolic.Equation.pFlux p (Pbar j y)) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) ∧
    (∀ j, (∀ k, ‖u j k‖^2 ≤ B) ∧
      (∑ k : Fin (j+1), ‖u j k.succ-u j k.castSucc‖^2) +
      h j * (∑ k : Fin (j+1), ‖w j k‖^p.val) ≤ B ∧
      (∀ k, ‖u j k‖^2 +
        (∑ i : Fin (j+1), ‖u j i.succ-u j i.castSucc‖^2) +
        h j * (∑ i : Fin (j+1), ‖w j i‖^p.val) ≤ C * (‖q‖^2 +
        (eLpNorm (Abar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)).toReal^p.val +
        (eLpNorm (fbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal^p.conjugate + 1)) ∧
      eLpNorm (dbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ ENNReal.ofReal B) ∧
    (∀ j, MemLp (Hbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    Tendsto (fun j => eLpNorm (fun t => Hbar (σ j) t-W.interior t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j => PParabolic.FunctionSpaces.Evolution.timeMeasure a b
      {t | ε < ‖Hbar (σ j) t-W.interior t‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j => PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
      {y | ε < |Hbar (σ j) y.2 y.1.val-Z y|}) atTop (𝓝 0)) ∧
    (∀ t ∈ E, Tendsto (fun j => Hbar (σ j) t) atTop (𝓝 (W.interior t))) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) he) = W.interior t ∧
      (fun x : D => W.interior t x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => Z (x,t)) ∧
      (fun x : D => (z t).gradientLp x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => G (x,t))) ∧
    (∃ hv : ∀ j, MemLp (Vbar j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun j => L ((hv (σ j)).toLp (Vbar (σ j)))) atTop (𝓝 (L z))) ∧
    (∃ hP : ∀ j, MemLp (Pbar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∃ S : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
        S =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b] (fun y => G y + PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∧
        ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
          Tendsto (fun j => L ((hP (σ j)).toLp (Pbar (σ j)))) atTop (𝓝 (L S))) ∧
    (∃ hflux : ∀ j, MemLp (fun y => PParabolic.Equation.pFlux p (Pbar j y))
        p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b),
      ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)),
        Tendsto (fun j => L ((hflux (σ j)).toLp (fun y => PParabolic.Equation.pFlux p (Pbar (σ j) y))))
          atTop (𝓝 (L Xi))) ∧
    Tendsto (fun j => eLpNorm (fun t => fbar (σ j) t-g t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun y => Abar (σ j) y-PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
      p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)) atTop (𝓝 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      g t v = ∫ x : D, PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
    MeasurableSet E ∧ PParabolic.FunctionSpaces.Evolution.timeMeasure a b Eᶜ = 0 ∧
    (∀ t ∈ E,
      Tendsto (fun j => ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val < t.val},
        fbar (σ j) r (Vbar (σ j) r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
        (𝓝 (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val < t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      Tendsto (fun j => ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val < t.val},
        inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Abar (σ j) y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) atTop
        (𝓝 (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val < t.val},
          inner ℝ (Xi y) (PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b))) ∧
    (∀ t ∈ E,
      let tail := fun j => {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | t.val < y.2.val ∧
        y.2.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j))
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val}
      Tendsto (fun j => ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val < r.val ∧
        r.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j))
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val},
        fbar (σ j) r (Vbar (σ j) r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ y in tail j,
        inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Abar (σ j) y)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) atTop (𝓝 0) ∧
      ‖W.interior t‖^2/2 +
        (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val < t.val},
          inner ℝ (Xi y) (G y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) =
        ‖q‖^2/2 - ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val < t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ t ∈ E, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val < t.val},
        inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Pbar (σ j) y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) ≤
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val < t.val},
        inner ℝ (Xi y) (G y + PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) + ε) ∧
    (∀ t ∈ E, Xi =ᵐ[(PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b).restrict {y | y.2.val < t.val}]
      fun y => PParabolic.Equation.pFlux p (G y + PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))) ∧
    Xi =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b] (fun y => PParabolic.Equation.pFlux p (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))) ∧
    (∃ tj : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b, StrictMono (fun j => (tj j).val) ∧
      Tendsto (fun j => (tj j).val) atTop (𝓝 b) ∧ ∀ j, tj j ∈ E) ∧
    PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W ∧
    (∀ W' : PParabolic.FunctionSpaces.Evolution.HPath D a b, PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W' → W'=W) := by
  classical
  obtain ⟨C,hC,hCenergy⟩ := Wiener.Replacement.exists_lifted_chain_energy_constant p
  refine ⟨C,hC,fun F q => ?_⟩
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := ⟨by
    rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]
    exact hb.measure_lt_top⟩
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) := by
    dsimp only [PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure]
    infer_instance
  obtain ⟨B₀,hB₀,u,w,d,f,σ,W,Z,z,G,Xi,e,g,E,hpackedEuler⟩ :=
    Wiener.Replacement.exists_lifted_euler_limit_data n hn p _hp D ho hb _hl he a b hab F q
  rcases hpackedEuler with
    ⟨hσ,hchain,hd,hf,hbudget,hAmem,hshared,
      ⟨hP,S,hS,hPweak⟩,⟨hflux,hfluxweak⟩,hgstrong,hAstrong,hgrep,hlinear,hinit,hder,hpair,henergy,
      hstep,_haff,_heweak,hVweak,hEm,hE0,hEpoint,hep⟩
  let h := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j+1)
  let Uhat := fun j => PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j)
  let Hbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ)
  let Vbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (w j)
  let dbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j)
  let fbar := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (f j)
  let Abar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
    (fun k => PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab (Nat.succ_pos j) F k.succ y.1) y.2
  let Pbar := fun j (y : D × PParabolic.FunctionSpaces.Evolution.Time a b) => (Vbar j y.2).gradientLp y.1.val+Abar j y
  let B := B₀+B₀^p.conjugate⁻¹+1
  have hB : 0<B := by dsimp only [B]; positivity
  have hB₀le : B₀≤B := by
    dsimp only [B]
    linarith only [Real.rpow_nonneg hB₀.le p.conjugate⁻¹]
  have hrootle : B₀^p.conjugate⁻¹≤B := by dsimp only [B]; linarith only [hB₀]
  have hdbound (j : ℕ) : eLpNorm (dbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤ENNReal.ofReal B := by
    have hi : (∫ t, ‖dbar j t‖^p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)≤B₀ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
      exact (hbudget j).2.2
    have hb := PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le p.dual
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (d j) p.dual.q) hi
    exact hb.trans (ENNReal.ofReal_le_ofReal hrootle)
  have henergyC : ∀ j (k : Fin ((j+1)+1)), ‖u j k‖^2+
      (∑ i : Fin (j+1), ‖u j i.succ-u j i.castSucc‖^2)+
      h j*(∑ i : Fin (j+1), ‖w j i‖^p.val)≤C*(‖q‖^2+
        (eLpNorm (Abar j) p.q (PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)).toReal^p.val+
        (eLpNorm (fbar j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal^p.conjugate+1) := by
    intro j k
    exact hCenergy n hn D ho hb he a b hab (j+1) (Nat.succ_pos j) F q
      (u j) (w j) (d j) (f j) (hchain j) (hd j) (hf j) k
  have hscalarMeasure : ∀ ε : ℝ, 0<ε → Tendsto (fun j => PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
      {y | ε < |Hbar (σ j) y.2 y.1.val-Z y|}) atTop (𝓝 0) := by
    exact Wiener.Replacement.lifted_scalar_measure_convergence ho hb hab u σ W Z E hE0 hEpoint
      B₀ (fun j => (hbudget j).1) (hshared.mono (fun t ht => ht.2.1))
  have htailEnergy : ∀ t∈E,
      let tail := fun j => {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | t.val<y.2.val ∧
        y.2.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j))
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val}
      Tendsto (fun j => ∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | t.val<r.val ∧
        r.val≤(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos (σ j))
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos (σ j)) t).succ).val},
        fbar (σ j) r (Vbar (σ j) r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ y in tail j, inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Abar (σ j) y)
        ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b) atTop (𝓝 0) ∧
      ‖W.interior t‖^2/2+
        (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (G y)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)=
        ‖q‖^2/2-∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    intro t _ht
    have htails := Wiener.Replacement.lifted_shrinking_tail_pairings hn p ho hb hab F w f σ hσ z g Xi
      hVweak hgstrong hAmem hflux hfluxweak hAstrong t
    have hphysical := Wiener.Replacement.lifted_physical_prefix_energy hn p ho hb hab q W z G Xi e g
      (hshared.mono (fun r hr => hr.2.2)) hlinear hinit hpair henergy t
    exact ⟨htails.1,htails.2,hphysical⟩
  have hdiag : ∀ t∈E, ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop,
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
        inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Pbar (σ j) y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)≤
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
        inner ℝ (Xi y) (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)+ε := by
    intro t ht ε hε
    let μ := PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hinner (A : D × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n) (hA : MemLp A p.q μ) :
        Integrable (fun y => inner ℝ (Xi y) (A y)) μ :=
      ((Lp.memLp Xi).norm.integrable_mul hA.norm).mono'
        ((Lp.memLp Xi).aestronglyMeasurable.inner hA.aestronglyMeasurable) (Eventually.of_forall (fun y => norm_inner_le_norm _ _))
    have hiG := hinner (fun y => G y) (Lp.memLp G)
    have hiA := hinner (fun y => PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
      (Wiener.Replacement.memLp_liftingGradient_product ho hb p F)
    have hsplit : (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
        inner ℝ (Xi y) (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂μ)=
        (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (G y) ∂μ)+
        ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (Xi y) (PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂μ := by
      simp_rw [inner_add_right]
      exact integral_add hiG.integrableOn hiA.integrableOn
    have hlimit : ‖q‖^2/2-‖W.interior t‖^2/2-
        (∫ r in {r : PParabolic.FunctionSpaces.Evolution.Time a b | r.val<t.val}, g r (z r) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)+
        (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (Xi y) (PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂μ)=
        ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (Xi y) (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂μ := by
      linarith only [(htailEnergy t ht).2.2,hsplit]
    have hR := (((tendsto_const_nhds (x := ‖q‖^2/2)).sub
      (((hEpoint t ht).norm.pow 2).div_const 2)).sub
      ((hep t).1.add (htailEnergy t ht).1)).add
      ((hep t).2.add (htailEnergy t ht).2.1)
    simp only [add_zero] at hR
    rw [hlimit] at hR
    filter_upwards [hR.eventually (gt_mem_nhds (lt_add_of_pos_right
      (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
        inner ℝ (Xi y) (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) ∂μ) hε))] with j hj
    have hu := Wiener.Replacement.lifted_chain_shortened_energy_upper hn p ho hb he hab (Nat.succ_pos (σ j))
      F q (u (σ j)) (w (σ j)) (f (σ j)) (hchain (σ j)) (hf (σ j)) t
    exact hu.trans hj.le
  have hlocal (t : PParabolic.FunctionSpaces.Evolution.Time a b) (ht : t∈E) :
      Xi =ᵐ[(PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b).restrict {y | y.2.val<t.val}]
        fun y => PParabolic.Equation.pFlux p (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) := by
    have hdiagS : ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop,
        (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (PParabolic.Equation.pFlux p (Pbar (σ j) y)) (Pbar (σ j) y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)≤
        (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
          inner ℝ (Xi y) (S y) ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)+ε := by
      intro ε hε
      have hr : (∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}, inner ℝ (Xi y) (S y)
          ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b)=
          ∫ y in {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val},
            inner ℝ (Xi y) (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2))
              ∂PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hS] with y hy
        exact congrArg (inner ℝ (Xi y)) hy
      rw [hr]
      exact hdiag t ht ε hε
    have hid := Wiener.Replacement.shortened_minty_of_common_raw_limits p {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<t.val}
      Pbar hP hflux σ S Xi hPweak hfluxweak hdiagS
    filter_upwards [hid,ae_restrict_of_ae hS] with y hy hs
    exact hy.trans (congrArg (PParabolic.Equation.pFlux p) hs)
  obtain ⟨tj,htj,htjlim,htjE⟩ := Wiener.Replacement.exists_increasing_lifted_good_times hab E hE0
  have hglobal : Xi =ᵐ[PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure D ho a b]
      fun y => PParabolic.Equation.pFlux p (G y+PParabolic.Existence.Internal.Replacement.liftingGradient F y.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed y.2)) := by
    have hs (j : ℕ) : MeasurableSet {y : D × PParabolic.FunctionSpaces.Evolution.Time a b | y.2.val<(tj j).val} :=
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).measurableSet
    have hj (j : ℕ) := (ae_restrict_iff' (hs j)).mp (hlocal (tj j) (htjE j))
    filter_upwards [ae_all_iff.2 hj] with y hy
    obtain ⟨j,hj⟩ := (htjlim.eventually (lt_mem_nhds y.2.property.2)).exists
    exact hy j hj
  have hsolution : PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hab F q W := by
    refine ⟨(fun t => z t),(fun t => e t),(fun t => g t),Lp.memLp z,Lp.memLp e,Lp.memLp g,
      hshared.mono (fun t ht => ht.1),hder,hinit,hgrep,?_⟩
    have hglobsec := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (ν := PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)).quasiMeasurePreserving.ae
        hglobal)
    filter_upwards [hlinear,hshared,hglobsec] with t hlin hsh hxi
    intro v
    have hEq : (fun x : D => inner ℝ (Xi (x,t)) (v.gradientLp x.val)) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x.val+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.gradientLp x.val)) := by
      filter_upwards [hsh.2.2,hxi] with x hg hx
      change Xi (x,t)=PParabolic.Equation.pFlux p (G (x,t)+PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) at hx
      rw [hx,← hg]
    refine ⟨(hlin v).1.congr hEq,?_⟩
    rw [← integral_congr_ae hEq]
    exact (hlin v).2
  have hslopes (j : ℕ) : d j=PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb he a b (u j) := by
    funext k
    ext v
    rw [hd,PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply]
  have hdist (j : ℕ) : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he (Uhat j) (dbar j) := by
    change PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb he (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hab (Nat.succ_pos j) (u j))
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j) (d j))
    rw [hslopes j]
    exact PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb he hab (Nat.succ_pos j) (u j)
  have htimeMeasure : ∀ ε : ℝ, 0<ε → Tendsto (fun j => PParabolic.FunctionSpaces.Evolution.timeMeasure a b
      {t | ε<‖Hbar (σ j) t-W.interior t‖}) atTop (𝓝 0) := by
    have hm := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
      (show p.q≠0 from (ENNReal.ofReal_pos.mpr p.pos).ne') ENNReal.ofReal_ne_top
      hstep
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_norm.mp hm) ε hε) (fun _ => zero_le) (fun j => ?_)
    apply measure_mono
    intro t ht
    change ε ≤ ‖Hbar (σ j) t-W.interior t‖
    exact (show ε < ‖Hbar (σ j) t-W.interior t‖ from ht).le
  refine ⟨B,hB,u,w,d,f,σ,hσ,W,Z,z,G,Xi,g,E,hchain,hd,hf,?_,hdist,?_,?_,?_,hstep,htimeMeasure,
    hscalarMeasure,hEpoint,hshared,?_,⟨hP,S,hS,hPweak⟩,⟨hflux,hfluxweak⟩,hgstrong,hAstrong,?_,hEm,hE0,
    (fun t _ => hep t),htailEnergy,hdiag,hlocal,hglobal,⟨tj,htj,htjlim,htjE⟩,hsolution,
    (fun W' hW' => PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution.eq he hab hW' hsolution)⟩
  · intro j k
    exact Wiener.Replacement.lifted_chain_tested_identity hn p ho hb he hab (Nat.succ_pos j) F q (u j) (w j) (f j)
      (hchain j) (hf j) k
  · intro j
    exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (w j) p.q,
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (d j) p.dual.q,
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (f j) p.dual.q,hAmem j,hP j,hflux j⟩
  · intro j
    exact ⟨fun k => ((hbudget j).1 k).trans hB₀le,((hbudget j).2.1).trans hB₀le,henergyC j,hdbound j⟩
  · intro j
    exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (fun k => u j k.succ) p.q
  · exact ⟨fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos j) (w j) p.q,hVweak⟩
  · filter_upwards [hgrep] with t ht
    exact fun v => (ht v).2

end Wiener.Replacement

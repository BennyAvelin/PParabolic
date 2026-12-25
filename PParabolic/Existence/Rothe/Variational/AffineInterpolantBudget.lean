/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Variational.AffineStepDualSource
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.FiniteProfiles
public import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Source-faithful affine-step energy and dual-gap bounds for the same finite
V-chain, with its zero initial datum and actual H image. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
open Wiener
open Wiener.Replacement.Compactness
namespace Wiener.Evolution

private theorem convexOn_norm_rpow_source {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : PParabolic.Exponent) :
    ConvexOn ℝ (Set.univ : Set E) (fun x : E => ‖x‖ ^ p.val) := by
  have hn : ConvexOn ℝ (Set.univ : Set E) norm := convexOn_norm convex_univ
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  calc
    _ ≤ (a * ‖x‖ + b * ‖y‖) ^ p.val :=
      Real.rpow_le_rpow (norm_nonneg _) (by simpa only [smul_eq_mul] using hn.2 hx hy ha hb hab) p.pos.le
    _ ≤ _ := by
      simpa only [smul_eq_mul] using
        (convexOn_rpow p.one_lt.le).2 (norm_nonneg x) (norm_nonneg y) ha hb hab

private theorem integral_linear_weight_left (a h : ℝ) (hh : 0 < h) :
    (∫ x in a..a+h, (1-(x-a)/h)) = h/2 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (x-a) - (x-a)^2/(2*h))
      (1-(x-a)/h) x := by
    have hf : HasDerivAt (fun y : ℝ => y-a) 1 x := (hasDerivAt_id x).sub_const a
    convert hf.sub ((hf.pow 2).div_const (2*h)) using 1 <;> try rfl
    rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
    norm_num
    field_simp [ne_of_gt hh]
  have hi : IntervalIntegrable (fun x : ℝ => (1-(x-a)/h)) volume a (a+h) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  field_simp [ne_of_gt hh]
  ring

private theorem integral_linear_weight_right (a h : ℝ) (hh : 0 < h) :
    (∫ x in a..a+h, ((x-a)/h)) = h/2 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (x-a)^2/(2*h)) ((x-a)/h) x := by
    have hf : HasDerivAt (fun y : ℝ => y-a) 1 x := (hasDerivAt_id x).sub_const a
    convert (hf.pow 2).div_const (2*h) using 1 <;> try rfl
    rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
    norm_num
    field_simp [ne_of_gt hh]
  have hi : IntervalIntegrable (fun x : ℝ => ((x-a)/h)) volume a (a+h) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  field_simp [ne_of_gt hh]
  ring

private theorem rpow_affineProfile_le_convex_cell {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : PParabolic.Exponent) {b T : ℝ} (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (u : Fin (K+1) → E) (k : Fin K)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ t.val)
    (hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u t‖ ^ p.val ≤
      (1-(t.val-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) *
          ‖u k.castSucc‖ ^ p.val +
        ((t.val-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K) *
          ‖u k.succ‖ ^ p.val := by
  let θ := (t.val-(PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
  have hθ1 : θ ≤ 1 := by
    apply (div_le_one (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK)).mpr
    linarith only [hr, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k]
  have ha : 0 ≤ 1-θ := sub_nonneg.mpr hθ1
  have hab : (1-θ)+θ=1 := by ring
  have hc := (convexOn_norm_rpow_source (E := E) p).2
    (Set.mem_univ (u k.castSucc)) (Set.mem_univ (u k.succ))
      ha hθ0 hab
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile_eq_on_cell hbt hK u k t hl hr]
  simpa only [θ, smul_eq_mul] using hc

/-- The exact adjacent-cell V estimate: integration of the convex interpolation
weights gives coefficient `h/2`, with no larger power-convexity factor. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.integral_rpow_affineProfile_le_adjacent_sharp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : PParabolic.Exponent) {b T : ℝ}
    (hbt : b < T) {K : ℕ} (hK : 0 < K) (u : Fin (K+1) → E) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 2 *
        ∑ k : Fin K, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
  have hfi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_rpow_affineProfile p hbt hK u
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hK _ hfi]
  calc
    _ ≤ ∑ k : Fin K, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 2 *
        (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
      apply Finset.sum_le_sum
      intro k _
      let s := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
      let t := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
      let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K
      let A := ‖u k.castSucc‖ ^ p.val
      let B := ‖u k.succ‖ ^ p.val
      have hst : s.val < t.val := by
        dsimp [s,t]
        exact PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k
      have hh : 0 < h := by dsimp [h]; exact PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK
      have hts : t.val = s.val + h := by
        linarith only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hK k]
      have hAffineClosed : Continuous
          (fun r : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u r‖ ^ p.val) := by
        exact (PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK u).norm.rpow_const (fun _ => Or.inr p.pos.le)
      have hAffine : Integrable
          (fun r : PParabolic.FunctionSpaces.Evolution.Time b T => ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed r)‖ ^ p.val)
          (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
        have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ hAffineClosed
        exact hi.mono_measure Measure.restrict_le_self
      let g : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun r =>
        (1-(r.val-s.val)/h)*A + ((r.val-s.val)/h)*B
      have hgcont : Continuous g := by
        dsimp [g]
        fun_prop
      have hg : Integrable (fun r : PParabolic.FunctionSpaces.Evolution.Time b T => g (PParabolic.FunctionSpaces.Evolution.Time.toClosed r))
          (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
        have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ hgcont
        exact hi.mono_measure Measure.restrict_le_self
      have hpoint : ∀ᵐ r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed r)‖ ^ p.val ≤ g (PParabolic.FunctionSpaces.Evolution.Time.toClosed r) := by
        filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)] with r hr
        have hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc).val ≤ r.val := by
          dsimp [s] at hr
          exact hr.1.le
        have hr' : r.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ).val := by
          dsimp [t] at hr
          exact hr.2
        simpa only [g, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val, A, B, h, s] using
          Wiener.Evolution.rpow_affineProfile_le_convex_cell p hbt hK u k (PParabolic.FunctionSpaces.Evolution.Time.toClosed r) hl hr'
      have hcell := integral_mono_ae hAffine hg hpoint
      have hleft : (∫ r, (1-(r.val-s.val)/h) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = h/2 := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst.le
          (fun x : ℝ => 1-(x-s.val)/h)]
        rw [hts]
        exact Wiener.Evolution.integral_linear_weight_left s.val h hh
      have hright : (∫ r, ((r.val-s.val)/h) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = h/2 := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSliceMeasure_comp s t hst.le
          (fun x : ℝ => (x-s.val)/h)]
        rw [hts]
        exact Wiener.Evolution.integral_linear_weight_right s.val h hh
      have hleftI : Integrable (fun r : PParabolic.FunctionSpaces.Evolution.Time b T => 1-(r.val-s.val)/h)
          (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
        have hc : Continuous (fun r : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => 1-(r.val-s.val)/h) := by fun_prop
        have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ hc
        exact hi.mono_measure Measure.restrict_le_self
      have hrightI : Integrable (fun r : PParabolic.FunctionSpaces.Evolution.Time b T => (r.val-s.val)/h)
          (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
        have hc : Continuous (fun r : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => (r.val-s.val)/h) := by fun_prop
        have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ hc
        exact hi.mono_measure Measure.restrict_le_self
      have hcalc : (∫ r, g (PParabolic.FunctionSpaces.Evolution.Time.toClosed r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = h/2*(A+B) := by
        dsimp [g]
        rw [integral_add (hleftI.mul_const A) (hrightI.mul_const B),
          integral_mul_const, hleft, integral_mul_const, hright]
        ring
      calc
        _ ≤ ∫ r, g (PParabolic.FunctionSpaces.Evolution.Time.toClosed r) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hcell
        _ = h/2*(A+B) := hcalc
        _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 2 *
            (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
              simp only [A, B, h]
    _ = _ := by rw [Finset.mul_sum]

private theorem adjacent_zero_knots_le_right {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D} {K : ℕ}
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∑ k : Fin K, (‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.castSucc‖ ^ p.val +
      ‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.succ‖ ^ p.val)) ≤ 2 * ∑ k : Fin K, ‖w k‖ ^ p.val := by
  let f : Fin (K+1) → ℝ := fun i => ‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w i‖ ^ p.val
  have hzero : f 0 = 0 := by simp [f, p.pos.ne']
  have hbal : (∑ k : Fin K, f k.castSucc) + f (Fin.last K) =
      f 0 + ∑ k : Fin K, f k.succ := by
    calc
      _ = ∑ i : Fin (K+1), f i := (Fin.sum_univ_castSucc _).symm
      _ = _ := Fin.sum_univ_succ _
  have hleft : (∑ k : Fin K, f k.castSucc) ≤ ∑ k : Fin K, f k.succ := by
    rw [hzero] at hbal
    have hlast : 0 ≤ f (Fin.last K) := by
      dsimp [f]
      exact Real.rpow_nonneg (norm_nonneg _) _
    linarith
  have hsum : (∑ k : Fin K, (f k.castSucc + f k.succ)) ≤
      2 * ∑ k : Fin K, f k.succ := by
    rw [Finset.sum_add_distrib]
    linarith
  simpa only [f, PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots_succ] using hsum

/-- In the project dimensions, the energy embedding threshold is below two. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold {n : ℕ} (hn : 2 ≤ n) :
    2*(n:ℝ)/((n:ℝ)+2) < 2 := by
  have hn0 : 0 < (n:ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2
  nlinarith [hn0]

/-- Exact source budget propagation for both affine and step profiles. The one
premise below is the finite-index form of the source maximum-plus-energy bound. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.affine_interpolant_source_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 < p.val) {b T : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (C0 : ℝ) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hbudget : ∀ k : Fin (K+1),
      ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w k‖^2 +
        (∑ j : Fin K, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w j.succ -
          PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w j.castSucc‖^2) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ j : Fin K, ‖w j‖^p.val) ≤ C0) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK
        (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖^2 ≤ C0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK
        (fun k => PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w k.succ) t‖^2 ≤ C0) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖^p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C0 ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖^p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C0 ∧
    StronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    StronglyMeasurable (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w) ∧
    (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho)
      (hb := hb) (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp)
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) w) t)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb)
          (show 2*(n:ℝ)/((n:ℝ)+2) < p.val from (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp)‖ * (T-b)^(1/p.conjugate-1/2) *
          Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K*C0/3) := by
  let hpEmb : 2*(n:ℝ)/((n:ℝ)+2) < p.val :=
    (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp
  let z := PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb w
  let J := ∑ j : Fin K, ‖z j.succ-z j.castSucc‖^2
  let V := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ j : Fin K, ‖w j‖^p.val
  have hbudget' (k : Fin (K+1)) : ‖z k‖^2 + J + V ≤ C0 := by
    simpa only [z, J, V, hpEmb] using hbudget k
  have hz0 : z 0 = 0 := PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_zero hpEmb w
  have hJ0 : 0 ≤ J := by
    dsimp [J]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ V := by
    dsimp [V]
    apply mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le
    exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hbase : J+V ≤ C0 := by
    have h := hbudget' 0
    rw [hz0, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add] at h
    linarith
  have hC0 : 0 ≤ C0 := by linarith
  have hJ : J ≤ C0 := by linarith
  have hV : V ≤ C0 := by linarith
  have hH (k : Fin (K+1)) : ‖z k‖^2 ≤ C0 := by
    have h := hbudget' k
    linarith
  have hAffineH (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖^2 ≤ C0 :=
    PParabolic.Existence.Internal.Evolution.sq_norm_affineProfile_le hbt hK z hC0 hH (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hStepH (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => z k.succ) t‖^2 ≤ C0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
    exact hH (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t).succ
  have hVaff : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖^p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C0 := by
    have hsum := Wiener.Evolution.adjacent_zero_knots_le_right w
    have hsum' :
        (∑ k : Fin K, (‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.castSucc‖^p.val +
          ‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.succ‖^p.val)) ≤ 2 * ∑ k : Fin K, ‖w k‖^p.val := hsum
    calc
      _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 2 *
          ∑ k : Fin K, (‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.castSucc‖^p.val +
            ‖PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w k.succ‖^p.val) :=
        PParabolic.Existence.Internal.Evolution.integral_rpow_affineProfile_le_adjacent_sharp p hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w)
      _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k : Fin K, ‖w k‖^p.val := by
        calc
          _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K / 2 * (2 * ∑ k : Fin K, ‖w k‖^p.val) :=
            mul_le_mul_of_nonneg_left hsum' (div_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le (by norm_num))
          _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k : Fin K, ‖w k‖^p.val := by ring
      _ ≤ C0 := hV
  have hVstep : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w t‖^p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hV
  have hsource := PParabolic.Existence.Internal.Evolution.source_affine_step_exact_and_dual hn p D ho hb hp hpEmb b T hbt K hK z
  rcases hsource with ⟨_, _, _, _, _, _, hgap⟩
  have hgap' :
      (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho)
        (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt hK z t)
        ) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
          (T-b)^(1/p.conjugate-1/2) * Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K*C0/3) := by
    have hsum : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K/3*J ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K*C0/3 := by
      calc
        _ ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K/3*C0 :=
          mul_le_mul_of_nonneg_left hJ (div_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hK).le (by norm_num))
        _ = _ := by ring
    have hsqrt := Real.sqrt_le_sqrt hsum
    have hcoef : 0 ≤ ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
        (T-b)^(1/p.conjugate-1/2) :=
      mul_nonneg (norm_nonneg (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho)
        (hb := hb) hpEmb)) (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _)
    calc
      _ ≤ ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
          (T-b)^(1/p.conjugate-1/2) * Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K/3*J) := hgap
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hsqrt hcoef
  exact ⟨hAffineH, hStepH, hVaff, hVstep,
    ((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots w)).comp
      (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).stronglyMeasurable,
    PParabolic.FunctionSpaces.Internal.Evolution.stronglyMeasurable_uniformStepProfile hbt hK w, hgap'⟩

/-- The common discrete energy budget makes the affine/step dual gap vanish
as the uniform mesh tends to zero. -/
private theorem affine_interpolant_source_gap_tendsto {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 < p.val) {b T : ℝ} (hbt : b < T) (C0 : ℝ)
    (w : ∀ j : ℕ, Fin (j+1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hbudget : ∀ j : ℕ, ∀ k : Fin ((j+1)+1),
      ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j) k‖^2 +
        (∑ ℓ : Fin (j+1),
          ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j) ℓ.succ - PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j) ℓ.castSucc‖^2) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1) * (∑ ℓ : Fin (j+1), ‖w j ℓ‖^p.val) ≤ C0) :
    Tendsto (fun j : ℕ =>
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp)
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j)) t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let hpEmb := (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp
  have hmesh := PParabolic.Existence.Internal.Evolution.tendsto_uniformStep_succ b T
  have hscale : Tendsto
      (fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1) * C0 / 3) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (hmesh.mul_const C0).div_const 3
  have hroot : Tendsto
      (fun j : ℕ => Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1) * C0 / 3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hscale
  have hupper : Tendsto (fun j : ℕ =>
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
        (T-b)^(1/p.conjugate-1/2) * Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1)*C0/3))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      hroot.const_mul (‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
        (T-b)^(1/p.conjugate-1/2))
  have hq : p.dual.q ≤ 2 := by
    rw [PParabolic.Exponent.dual_q, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    change p.val / (p.val-1) ≤ 2
    apply (div_le_iff₀ (by linarith only [hp])).mpr
    linarith only [hp]
  have hmem (j : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
      (hn := hn) (ho := ho) (hb := hb) hpEmb
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hbase := PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) 2
    have htwo : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j)
            (fun k => PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j) k.succ) t))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb).comp_memLp' hbase
    have htwo' : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply, PParabolic.Existence.Internal.Evolution.eulerHStepProfile] using htwo
    exact htwo'.mono_exponent hq
  have hgap (j : ℕ) :
      (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
        ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
          (T-b)^(1/p.conjugate-1/2) * Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j+1)*C0/3) := by
    exact (PParabolic.Existence.Internal.Evolution.affine_interpolant_source_bounds hn p ho hb hp hbt (Nat.succ_pos j)
      C0 (w j) (hbudget j)).2.2.2.2.2.2
  have hreal : Tendsto (fun j : ℕ =>
      (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) hgap hupper
  have hrealENN : Tendsto (fun j : ℕ => ENNReal.ofReal
      ((eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  have heq (j : ℕ) : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
      (hn := hn) (ho := ho) (hb := hb) hpEmb
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ENNReal.ofReal ((eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb)
          hpEmb (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
            PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal) :=
    (ENNReal.ofReal_toReal (hmem j).eLpNorm_ne_top).symm
  have heqfun : (fun j : ℕ => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
      (hn := hn) (ho := ho) (hb := hb) hpEmb
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      (fun j : ℕ => ENNReal.ofReal ((eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t))
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal)) := funext heq
  rw [heqfun]
  exact hrealENN

/-- For any family of positive uniform mesh counts whose actual mesh tends to
zero, the common source budget forces ENNReal Lp-prime convergence of the gap. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.affine_interpolant_source_gap_tendsto_arbitrary_uniform_counts
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hp : 2 < p.val)
    {b T : ℝ} (hbt : b < T) (C0 : ℝ) (K : ℕ → ℕ)
    (hK : ∀ j, 0 < K j)
    (w : ∀ j : ℕ, Fin (K j) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hbudget : ∀ j : ℕ, ∀ k : Fin (K j + 1),
      ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j) k‖ ^ 2 +
        (∑ ℓ : Fin (K j),
          ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j) ℓ.succ -
            PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j) ℓ.castSucc‖ ^ 2) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j) * (∑ ℓ : Fin (K j), ‖w j ℓ‖ ^ p.val) ≤ C0)
    (hmesh : Tendsto (fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb)
        ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp)
        (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j)
          (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (hK j)
            (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots ((PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp) (w j)) t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let hpEmb := (PParabolic.Existence.Internal.Evolution.spatial_embedding_threshold hn).trans hp
  let gap : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun j t =>
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb
      (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hK j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (hK j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) t)
  change Tendsto (fun j : ℕ => eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    atTop (𝓝 0)
  have hscale : Tendsto (fun j : ℕ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j) * C0 / 3)
      atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (hmesh.mul_const C0).div_const 3
  have hroot : Tendsto (fun j : ℕ => Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j) * C0 / 3))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hscale
  have hupper : Tendsto (fun j : ℕ =>
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
        (T - b) ^ (1 / p.conjugate - 1 / 2) *
          Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j) * C0 / 3)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      hroot.const_mul (‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
        (T - b) ^ (1 / p.conjugate - 1 / 2))
  have hq : p.dual.q ≤ 2 := by
    rw [PParabolic.Exponent.dual_q, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    change p.val / (p.val - 1) ≤ 2
    apply (div_le_iff₀ (by linarith only [hp])).mpr
    linarith only [hp]
  have hmem (j : ℕ) : MemLp (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hbase := PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt (hK j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) 2
    have htwo : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
        (hn := hn) (ho := ho) (hb := hb) hpEmb
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (hK j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hK j)
            (fun k => PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hpEmb (w j) k.succ) t))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb).comp_memLp' hbase
    have htwo' : MemLp (gap j) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      simpa only [gap, PParabolic.FunctionSpaces.Internal.Evolution.affinePath_apply, PParabolic.Existence.Internal.Evolution.eulerHStepProfile] using htwo
    exact htwo'.mono_exponent hq
  have hgap (j : ℕ) : (eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ≤
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hpEmb‖ *
        (T - b) ^ (1 / p.conjugate - 1 / 2) *
          Real.sqrt (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (K j) * C0 / 3) := by
    exact (PParabolic.Existence.Internal.Evolution.affine_interpolant_source_bounds hn p ho hb hp hbt (hK j)
      C0 (w j) (hbudget j)).2.2.2.2.2.2
  have hreal : Tendsto (fun j : ℕ => (eLpNorm (gap j) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) hgap hupper
  have hrealENN : Tendsto (fun j : ℕ => ENNReal.ofReal
      ((eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  have heq (j : ℕ) : eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ENNReal.ofReal ((eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal) :=
    (ENNReal.ofReal_toReal (hmem j).eLpNorm_ne_top).symm
  have heqfun : (fun j : ℕ => eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      (fun j : ℕ => ENNReal.ofReal
        ((eLpNorm (gap j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal)) := funext heq
  rw [heqfun]
  exact hrealENN

end Wiener.Evolution
end

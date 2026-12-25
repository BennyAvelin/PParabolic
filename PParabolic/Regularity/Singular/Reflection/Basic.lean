/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Reflected-cap geometry for the energy reflection argument.

This module alone makes no PDE comparison assertion. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace Wiener.LocalEnergy.Singular

/-- The exponent range for singular positivity implies the L² energy embedding
condition. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) :
    2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
      2 * (n : ℝ) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  exact hfrac.trans hpLow


/-- Affine reflection in the plane with normal e and offset a; geometric lemmas assume unit normal. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection {n : ℕ} (e : PParabolic.HilbertVec n) (a : ℝ) (x : PParabolic.Space n) : PParabolic.Space n :=
  (PParabolic.HilbertVec.ofVec x - (2 * (inner ℝ (PParabolic.HilbertVec.ofVec x) e - a)) • e).toVec

/-- The open outer cap in the original Euclidean ball. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap {n : ℕ} (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) : Set (PParabolic.Space n) :=
  PParabolic.euclideanBall (6*R) ∩ {x | a < inner ℝ (PParabolic.HilbertVec.ofVec x) e}

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_subset_ball
    {n : ℕ} (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a ⊆
      PParabolic.euclideanBall (6 * R) :=
  Set.inter_subset_left

private theorem planeReflection_inner {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (x : PParabolic.Space n) :
    inner ℝ (PParabolic.HilbertVec.ofVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) e =
      2*a - inner ℝ (PParabolic.HilbertVec.ofVec x) e := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) : Function.Involutive (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) := by
  intro x
  apply (PParabolic.HilbertVec.linearEquivVec n).symm.injective
  change PParabolic.HilbertVec.ofVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) = PParabolic.HilbertVec.ofVec x
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec, Wiener.LocalEnergy.Singular.planeReflection_inner e he]
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec]
  module

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_length_sq {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (x : PParabolic.Space n) :
    PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)^2 = PParabolic.spatialLength x^2 -
      4*a*(inner ℝ (PParabolic.HilbertVec.ofVec x) e-a) := by
  simp only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec,
    norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he]
  ring

private theorem planeReflection_length_le {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    {a : ℝ} (ha : 0 ≤ a) {x : PParabolic.Space n} (hx : a ≤ inner ℝ (PParabolic.HilbertVec.ofVec x) e) :
    PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) ≤ PParabolic.spatialLength x := by
  have hsq := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_length_sq e he a x
  have hprod : 0 ≤ 4*a*(inner ℝ (PParabolic.HilbertVec.ofVec x) e-a) :=
    mul_nonneg (mul_nonneg (by norm_num) ha) (sub_nonneg.mpr hx)
  have hn1 : 0 ≤ PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have hn2 : 0 ≤ PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  nlinarith only [hsq, hprod, hn1, hn2]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball {n : ℕ} {R a : ℝ} (hR : 0 < R)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    {x : PParabolic.Space n} (hx : x ∈ PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x ∈ PParabolic.euclideanBall (6*R) :=
  (Wiener.LocalEnergy.Singular.planeReflection_length_le e he (hR.le.trans ha) hx.2.le).trans_lt hx.1

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_disjoint_inner {n : ℕ} {R a : ℝ}
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a) :
    Disjoint (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) (PParabolic.euclideanBall R) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi := real_inner_le_norm (PParabolic.HilbertVec.ofVec x) e
  rw [he, mul_one, ← PParabolic.Analysis.spatialLength_eq_norm] at hi
  exact (not_lt_of_ge (ha.trans (hx.2.le.trans hi))) hy

end Wiener.LocalEnergy.Singular

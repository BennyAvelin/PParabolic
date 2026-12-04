/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Geometry
public import PParabolic.Regularity.Moser.Cutoff.Transition
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import Mathlib.Analysis.InnerProductSpace.Calculus
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Smooth physical ball cutoffs with a radius-gap derivative bound. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare {n : ℕ} (x : PParabolic.Space n) : ℝ := ‖PParabolic.HilbertVec.ofVec x‖ ^ 2

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff {n : ℕ} (r R : ℝ) (x : PParabolic.Space n) : ℝ :=
  1 - Real.smoothTransition ((PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x - r ^ 2) / (((r + R) / 2) ^ 2 - r ^ 2))

private theorem contDiff_spatialSquare (n : ℕ) : ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare (n := n)) :=
  (PParabolic.HilbertVec.ofVecL n).contDiff.norm_sq ℝ

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff (n : ℕ) (r R : ℝ) :
    ContDiff ℝ ∞ (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((Wiener.LocalEnergy.Moser.contDiff_spatialSquare n).sub contDiff_const).div_const _))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds {n : ℕ} (r R : ℝ) (x : PParabolic.Space n) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x ∧ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one {n : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    {x : PParabolic.Space n} (hx : PParabolic.spatialLength x ≤ r) : PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x = 1 := by
  have hmid : 0 ≤ ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  have hlen : 0 ≤ PParabolic.spatialLength x := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
  have hx2 : PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x ≤ r ^ 2 := by
    change ‖PParabolic.HilbertVec.ofVec x‖ ^ 2 ≤ _
    rw [← PParabolic.Analysis.spatialLength_eq_norm]
    exact sq_le_sq₀ hlen hr |>.mpr hx
  have hz := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx2) hmid)
  exact sub_eq_self.mpr hz

private theorem spatialCutoff_zero {n : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    {x : PParabolic.Space n} (hx : (r + R) / 2 ≤ PParabolic.spatialLength x) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R x = 0 := by
  have hmid : 0 < ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  have hx2 : ((r + R) / 2) ^ 2 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x := by
    change _ ≤ ‖PParabolic.HilbertVec.ofVec x‖ ^ 2
    rw [← PParabolic.Analysis.spatialLength_eq_norm]
    nlinarith
  unfold PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff
  rw [Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hmid).mpr (by linarith only [hx2]))]
  exact sub_self 1

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset_midpoint {n : ℕ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : r < R) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) ⊆ {x | PParabolic.spatialLength x ≤ (r + R) / 2} := by
  have hc : Continuous (PParabolic.spatialLength (n := n)) := by
    change Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  apply closure_minimal _ (isClosed_Iic.preimage hc)
  intro x hx
  exact le_of_lt (lt_of_not_ge (fun h => hx (Wiener.LocalEnergy.Moser.spatialCutoff_zero hr hR h)))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset {n : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) ⊆ PParabolic.euclideanBall R := by
  intro x hx
  exact lt_of_le_of_lt (PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset_midpoint hr hR hx)
    (show (r + R) / 2 < R by linarith only [hR])

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff {n : ℕ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : r < R) : HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff (n := n) r R) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    ((PParabolic.Analysis.isBounded_euclideanBall R).subset (PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset hr hR))

private theorem fderiv_spatialSquare_basis {n : ℕ} (x : PParabolic.Space n) (i : Fin n) :
    fderiv ℝ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x (PParabolic.FunctionSpaces.Internal.basisVec i) = 2 * x i := by
  have h := ((PParabolic.HilbertVec.ofVecL n).hasFDerivAt (x := x)).norm_sq
  rw [show fderiv ℝ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x = _ from h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    PParabolic.HilbertVec.ofVecL_apply, innerSL_apply_apply]
  rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  simp only [PParabolic.Analysis.Internal.spatialPairing, PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, two_smul, two_mul]

private theorem smoothSpatialGradient_spatialCutoff {n : ℕ} (r R : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) x =
      (-2 * deriv Real.smoothTransition
        ((PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x - r ^ 2) / (((r + R) / 2) ^ 2 - r ^ 2)) /
        (((r + R) / 2) ^ 2 - r ^ 2)) • PParabolic.HilbertVec.ofVec x := by
  let D := ((r + R) / 2) ^ 2 - r ^ 2
  let u : PParabolic.Space n → ℝ := fun y => (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare y - r ^ 2) / D
  have hu := (((contDiff_spatialSquare n).differentiable (by norm_num)).differentiableAt
    (x := x)).hasFDerivAt.sub_const (r ^ 2)
  have huv : HasFDerivAt u (D⁻¹ • fderiv ℝ PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x) x := by
    simpa only [u, div_eq_mul_inv] using hu.mul_const D⁻¹
  have hT := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
    (by norm_num) (u x)).hasDerivAt
  have h := (hT.comp_hasFDerivAt x huv).const_sub 1
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [show fderiv ℝ (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) x = _ from h.fderiv]
  simp only [neg_apply, smul_apply,
    smul_eq_mul, PiLp.smul_apply]
  rw [fderiv_spatialSquare_basis]
  change -(deriv Real.smoothTransition (u x) * (D⁻¹ * (2 * x i))) = _
  dsimp only [u, D]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le {n : ℕ} {K r R : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ K)
    (hr : 0 ≤ r) (hR : r < R) (x : PParabolic.Space n) :
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) x‖ ≤ 8 * K / (R - r) := by
  let m := (r + R) / 2
  let D := m ^ 2 - r ^ 2
  let u := (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x - r ^ 2) / D
  have hm : 0 < m := by dsimp [m]; linarith only [hr, hR]
  have hD : 0 < D := by dsimp [D, m]; nlinarith only [hr, hR]
  have hg : 0 < R - r := sub_pos.mpr hR
  rw [Wiener.LocalEnergy.Moser.smoothSpatialGradient_spatialCutoff]
  change ‖(-2 * deriv Real.smoothTransition u / D) • PParabolic.HilbertVec.ofVec x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hD, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases hx : ‖PParabolic.HilbertVec.ofVec x‖ ≤ m
  · calc
      _ ≤ (2 * K / D) * m := mul_le_mul
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hK u) (by norm_num))
          hD.le) hx (norm_nonneg _) (div_nonneg (by positivity) hD.le)
      _ ≤ 8 * K / (R - r) := by
        apply (le_div_iff₀ hg).mpr
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        apply (div_le_iff₀ hD).mpr
        have hbase : 2 * m * (R - r) ≤ 8 * D := by
          dsimp [D, m]
          nlinarith only [mul_nonneg hr (sub_nonneg.mpr hR.le), sq_nonneg (R - r)]
        nlinarith only [mul_le_mul_of_nonneg_left hbase hK0]
  · have hx' : m < ‖PParabolic.HilbertVec.ofVec x‖ := lt_of_not_ge hx
    have hu : 1 < u := by
      apply (lt_div_iff₀ hD).mpr
      change 1 * D < PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare x - r ^ 2
      dsimp only [D, PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialSquare]
      nlinarith only [hx', hm]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_smoothTransition_eq_zero_of_one_lt hu, abs_zero, mul_zero, zero_div, zero_mul]
    exact div_nonneg (mul_nonneg (by norm_num) hK0) hg.le

end Wiener.LocalEnergy.Moser

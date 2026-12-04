/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2


/-! Coordinate space and its distinct Euclidean Hilbert realization. -/

@[expose] public section

namespace Wiener

/-- Spatial coordinates. Their default norm is the maximum norm. -/
abbrev _root_.PParabolic.Space (n : ℕ) := Fin n → ℝ

/-- The Euclidean realization of the same finite set of coordinates. -/
abbrev _root_.PParabolic.HilbertVec (n : ℕ) := PiLp 2 (fun _ : Fin n => ℝ)

namespace HilbertVec

/-- Promote coordinates to the Euclidean Hilbert carrier. -/
abbrev _root_.PParabolic.HilbertVec.ofVec {n : ℕ} (x : PParabolic.Space n) : PParabolic.HilbertVec n := WithLp.toLp 2 x

/-- Read the coordinates of a Euclidean vector. -/
abbrev _root_.PParabolic.HilbertVec.toVec {n : ℕ} (x : PParabolic.HilbertVec n) : PParabolic.Space n := fun i => x i

@[simp] theorem _root_.PParabolic.HilbertVec.toVec_ofVec {n : ℕ} (x : PParabolic.Space n) : (PParabolic.HilbertVec.ofVec x).toVec = x := by
  funext i
  exact PiLp.toLp_apply 2 (fun _ : Fin n => ℝ) x i

@[simp] theorem _root_.PParabolic.HilbertVec.ofVec_toVec {n : ℕ} (x : PParabolic.HilbertVec n) : PParabolic.HilbertVec.ofVec x.toVec = x := by
  apply PiLp.ext
  intro i
  rfl

/-- Algebraic identification; the two default norms are different. -/
def _root_.PParabolic.HilbertVec.linearEquivVec (n : ℕ) : PParabolic.HilbertVec n ≃ₗ[ℝ] PParabolic.Space n where
  toFun := PParabolic.HilbertVec.toVec
  invFun := PParabolic.HilbertVec.ofVec
  left_inv := PParabolic.HilbertVec.ofVec_toVec
  right_inv := PParabolic.HilbertVec.toVec_ofVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensional continuity of the coordinate identification. -/
noncomputable def _root_.PParabolic.HilbertVec.continuousLinearEquivVec (n : ℕ) : PParabolic.HilbertVec n ≃L[ℝ] PParabolic.Space n :=
  (PParabolic.HilbertVec.linearEquivVec n).toContinuousLinearEquiv

/-- Continuous promotion used to transfer coordinate Lp membership. -/
noncomputable abbrev _root_.PParabolic.HilbertVec.ofVecL (n : ℕ) : PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n :=
  (PParabolic.HilbertVec.continuousLinearEquivVec n).symm.toContinuousLinearMap

@[simp] theorem _root_.PParabolic.HilbertVec.ofVecL_apply {n : ℕ} (x : PParabolic.Space n) : PParabolic.HilbertVec.ofVecL n x = PParabolic.HilbertVec.ofVec x := rfl

/-- The Hilbert norm is the Euclidean length of the coordinates. -/
theorem _root_.PParabolic.HilbertVec.norm_sq_eq_sum_sq {n : ℕ} (x : PParabolic.HilbertVec n) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n => ℝ) x

end HilbertVec

/-- The Euclidean spatial length used by the PDE flux and energy. -/
noncomputable def _root_.PParabolic.spatialLength {n : ℕ} (x : PParabolic.Space n) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- Coordinate form of Euclidean pairing, independent of the default Pi norm. -/
def _root_.PParabolic.Analysis.Internal.spatialPairing {n : ℕ} (x y : PParabolic.Space n) : ℝ := ∑ i, x i * y i

theorem _root_.PParabolic.Analysis.spatialLength_eq_norm {n : ℕ} (x : PParabolic.Space n) :
    PParabolic.spatialLength x = ‖PParabolic.HilbertVec.ofVec x‖ := by
  rw [PParabolic.spatialLength, ← PParabolic.HilbertVec.norm_sq_eq_sum_sq]
  exact Real.sqrt_sq (norm_nonneg _)

theorem _root_.PParabolic.Analysis.Internal.spatialPairing_eq_inner {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.Analysis.Internal.spatialPairing x y = inner ℝ (PParabolic.HilbertVec.ofVec x) (PParabolic.HilbertVec.ofVec y) := by
  rw [PiLp.inner_apply]
  simp only [PParabolic.Analysis.Internal.spatialPairing, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The square of Euclidean spatial length is the sum of the coordinate
squares. -/
theorem _root_.PParabolic.Analysis.spatialLength_sq {n : ℕ} (x : PParabolic.Space n) :
    PParabolic.spatialLength x ^ 2 = ∑ i, x i ^ 2 := by
  rw [PParabolic.spatialLength, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- Promoting the zero coordinate vector gives the zero Hilbert vector. -/
theorem _root_.PParabolic.HilbertVec.ofVec_zero {n : ℕ} :
    PParabolic.HilbertVec.ofVec (fun _ : Fin n => (0 : ℝ)) = 0 := by
  rw [← PParabolic.HilbertVec.ofVecL_apply]
  exact map_zero (PParabolic.HilbertVec.ofVecL n)

/-- Euclidean spatial length is homogeneous under real scalar multiplication. -/
theorem _root_.PParabolic.Analysis.spatialLength_smul {n : ℕ}
    (c : ℝ) (x : PParabolic.Space n) :
    PParabolic.spatialLength (c • x) = |c| * PParabolic.spatialLength x := by
  calc
    PParabolic.spatialLength (c • x) =
        ‖PParabolic.HilbertVec.ofVecL n (c • x)‖ := by
      rw [PParabolic.HilbertVec.ofVecL_apply, PParabolic.Analysis.spatialLength_eq_norm]
    _ = ‖c • PParabolic.HilbertVec.ofVecL n x‖ := by rw [map_smul]
    _ = |c| * PParabolic.spatialLength x := by
      rw [norm_smul, Real.norm_eq_abs, PParabolic.HilbertVec.ofVecL_apply,
        PParabolic.Analysis.spatialLength_eq_norm]

/-- Euclidean spatial length is continuous on the coordinate space. -/
theorem _root_.PParabolic.Analysis.continuous_spatialLength {n : ℕ} :
    Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  have he : PParabolic.spatialLength =
      fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVecL n x‖ := by
    funext x
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    simp only [PParabolic.HilbertVec.ofVecL_apply]
  rw [he]
  exact (PParabolic.HilbertVec.ofVecL n).continuous.norm

end Wiener

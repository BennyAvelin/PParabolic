/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Orthogonal and affine reflection on the actual Euclidean Lebesgue carriers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace Wiener.LocalEnergy.Singular

/-- The orthogonal linear part of reflection with unit normal e. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) :
    PParabolic.HilbertVec n ≃ₗᵢ[ℝ] PParabolic.HilbertVec n where
  toFun x := x - (2*inner ℝ x e) • e
  invFun x := x - (2*inner ℝ x e) • e
  left_inv x := by
    have hi := congrArg PParabolic.HilbertVec.ofVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he 0 x.toVec)
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec, sub_zero] using hi
  right_inv x := by
    have hi := congrArg PParabolic.HilbertVec.ofVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he 0 x.toVec)
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec, sub_zero] using hi
  map_add' x y := by
    simp only [inner_add_left]
    module
  map_smul' r x := by
    simp only [real_inner_smul_left, RingHom.id_apply]
    module
  norm_map' x := by
    change ‖x - (2*inner ℝ x e) • e‖ = ‖x‖
    have hi := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_length_sq e he 0 x.toVec
    simp only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec,
      sub_zero, mul_zero, zero_mul] at hi
    nlinarith only [hi, norm_nonneg (x - (2*inner ℝ x e) • e), norm_nonneg x]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_eq_affine {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (x : PParabolic.Space n) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x =
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.HilbertVec.ofVec x)) + (2*a) • e).toVec := by
  apply (PParabolic.HilbertVec.linearEquivVec n).symm.injective
  change PParabolic.HilbertVec.ofVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) = _
  change PParabolic.HilbertVec.ofVec (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) =
    PParabolic.HilbertVec.ofVec (((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.HilbertVec.ofVec x)) + (2*a) • e).toVec)
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec, PParabolic.HilbertVec.ofVec_toVec]
  change PParabolic.HilbertVec.ofVec x - (2*(inner ℝ (PParabolic.HilbertVec.ofVec x) e-a)) • e =
    (PParabolic.HilbertVec.ofVec x - (2*inner ℝ (PParabolic.HilbertVec.ofVec x) e) • e) + (2*a) • e
  module

/-- Affine hyperplane reflection preserves coordinate Lebesgue volume. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection {n : ℕ} (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (a : ℝ) :
    MeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a) volume volume := by
  have hhilbert := (measurePreserving_add_right (volume : Measure (PParabolic.HilbertVec n)) ((2*a) • e)).comp
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).measurePreserving
  have h : MeasurePreserving
      (fun x : PParabolic.Space n => ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.HilbertVec.ofVec x)) + (2*a) • e).toVec)
      (volume : Measure (PParabolic.Space n)) volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp
      (hhilbert.comp (PiLp.volume_preserving_toLp (Fin n)))
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a =
      (fun x : PParabolic.Space n => ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (PParabolic.HilbertVec.ofVec x)) + (2*a) • e).toVec) :=
    funext (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_eq_affine e he a)
  rw [heq]
  exact h

end Wiener.LocalEnergy.Singular

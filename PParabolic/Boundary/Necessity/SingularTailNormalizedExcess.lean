/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IntrinsicRadiusRatio
public import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Wiener MeasureTheory Set
open Wiener.LocalEnergy.Upper.Continuous.Degenerate
namespace Wiener.Necessity

private theorem normalize_algebra (n : ℕ) (β V C0 b r R M : ℝ)
    (hβ : 0 < β) (hV : 0 < V) (hC : 0 < C0) (hb : 0 < b)
    (hr : 0 < r) (hR : 0 < R) (hratio : β*r ≤ R)
    (hM : M ≤ C0*b*r^n) :
    M / (R^n*V) ≤ (C0/(β^n*V))*b := by
  have hpow : (β*r)^n ≤ R^n := pow_le_pow_left₀ (mul_nonneg hβ.le hr.le) hratio n
  have hpow' : β^n*r^n ≤ R^n := by simpa only [mul_pow] using hpow
  have haux : r^n ≤ (β^n)⁻¹ * R^n := (le_inv_mul_iff₀ (pow_pos hβ n)).2 hpow'
  apply (div_le_iff₀ (mul_pos (pow_pos hR n) hV)).2
  calc
    M ≤ C0*b*r^n := hM
    _ ≤ C0*b*((β^n)⁻¹*R^n) := mul_le_mul_of_nonneg_left haux (mul_nonneg hC.le hb.le)
    _ = (C0/(β^n*V))*b*(R^n*V) := by
      field_simp [ne_of_gt (pow_pos hβ n), ne_of_gt hV]

private theorem volume_ball_pos {n : ℕ} : 0 < (volume (PParabolic.euclideanBall (n := n) 1)).toReal := by
  simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<1)

private theorem volume_ball_formula {n : ℕ} (r : ℝ) (hr : 0 < r) :
    (volume (PParabolic.euclideanBall (n := n) r)).toReal = r^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal := by
  simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal (0 : PParabolic.Space n) hr

/-- Normalize a source excess bound using the lower intrinsic radius ratio. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_bound {n : ℕ} (base : ℤ)
    (p C0 : ℝ) (hp : 0 < p) (hp2 : p < 2) (hC0 : 0 < C0)
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
    (hratio : ∀ j, (2:ℝ)^(-1/(2*(2-p)))*b j ≤ b (j+1) ∧
      b (j+1) ≤ ((2:ℝ)^(-1/(2*(2-p))))⁻¹*b j) :
    let β : ℝ := (2:ℝ)^(-3/(2*p))
    let V : ℝ := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
    let C : ℝ := C0 / (β^n * V)
    let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p (b j) (base+j)
    0 < C ∧ ∀ j (M : ℝ), M ≤ C0 * b j * r j ^ n →
      M / (volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ C * b j := by
  let β : ℝ := (2:ℝ)^(-3/(2*p))
  let V : ℝ := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  let C : ℝ := C0 / (β^n * V)
  let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p (b j) (base+j)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hV : 0 < V := Wiener.Necessity.volume_ball_pos
  have hC : 0 < C := div_pos hC0 (mul_pos (pow_pos hβ _) hV)
  refine ⟨hC, ?_⟩
  intro j M hM
  have hr : 0 < r j := PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b j) (base+j) (hb j)
  have hrs : 0 < r (j+1) := PParabolic.Capacity.Necessity.intrinsicRadius_pos p (b (j+1)) (base+((j+1 : ℕ):ℤ)) (hb (j+1))
  have hratio' := (PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds base p hp hp2 b hb hratio).1 j |>.1
  have hle : β * r j ≤ r (j+1) := (le_div_iff₀ hr).mp (by simpa only [r, β, Nat.cast_add, Nat.cast_one] using hratio')
  have hvol : (volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal = (r (j+1))^n * V := by
    exact Wiener.Necessity.volume_ball_formula _ hrs
  rw [hvol]
  exact Wiener.Necessity.normalize_algebra n β V C0 (b j) (r j) (r (j+1)) M hβ hV hC0 (hb j) hr hrs hle hM
/-- A small total regularized tail makes each normalized excess small. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_strict {n : ℕ} (base : ℤ)
    (p C0 : ℝ) (hp : 0 < p) (hp2 : p < 2) (hC0 : 0 < C0)
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
    (hratio : ∀ j, (2:ℝ)^(-1/(2*(2-p)))*b j ≤ b (j+1) ∧
      b (j+1) ≤ ((2:ℝ)^(-1/(2*(2-p))))⁻¹*b j)
    (hs : Summable b) (ε a : ℝ) :
    let β : ℝ := (2:ℝ)^(-3/(2*p))
    let V : ℝ := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
    let C : ℝ := C0 / (β^n * V)
    let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p (b j) (base+j)
    C * (∑' j, b j) < ε*a/2 →
    ∀ j (M : ℝ), M ≤ C0 * b j * r j ^ n →
      M / (volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2 := by
  have h := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_bound (n := n) base p C0 hp hp2 hC0 b hb hratio
  dsimp only
  intro hsmall j M hM
  have hj := hs.le_tsum j (fun k _ => (hb k).le)
  have hmul := mul_le_mul_of_nonneg_left hj h.1.le
  exact (h.2 j M hM).trans_lt (hmul.trans_lt hsmall)

end Wiener.Necessity
end

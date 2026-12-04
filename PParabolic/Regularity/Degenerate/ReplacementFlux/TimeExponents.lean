/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- All three actual time-moment primitives have positive exponents. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_moment_time_exponents (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    let lambda := (n:ℝ)*(p.val-2)+p.val
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    0 < lambda ∧
      gamma-(n:ℝ)*beta/lambda = p.val/(2*(p.val-1)*lambda) ∧
      1+gamma-(n:ℝ)*(p.val-2+beta)/lambda = gamma-(n:ℝ)*beta/lambda+p.val/lambda ∧
      1/2-(n:ℝ)*(p.val-2)/(2*lambda) = p.val/(2*lambda) ∧
      0 < gamma-(n:ℝ)*beta/lambda ∧
      0 < 1+gamma-(n:ℝ)*(p.val-2+beta)/lambda ∧
      0 < 1/2-(n:ℝ)*(p.val-2)/(2*lambda) := by
  dsimp only
  let L := (n:ℝ)*(p.val-2)+p.val
  have hL : 0 < L := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  have h1 : 0 < p.val-1 := by linarith
  have e1 : 1/(2*(p.val-1))-(n:ℝ)*((p.val-2)/(2*(p.val-1)))/L = p.val/(2*(p.val-1)*L) := by
    field_simp [h1.ne',hL.ne']
    dsimp only [L]
    ring
  have e2 : 1+1/(2*(p.val-1))-(n:ℝ)*(p.val-2+(p.val-2)/(2*(p.val-1)))/L =
      1/(2*(p.val-1))-(n:ℝ)*((p.val-2)/(2*(p.val-1)))/L+p.val/L := by
    field_simp [h1.ne',hL.ne']
    dsimp only [L]
    ring
  have e3 : 1/2-(n:ℝ)*(p.val-2)/(2*L) = p.val/(2*L) := by
    field_simp [hL.ne']
    dsimp only [L]
    ring
  exact ⟨hL,e1,e2,e3,by rw [e1]; positivity,
    by rw [e2,e1]; positivity,by rw [e3]; positivity⟩

/-- Exact ratio of the actual spatial-cutoff error monomial to the principal
moment monomial. The regularized source mass and duration remain positive. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_cutoff_error_monomial (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R D S : ℝ) (_hR : 0 < R) (hD : 0 < D) (hS : 0 < S) :
    let L := (n:ℝ)*(p.val-2)+p.val
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    R^(-p.val)*S^(1+p.val*(p.val-2+beta)/L)*D^(1+gamma-(n:ℝ)*(p.val-2+beta)/L) =
      (S^(1+p.val*beta/L)*D^(gamma-(n:ℝ)*beta/L))*(R^(-p.val)*(D*S^(p.val-2))^(p.val/L)) := by
  dsimp only
  let L := (n:ℝ)*(p.val-2)+p.val
  let beta := (p.val-2)/(2*(p.val-1))
  let gamma := 1/(2*(p.val-1))
  have ee := (PParabolic.Regularity.Internal.Necessity.homogeneous_moment_time_exponents n p hp).2.2.1
  have heS : S^(1+p.val*beta/L)*S^((p.val-2)*(p.val/L)) = S^(1+p.val*(p.val-2+beta)/L) := by
    rw [← Real.rpow_add hS]
    congr 1
    ring
  have heD : D^(gamma-(n:ℝ)*beta/L)*D^(p.val/L) = D^(1+gamma-(n:ℝ)*(p.val-2+beta)/L) := by
    rw [← Real.rpow_add hD]
    exact congrArg (fun x : ℝ => D^x) ee.symm
  symm
  rw [Real.mul_rpow hD.le (Real.rpow_nonneg hS.le _),← Real.rpow_mul hS.le]
  calc
    _ = R^(-p.val)*(S^(1+p.val*beta/L)*S^((p.val-2)*(p.val/L)))*
        (D^(gamma-(n:ℝ)*beta/L)*D^(p.val/L)) := by ring
    _ = _ := by rw [heS,heD]
end Wiener.Necessity

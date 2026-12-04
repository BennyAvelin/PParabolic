/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- Quantitative Holder combines the actual two nonnegative moment integrals
at exactly the source mass and duration powers. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_flux_of_moment_bounds (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D S C1 C2 J1 J2 F : ℝ) (hD : 0 < D) (hS : 0 < S)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hJ1 : 0 ≤ J1) (hJ2 : 0 ≤ J2)
    (h1 : J1 ≤ C1*S^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*D^(p.val/(2*((n:ℝ)*(p.val-2)+p.val))))
    (h2 : J2 ≤ C2*S^(1+p.val*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val))*D^(1/(2*(p.val-1))-(n:ℝ)*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val)))
    (hF : F ≤ J1^(1/p.val)*J2^((p.val-1)/p.val)) :
    F ≤ (C1^(1/p.val)*C2^((p.val-1)/p.val))*D^(1/((n:ℝ)*(p.val-2)+p.val))*S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  have H1 := Real.rpow_le_rpow hJ1 h1 (div_nonneg zero_le_one p.pos.le)
  have H2 := Real.rpow_le_rpow hJ2 h2 (div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le)
  apply hF.trans
  calc
    _ ≤ (C1*S^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*D^(p.val/(2*((n:ℝ)*(p.val-2)+p.val))))^(1/p.val)*
        (C2*S^(1+p.val*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val))*D^(1/(2*(p.val-1))-(n:ℝ)*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val)))^((p.val-1)/p.val) :=
      mul_le_mul H1 H2 (Real.rpow_nonneg hJ2 _) (Real.rpow_nonneg (mul_nonneg (mul_nonneg hC1 (Real.rpow_nonneg hS.le _)) (Real.rpow_nonneg hD.le _)) _)
    _ = _ := by
      simp only [mul_assoc]
      rw [Real.mul_rpow hC1 (mul_nonneg (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hD.le _)),
        Real.mul_rpow hC2 (mul_nonneg (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hD.le _))]
      have H := PParabolic.Regularity.Internal.Necessity.homogeneous_flux_holder_monomials n p hp D S hD hS
      calc
        _ = (C1^(1/p.val)*C2^((p.val-1)/p.val))*
          ((S^(1+p.val*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val))*D^(1/(2*(p.val-1))-(n:ℝ)*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val)))^((p.val-1)/p.val)*
           (S^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*D^(p.val/(2*((n:ℝ)*(p.val-2)+p.val))))^(1/p.val)) := by ring
        _ = _ := by rw [H]; ring
end Wiener.Necessity

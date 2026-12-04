/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.Absorption
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! Young absorption of the local gain estimate, with mass exponent `p`. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Upper.Degenerate
open Wiener.LocalEnergy.Moser

/-- Young absorption of the exact L1 gain. Constants precede every solution
moment; the mass exponent is p and the gap exponent is p^2/theta. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_gain_absorption_constant {p theta K V : ℝ}
    (hp : 0 < p) (htheta : 0 < theta) (hK : 0 < K) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧ ∀ A X Y gap : ℝ,
      0 ≤ A → 0 ≤ Y → 0 < gap →
      X ≤ V*(K*A^theta*gap^(-p)*Y)^(p/(p+theta)) →
      X ≤ (1/2:ℝ)*Y+C*gap^(-(p^2/theta))*A^p := by
  let t := p/(p+theta)
  have hq : 0 < p+theta := add_pos hp htheta
  have ht0 : 0 < t := div_pos hp hq
  have ht1 : t < 1 := (div_lt_one hq).mpr (lt_add_of_pos_right p htheta)
  have hu : 0 < 1-t := sub_pos.mpr ht1
  let B := (V*K^t)^((1-t)⁻¹)
  have hB : 0 < B := Real.rpow_pos_of_pos (mul_pos hV (Real.rpow_pos_of_pos hK _)) _
  obtain ⟨CY, hCY, hYoung⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_interpolation_absorption_constant ht0 ht1
  refine ⟨CY*B, mul_pos hCY hB, ?_⟩
  intro A X Y gap hA hY hgap hgain
  let Z := B*gap^(-(p^2/theta))*A^p
  have hZ : 0 ≤ Z := mul_nonneg
    (mul_nonneg hB.le (Real.rpow_nonneg hgap.le _)) (Real.rpow_nonneg hA _)
  have hy := hYoung Y Z hY hZ
  have hbpow : B^(1-t) = V*K^t := by
    dsimp only [B]
    rw [← Real.rpow_mul (mul_nonneg hV.le (Real.rpow_nonneg hK.le _)),
      inv_mul_cancel₀ hu.ne', Real.rpow_one]
  have hgapexp : (-(p^2/theta))*(1-t) = (-p)*t := by
    dsimp only [t]
    field_simp [hq.ne', htheta.ne']
    ring
  have hAexp : p*(1-t) = theta*t := by
    dsimp only [t]
    field_simp
    ring
  have heq : Y^t*Z^(1-t) = V*(K*A^theta*gap^(-p)*Y)^t := by
    dsimp only [Z]
    rw [Real.mul_rpow (mul_nonneg hB.le (Real.rpow_nonneg hgap.le _)) (Real.rpow_nonneg hA _),
      Real.mul_rpow hB.le (Real.rpow_nonneg hgap.le _),
      hbpow, ← Real.rpow_mul hgap.le, ← Real.rpow_mul hA, hgapexp, hAexp,
      Real.mul_rpow (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hA _))
        (Real.rpow_nonneg hgap.le _)) hY,
      Real.mul_rpow (mul_nonneg hK.le (Real.rpow_nonneg hA _)) (Real.rpow_nonneg hgap.le _),
      Real.mul_rpow hK.le (Real.rpow_nonneg hA _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hgap.le]
    ring
  rw [heq] at hy
  exact hgain.trans (hy.trans_eq (by dsimp only [Z]; ring))

end Wiener.LocalEnergy.Upper.Degenerate

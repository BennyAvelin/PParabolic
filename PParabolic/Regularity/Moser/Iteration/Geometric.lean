/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Iteration.BoundedPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Iteration
end Wiener.LocalEnergy.Moser.Iteration


/-! Quantitative Moser iteration with separate initial-integral and gap costs.
The initial logarithm may have either sign. -/

public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Wiener.LocalEnergy.Moser.Iteration

/-- The literal geometric constant product, including the exact gap exponent. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.ae_moser_of_geometric_step
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    {nu : ℕ → Measure X} {f : X → ℝ} {a m0 rstar H K G gap p : ℝ}
    (hfinite : ∀ j, IsFiniteMeasure (nu j))
    (hmeas : ∀ j, AEStronglyMeasurable f (nu j))
    (hsub : ∀ j, mu ≤ nu j)
    (hf : ∀ j, ∀ᵐ x ∂nu j, 1 ≤ f x)
    (hheight : ∀ j, ∀ᵐ x ∂nu j, f x ≤ H)
    (ha : 1 < a) (hm : rstar < m0) (hm0 : 0 < m0)
    (hK : 0 < K) (hG : 0 < G) (hgap : 0 < gap)
    (hstep : ∀ j,
      (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar (j+1)) ∂nu (j+1)) ≤
        (K*gap^(-p)*G^j*(∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu j))^a) :
    ∀ᵐ x ∂mu, f x ≤
      Real.exp ((Real.log K*a/(a-1)+Real.log G*a/(a-1)^2)/(m0-rstar)) *
        gap^(-(p*a/((m0-rstar)*(a-1)))) *
          (∫ x, (f x)^m0 ∂nu 0)^((m0-rstar)⁻¹) := by
  by_cases hmu : mu = 0
  · simp only [hmu, ae_zero, eventually_bot]
  have hnu0 : nu 0 ≠ 0 := by
    intro hz
    exact hmu (le_antisymm (by simpa only [hz] using hsub 0) (Measure.zero_le mu))
  have hI0 : 0 < ∫ x, (f x)^m0 ∂nu 0 := by
    have := hfinite 0
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integral_rpow_pos_of_bounded hnu0 (hmeas 0) (hf 0) (hheight 0)
  let d : ℕ → ℝ := fun j => a*(Real.log K-p*Real.log gap+(j:ℝ)*Real.log G)
  have hcost := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.hasSum_affine_log_cost ha (Real.log K-p*Real.log gap) (Real.log G)
  have hd (j : ℕ) : Real.exp (d j) = (K*gap^(-p)*G^j)^a := by
    have hb : 0 < K*gap^(-p)*G^j :=
      mul_pos (mul_pos hK (Real.rpow_pos_of_pos hgap _)) (pow_pos hG j)
    rw [Real.rpow_def_of_pos hb]
    congr 1
    rw [Real.log_mul (mul_pos hK (Real.rpow_pos_of_pos hgap _)).ne'
      (pow_pos hG j).ne', Real.log_mul hK.ne' (Real.rpow_pos_of_pos hgap _).ne',
      Real.log_rpow hgap, Real.log_pow]
    dsimp [d]
    ring
  have hrec (j : ℕ) :
      (∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar (j+1)) ∂nu (j+1)) ≤
        Real.exp (d j)*(∫ x, (f x)^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.affineExponent a m0 rstar j) ∂nu j)^a := by
    rw [hd]
    rw [← Real.mul_rpow
      (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hgap.le _)) (pow_nonneg hG.le j))
      (integral_nonneg_of_ae ((hf j).mono fun _ hx => Real.rpow_nonneg (zero_le_one.trans hx) _))]
    exact hstep j
  have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.ae_moser_of_integral_step hfinite hmeas hsub hf hheight ha hm hm0 hrec
    hcost.summable
  have hformula : Real.exp
      ((Real.log (∫ x, (f x)^m0 ∂nu 0)+∑' j, d j/a^(j+1))/(m0-rstar)) =
      Real.exp ((Real.log K*a/(a-1)+Real.log G*a/(a-1)^2)/(m0-rstar)) *
        gap^(-(p*a/((m0-rstar)*(a-1)))) *
          (∫ x, (f x)^m0 ∂nu 0)^((m0-rstar)⁻¹) := by
    rw [show (∑' j, d j/a^(j+1)) =
      (Real.log K-p*Real.log gap)*a/(a-1)+Real.log G*a/(a-1)^2 from hcost.tsum_eq]
    rw [Real.rpow_def_of_pos hgap, Real.rpow_def_of_pos hI0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rwa [hformula] at h

end Wiener.LocalEnergy.Moser.Iteration
